module

public import PerfectPermutationCodesS6.Defs

@[expose] public section

namespace Stage3Shunt

open PerfectPermutationCodes

open Classical in
noncomputable def cover {n : ℕ} (C : Finset (Equiv.Perm (Fin n)))
    (w : Equiv.Perm (Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  C.filter (fun c => WithinOne c w)

noncomputable def H {n : ℕ} (C : Finset (Equiv.Perm (Fin n))) : ℤ :=
  ∑ w : Equiv.Perm (Fin n), (((cover C w).card : ℤ) - 1) ^ 2

def A (n : ℕ) : Prop :=
  ∀ C : Finset (Equiv.Perm (Fin n)), H C ≠ 0

def J {n : ℕ} (g : Equiv.Perm (Fin n)) (C : Finset (Equiv.Perm (Fin n))) :=
  C.map (Equiv.mulLeft g).toEmbedding

def K {n : ℕ} (g : Equiv.Perm (Fin n)) (C : Finset (Equiv.Perm (Fin n))) :=
  (C.map (Equiv.mulLeft g).toEmbedding).map (Equiv.mulRight g⁻¹).toEmbedding

theorem H_eq_zero_of_perfect {n : ℕ} {C : Finset (Equiv.Perm (Fin n))}
    (h : IsOnePerfect C) : H C = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro w _
  obtain ⟨c, hc, hu⟩ := h w
  have he : cover C w = {c} := by
    ext x
    simp only [cover, Finset.mem_filter, Finset.mem_singleton]
    exact ⟨hu x, fun e => e.symm ▸ hc⟩
  simp [he]

theorem perfect_of_H_eq_zero {n : ℕ} {C : Finset (Equiv.Perm (Fin n))}
    (h : H C = 0) : IsOnePerfect C := by
  classical
  intro w
  have hs := (Finset.sum_eq_zero_iff_of_nonneg
    (fun x (_ : x ∈ (Finset.univ : Finset (Equiv.Perm (Fin n)))) =>
      sq_nonneg (((cover C x).card : ℤ) - 1))).mp h w (Finset.mem_univ w)
  have hc : (cover C w).card = 1 := by
    have hz : ((cover C w).card : ℤ) - 1 = 0 := by
      nlinarith
    omega
  obtain ⟨c, he⟩ := Finset.card_eq_one.mp hc
  have hm (x) : (x ∈ C ∧ WithinOne x w) ↔ x = c := by
    rw [← Finset.mem_singleton, ← he]
    simp [cover]
  exact ⟨c, (hm c).mpr rfl, fun x hx => (hm x).mp hx⟩

theorem H_transport {n : ℕ}
    (e : Equiv.Perm (Equiv.Perm (Fin n)))
    (hf : ∀ c w, WithinOne c w → WithinOne (e c) (e w))
    (C : Finset (Equiv.Perm (Fin n))) :
    H (C.map e.toEmbedding) = H C := by
  classical
  let R := {q : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) //
    WithinOne q.1 q.2}
  let t : R → R := fun q => ⟨(e q.val.1, e q.val.2), hf _ _ q.property⟩
  have ti : Function.Injective t := by
    intro x y he
    apply Subtype.ext
    apply Prod.ext
    · apply e.injective
      exact congrArg (fun q : R => q.val.1) he
    · apply e.injective
      exact congrArg (fun q : R => q.val.2) he
  have ts : Function.Surjective t := Finite.injective_iff_surjective.mp ti
  have hb (c w) : WithinOne (e c) (e w) → WithinOne c w := by
    intro hw
    obtain ⟨q, hq⟩ := ts ⟨(e c, e w), hw⟩
    have h₁ : q.val.1 = c :=
      e.injective (congrArg (fun x : R => x.val.1) hq)
    have h₂ : q.val.2 = w :=
      e.injective (congrArg (fun x : R => x.val.2) hq)
    rw [← h₁, ← h₂]
    exact q.property
  have he (w) : cover (C.map e.toEmbedding) (e w) =
      (cover C w).map e.toEmbedding := by
    ext x
    simp only [cover, Finset.mem_filter, Finset.mem_map,
      Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hw⟩
      exact ⟨y, ⟨hy, hb y w hw⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hw⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, hf y w hw⟩
  unfold H
  symm
  refine Fintype.sum_equiv e _ _ fun w => ?_
  rw [he, Finset.card_map]

theorem H_J_invariant {n : ℕ} (g : Equiv.Perm (Fin n))
    (C : Finset (Equiv.Perm (Fin n))) : H (J g C) = H C := by
  apply H_transport (Equiv.mulLeft g) _ C
  intro c w hw
  change WithinOne (g * c) (g * w)
  rcases hw with rfl | ⟨i, j, hij, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨i, j, hij, (mul_assoc _ _ _).symm⟩

theorem H_K_invariant {n : ℕ} (g : Equiv.Perm (Fin n))
    (hg : ∀ i j : Fin n, i.val + 1 = j.val →
      ∃ i' j' : Fin n, i'.val + 1 = j'.val ∧
        g * Equiv.swap i j * g⁻¹ = Equiv.swap i' j')
    (C : Finset (Equiv.Perm (Fin n))) :
    H (K g C) = H C := by
  unfold K
  rw [Finset.map_map]
  apply H_transport ((Equiv.mulLeft g).trans (Equiv.mulRight g⁻¹)) _ C
  intro c w hw
  change WithinOne (g * c * g⁻¹) (g * w * g⁻¹)
  rcases hw with rfl | ⟨i, j, hij, rfl⟩
  · exact Or.inl rfl
  · obtain ⟨a, b, hab, he⟩ := hg i j hij
    refine Or.inr ⟨a, b, hab, ?_⟩
    rw [← he]
    group

def step {n : ℕ} (i : Fin (n - 1)) : Equiv.Perm (Fin n) :=
  Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩

theorem ball_equation {n : ℕ} {C : Finset (Equiv.Perm (Fin n))}
    (h : IsOnePerfect C) (π : Equiv.Perm (Fin n)) :
    (if π ∈ C then (1 : ℤ) else 0) +
      ∑ i : Fin (n - 1), (if π * step i ∈ C then (1 : ℤ) else 0) = 1 := by
  classical
  let l (i : Fin (n - 1)) : Fin n := ⟨i.val, by omega⟩
  let r (i : Fin (n - 1)) : Fin n := ⟨i.val + 1, by omega⟩
  have undo (x : Equiv.Perm (Fin n)) (i : Fin (n - 1)) :
      x * step i * step i = x := by
    apply Equiv.ext
    intro a
    exact congrArg x (congrArg (fun p : Equiv.Perm (Fin n) => p a)
      (Equiv.swap_swap (l i) (r i)))
  have moved (i : Fin (n - 1)) : π * step i ≠ π := by
    intro he
    have ha : π (Equiv.swap (l i) (r i) (l i)) = π (l i) :=
      congrArg (fun x : Equiv.Perm (Fin n) => x (l i)) he
    rw [Equiv.swap_apply_left] at ha
    have hv : i.val + 1 = i.val := congrArg Fin.val (π.injective ha)
    omega
  have inj : Function.Injective (fun i : Fin (n - 1) => π * step i) := by
    intro i j he
    have hs : step i = step j := mul_left_cancel he
    have ha : Equiv.swap (l j) (r j) (l i) = r i := by
      change step j (l i) = r i
      rw [← hs]
      exact Equiv.swap_apply_left _ _
    by_cases h₁ : l i = l j
    · have hv := congrArg (fun t : Fin n => t.val) h₁
      exact Fin.ext hv
    by_cases h₂ : l i = r j
    · rw [h₂, Equiv.swap_apply_right] at ha
      have hx : i.val = j.val + 1 := congrArg Fin.val h₂
      have hy : j.val = i.val + 1 := congrArg Fin.val ha
      omega
    · rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂] at ha
      have hx : i.val = i.val + 1 := congrArg Fin.val ha
      omega
  obtain ⟨c, ⟨hc, hw⟩, hu⟩ := h π
  have unique (i : Fin (n - 1)) (hi : π * step i ∈ C) :
      π * step i = c :=
    hu _ ⟨hi, Or.inr ⟨l i, r i, rfl, (undo π i).symm⟩⟩
  rcases hw with he | ⟨a, b, hab, he⟩
  · have hm : π ∈ C := he.symm ▸ hc
    have hn (i : Fin (n - 1)) : π * step i ∉ C :=
      fun hi => moved i ((unique i hi).trans he.symm)
    simp [hm, hn]
  · let i : Fin (n - 1) := ⟨a.val, by omega⟩
    have el : l i = a := Fin.ext rfl
    have er : r i = b := Fin.ext hab
    have hp : π = c * step i := by
      change π = c * Equiv.swap (l i) (r i)
      rw [el, er]
      exact he
    have hi : π * step i = c := by rw [hp, undo]
    have hn : π ∉ C := by
      intro hm
      have hh := hu π ⟨hm, Or.inl rfl⟩
      exact moved i (hi.trans hh.symm)
    rw [if_neg hn, zero_add, Finset.sum_eq_single i]
    · rw [hi, if_pos hc]
    · intro j _ hj
      exact if_neg (fun hm => hj (inj ((unique j hm).trans hi.symm)))
    · simp

def liftPair {n k : ℕ} (e : Fin n ≃ Fin k × Fin 2)
    (v : Fin k → Equiv.Perm (Fin 2)) : Equiv.Perm (Fin n) where
  toFun x := e.symm ((e x).1, v (e x).1 (e x).2)
  invFun x := e.symm ((e x).1, (v (e x).1).symm (e x).2)
  left_inv x := by simp
  right_inv x := by simp

theorem liftPair_mul {n k : ℕ} (e : Fin n ≃ Fin k × Fin 2)
    (u v : Fin k → Equiv.Perm (Fin 2)) :
    liftPair e u * liftPair e v = liftPair e (u * v) := by
  ext x
  simp [liftPair, Equiv.Perm.mul_apply]

theorem liftPair_exists {n k : ℕ} (e : Fin n ≃ Fin k × Fin 2)
    (g : Equiv.Perm (Fin n)) (h : ∀ x, (e (g x)).1 = (e x).1) :
    ∃ v, liftPair e v = g := by
  let F (i : Fin k) (j : Fin 2) := (e (g (e.symm (i, j)))).2
  have hf (i : Fin k) (j : Fin 2) :
      e (g (e.symm (i, j))) = (i, F i j) := by
    apply Prod.ext
    · simpa using h (e.symm (i, j))
    · rfl
  have hir (i : Fin k) : Function.Injective (F i) := by
    intro a b hab
    have he : e (g (e.symm (i, a))) = e (g (e.symm (i, b))) := by
      rw [hf, hf, hab]
    exact congrArg Prod.snd (e.symm.injective (g.injective (e.injective he)))
  let v (i : Fin k) := Equiv.ofBijective (F i)
    ⟨hir i, Finite.injective_iff_surjective.mp (hir i)⟩
  refine ⟨v, ?_⟩
  apply Equiv.ext
  intro x
  apply e.injective
  change e (e.symm ((e x).1, F (e x).1 (e x).2)) = e (g x)
  rw [e.apply_symm_apply]
  simpa using (hf (e x).1 (e x).2).symm

theorem pair_equations {n k : ℕ} (e : Fin n ≃ Fin k × Fin 2)
    {C : Finset (Equiv.Perm (Fin n))} (h : IsOnePerfect C) :
    ∃ z : (Fin n → Fin k) → ℤ, ∀ π : Equiv.Perm (Fin n),
      z (fun j => (e (π j)).1) +
        (∑ i : Fin (n - 1), z (fun j => (e ((π * step i) j)).1)) =
          (2 : ℤ) ^ k := by
  classical
  let b (π : Equiv.Perm (Fin n)) : ℤ := if π ∈ C then 1 else 0
  let W (π : Equiv.Perm (Fin n)) := fun j => (e (π j)).1
  let y (π : Equiv.Perm (Fin n)) :=
    ∑ u : Fin k → Equiv.Perm (Fin 2), b (liftPair e u * π)
  have hy (π ρ : Equiv.Perm (Fin n)) (he : W π = W ρ) : y π = y ρ := by
    have hg (x : Fin n) : (e ((π * ρ⁻¹) x)).1 = (e x).1 := by
      have hh := congrFun he (ρ⁻¹ x)
      change (e (π (ρ⁻¹ x))).1 = (e (ρ (ρ⁻¹ x))).1 at hh
      simpa using hh
    obtain ⟨v, hv⟩ := liftPair_exists e (π * ρ⁻¹) hg
    have hp : π = liftPair e v * ρ := by rw [hv]; group
    unfold y
    refine Fintype.sum_equiv (Equiv.mulRight v) _ _ fun u => ?_
    change b (liftPair e u * π) = b (liftPair e (u * v) * ρ)
    rw [hp, ← mul_assoc, liftPair_mul]
  let z (w : Fin n → Fin k) :=
    if hw : ∃ π, W π = w then y hw.choose else 0
  have hz (π : Equiv.Perm (Fin n)) : z (W π) = y π := by
    have hw : ∃ ρ, W ρ = W π := ⟨π, rfl⟩
    unfold z
    rw [dif_pos hw]
    exact hy _ _ hw.choose_spec
  refine ⟨z, fun π => ?_⟩
  change z (W π) + (∑ i : Fin (n - 1), z (W (π * step i))) = _
  simp only [hz]
  calc
    _ = ∑ u : Fin k → Equiv.Perm (Fin 2),
        (b (liftPair e u * π) +
          ∑ i : Fin (n - 1), b (liftPair e u * π * step i)) := by
            unfold y
            rw [Finset.sum_add_distrib, Finset.sum_comm
              (f := fun i u => b (liftPair e u * (π * step i)))]
            simp only [mul_assoc]
    _ = ∑ _ : Fin k → Equiv.Perm (Fin 2), (1 : ℤ) := by
      apply Finset.sum_congr rfl
      intro u _
      exact ball_equation h _
    _ = (2 : ℤ) ^ k := by
      simp [Fintype.card_fun, Fintype.card_perm, Nat.factorial]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem six_obstruction
    (z : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℤ)
    (R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Prop)
    (root : R 0 0 1 1 2 2)
    (h : ∀ {a b c d e f : Fin 3}, R a b c d e f →
      z a b c d e f + z b a c d e f + z a c b d e f +
        z a b d c e f + z a b c e d f + z a b c d f e = 8 ∧
      R b a c d e f ∧ R a c b d e f ∧ R a b d c e f ∧
      R a b c e d f ∧ R a b c d f e) : False := by
  have a0 := h root
  have a1 := h a0.2.2.2.2.1
  have a2 := h a1.2.2.2.2.2
  have a3 := h a1.2.2.2.1
  have a4 := h a3.2.2.2.2.2
  have a5 := h a4.2.2.2.2.1
  have b0 := h a0.2.2.1
  have b1 := h a1.2.2.1
  have b2 := h a2.2.2.1
  have b3 := h a3.2.2.1
  have b4 := h a4.2.2.1
  have b5 := h a5.2.2.1
  have c0 := h b0.2.2.2.1
  have c1 := h b1.2.2.2.1
  have c2 := h b2.2.2.2.1
  have c3 := h b3.2.2.2.1
  have c4 := h b4.2.2.2.1
  have c5 := h b5.2.2.2.1
  have d0 := h c0.2.2.2.2.1
  have d1 := h c1.2.2.2.2.1
  have d2 := h c2.2.2.2.2.1
  have d3 := h c3.2.2.2.2.1
  have d4 := h c4.2.2.2.2.1
  have d5 := h c5.2.2.2.2.1
  have e0 := h d0.2.2.2.2.2
  have e1 := h d1.2.2.2.2.2
  have e2 := h d2.2.2.2.2.2
  have e3 := h d3.2.2.2.2.2
  have e4 := h d4.2.2.2.2.2
  have e5 := h d5.2.2.2.2.2
  have f0 := h b0.2.1
  have f1 := h b1.2.1
  have f2 := h b2.2.1
  have f3 := h b3.2.1
  have f4 := h b4.2.1
  have f5 := h b5.2.1
  have g0 := h c0.2.1
  have g1 := h c1.2.1
  have g2 := h c2.2.1
  have g3 := h c3.2.1
  have g4 := h c4.2.1
  have g5 := h c5.2.1
  have h0 := h d0.2.1
  have h1 := h d1.2.1
  have h2 := h d2.2.1
  have h3 := h d3.2.1
  have h4 := h d4.2.1
  have h5 := h d5.2.1
  have i0 := h e0.2.1
  have i1 := h e1.2.1
  have i2 := h e2.2.1
  have i3 := h e3.2.1
  have i4 := h e4.2.1
  have i5 := h e5.2.1
  have j0 := h g0.2.2.1
  have j1 := h g1.2.2.1
  have j2 := h g2.2.2.1
  have j3 := h g3.2.2.1
  have j4 := h g4.2.2.1
  have j5 := h g5.2.2.1
  have k0 := h h0.2.2.1
  have k1 := h h1.2.2.1
  have k2 := h h2.2.2.1
  have k3 := h h3.2.2.1
  have k4 := h h4.2.2.1
  have k5 := h h5.2.2.1
  have l0 := h i0.2.2.1
  have l1 := h i1.2.2.1
  have l2 := h i2.2.2.1
  have l3 := h i3.2.2.1
  have l4 := h i4.2.2.1
  have l5 := h i5.2.2.1
  have m0 := h k0.2.2.2.1
  have m1 := h k1.2.2.2.1
  have m2 := h k2.2.2.2.1
  have m3 := h k3.2.2.2.1
  have m4 := h k4.2.2.2.1
  have m5 := h k5.2.2.2.1
  have n0 := h l0.2.2.2.1
  have n1 := h l1.2.2.2.1
  have n2 := h l2.2.2.2.1
  have n3 := h l3.2.2.2.1
  have n4 := h l4.2.2.2.1
  have n5 := h l5.2.2.2.1
  have o0 := h n0.2.2.2.2.1
  have o1 := h n1.2.2.2.2.1
  have o2 := h n2.2.2.2.2.1
  have o3 := h n3.2.2.2.2.1
  have o4 := h n4.2.2.2.2.1
  have o5 := h n5.2.2.2.2.1
  have cert : 405 * (z 0 0 1 1 2 2 + z 0 0 2 2 1 1 +
      z 1 1 2 2 0 0 + z 2 2 1 1 0 0) = 2160 := by
    linear_combination
      104 * (a0.1 + a5.1 + o0.1 + o5.1) -
      16 * (a1.1 + a4.1 + o1.1 + o4.1) -
      (a2.1 + a3.1 + o2.1 + o3.1) +
      5 * (b0.1 + b5.1 + n0.1 + n5.1) -
      70 * (b1.1 + b4.1 + n1.1 + n4.1) +
      35 * (b2.1 + b3.1 + n2.1 + n3.1) -
      10 * (c0.1 + c5.1 + l0.1 + l5.1) -
      25 * (c1.1 + c4.1 + l1.1 + l4.1) +
      35 * (c2.1 + c3.1 + l2.1 + l3.1) -
      (d0.1 + d5.1 + i0.1 + i5.1) +
      29 * (d1.1 + d4.1 + i1.1 + i4.1) -
      16 * (d2.1 + d3.1 + i2.1 + i3.1) -
      22 * (e0.1 + e5.1) +
      68 * (e1.1 + e4.1) -
      52 * (e2.1 + e3.1) -
      34 * (f0.1 + f5.1 + m0.1 + m5.1) +
      71 * (f1.1 + f4.1 + m1.1 + m4.1) -
      34 * (f2.1 + f3.1 + m2.1 + m3.1) +
      26 * (g0.1 + g5.1 + k0.1 + k5.1) -
      4 * (g1.1 + g4.1 + k1.1 + k4.1) -
      4 * (g2.1 + g3.1 + k2.1 + k3.1) +
      5 * (h0.1 + h5.1) -
      55 * (h1.1 + h4.1) +
      20 * (h2.1 + h3.1) -
      13 * (j0.1 + j5.1) +
      17 * (j1.1 + j4.1) -
      13 * (j2.1 + j3.1)
  have impossible : ∀ x : ℤ, 405 * x ≠ 2160 := by
    intro x hx
    have hd : (81 : ℤ) ∣ 2160 :=
      ⟨5 * x, by linear_combination -hx⟩
    norm_num at hd
  exact impossible _ cert

set_option maxHeartbeats 3000000 in
theorem anchor_six : A 6 := by
  classical
  intro C hc
  let e : Fin 6 ≃ Fin 3 × Fin 2 := (@finProdFinEquiv 3 2).symm
  obtain ⟨z, hz⟩ := pair_equations e (perfect_of_H_eq_zero hc)
  let W (π : Equiv.Perm (Fin 6)) := fun j => (e (π j)).1
  let R (a b c d u v : Fin 3) :=
    ∃ π : Equiv.Perm (Fin 6), W π = ![a, b, c, d, u, v]
  have root : R 0 0 1 1 2 2 := by
    refine ⟨1, ?_⟩
    funext i
    fin_cases i <;> rfl
  apply six_obstruction (fun a b c d u v => z ![a, b, c, d, u, v]) R root
  intro a b c d u v hr
  obtain ⟨π, hp⟩ := hr
  have move (i : Fin 5) :
      W (π * step i) = ![a, b, c, d, u, v] ∘ step i :=
    by
      funext j
      exact congrFun hp (step (n := 6) i j)
  have q0 : W (π * step (0 : Fin 5)) = ![b, a, c, d, u, v] := by
    rw [move]
    funext j
    fin_cases j <;> rfl
  have q1 : W (π * step (1 : Fin 5)) = ![a, c, b, d, u, v] := by
    rw [move]
    funext j
    fin_cases j <;> rfl
  have q2 : W (π * step (2 : Fin 5)) = ![a, b, d, c, u, v] := by
    rw [move]
    funext j
    fin_cases j <;> rfl
  have q3 : W (π * step (3 : Fin 5)) = ![a, b, c, u, d, v] := by
    rw [move]
    funext j
    fin_cases j <;> rfl
  have q4 : W (π * step (4 : Fin 5)) = ![a, b, c, d, v, u] := by
    rw [move]
    funext j
    fin_cases j <;> rfl
  refine ⟨?_, ⟨_, q0⟩, ⟨_, q1⟩, ⟨_, q2⟩, ⟨_, q3⟩, ⟨_, q4⟩⟩
  have five (f : Fin 5 → ℤ) :
      ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 := by
    simp [Fin.sum_univ_succ, add_assoc]
  have hh := hz π
  change z (W π) + (∑ i : Fin 5, z (W (π * step i))) = (2 : ℤ) ^ 3 at hh
  rw [five, hp, q0, q1, q2, q3, q4] at hh
  norm_num at hh
  linear_combination hh

end Stage3Shunt

namespace PerfectPermutationCodes

theorem no_perfect_code_six :
    ¬ ∃ C : Finset (Equiv.Perm (Fin 6)), IsOnePerfect C := by
  rintro ⟨C, hC⟩
  exact Stage3Shunt.anchor_six C (Stage3Shunt.H_eq_zero_of_perfect hC)

theorem no_perfect_code_twice_prime_three (p : ℕ) (_hp : p.Prime)
    (_hp3 : 3 ≤ p) (he : p = 3) :
    ¬ ∃ C : Finset (Equiv.Perm (Fin (2 * p))), IsOnePerfect C := by
  subst p
  exact no_perfect_code_six

end PerfectPermutationCodes
