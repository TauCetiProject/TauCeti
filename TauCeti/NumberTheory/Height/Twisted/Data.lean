/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.Twisted.Determinant

/-!
# Normalized data of the parametric Subspace Theorem

Evertse and Ferretti state the parametric Subspace Theorem for twisted heights
`TauCeti.twistedHeight L c Q` whose data `(L, c)` satisfy their normalization (2.4)–(2.9):

* the dimension is `n ≥ 2`;
* at every place `v` the `n` forms `L v` are linearly independent;
* only finitely many systems of forms occur;
* the weights `c v` vanish at all but finitely many places;
* at every place the weights sum to zero, `∑ i, c v i = 0`;
* the local maxima of the weights sum to at most one, `∑_v max_i c v i ≤ 1`.

`TauCeti.IsTwistedData L c` bundles these six conditions. Under it the twisted height of a nonzero
point is a genuine finite product of positive local factors, and the determinant product
`TauCeti.deltaL` is positive.

## Main definitions

* `TauCeti.IsTwistedData`: the normalization (2.4)–(2.9) of the data `(L, c)`.

## Main results

* `TauCeti.IsTwistedData.iSup_nonneg`, `TauCeti.IsTwistedData.iSup_le_one`: each local maximum of
  the weights lies in `[0, 1]`; in particular every weight is at most `1`.
* `TauCeti.IsTwistedData.twistedHeight_pos`, `TauCeti.IsTwistedData.deltaL_pos`: positivity of
  the twisted height of a nonzero point and of the determinant product.
* `TauCeti.isTwistedData_perm_iff`, `TauCeti.twistedHeight_perm`: permuting the forms and the
  weights simultaneously, independently at every place, preserves the normalization and the
  twisted height.
* `TauCeti.isTwistedData_zero_iff`, `TauCeti.isTwistedData_coordForms_zero`: data with zero
  weights, such as the coordinate forms in dimension `n ≥ 2`.
* `TauCeti.isTwistedData_single_iff`: weights supported at one place are normalized exactly when
  they sum to zero there with maximum at most `1`.

## References

* J.-H. Evertse and R. G. Ferretti, *A further improvement of the quantitative Subspace
  Theorem*, Ann. of Math. 177 (2013), §2.2, (2.4)–(2.9).
-/

public noncomputable section

open Function TauCeti.GlobalNumberFields

namespace TauCeti

variable {K : Type*} [Field K] {n : ℕ}

/-- The data `(L, c)` of the parametric Subspace Theorem (Evertse–Ferretti, (2.4)–(2.9)): `n ≥ 2`;
at every place `v` the `n` forms `L v` are linearly independent; only finitely many systems of forms
occur; the weights `c v` vanish outside a finite set of places; at every place they sum to zero;
and the maxima `max_i c v i` sum to at most one over all places. -/
structure IsTwistedData (L : Place K → Fin n → Fin n → K) (c : Place K → Fin n → ℝ) : Prop where
  two_le : 2 ≤ n
  linearIndependent : ∀ v, LinearIndependent K (L v)
  finite_forms : (Set.range L).Finite
  finite_support : HasFiniteSupport c
  sum_eq_zero : ∀ v, ∑ i, c v i = 0
  sum_max_le_one : ∑ᶠ v, (⨆ i, c v i) ≤ 1

variable {L : Place K → Fin n → Fin n → K} {c : Place K → Fin n → ℝ}

namespace IsTwistedData

/-- The local maxima of the weights have finite support. -/
theorem hasFiniteSupport_iSup (h : IsTwistedData L c) :
    HasFiniteSupport fun v ↦ ⨆ i, c v i :=
  h.finite_support.fun_comp (g := fun w : Fin n → ℝ ↦ ⨆ i, w i) (by simp)

/-- At every place the largest weight is nonnegative, since the weights sum to zero. -/
theorem iSup_nonneg (h : IsTwistedData L c) (v : Place K) : 0 ≤ ⨆ i, c v i := by
  have : Nonempty (Fin n) := ⟨⟨0, by have := h.two_le; omega⟩⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty
    (by simp [h.sum_eq_zero v] : ∑ _ : Fin n, (0 : ℝ) ≤ ∑ i, c v i)
  exact hi.trans (le_ciSup (Set.finite_range _).bddAbove i)

/-- The sum of the local maxima of the weights is nonnegative. -/
theorem sum_max_nonneg (h : IsTwistedData L c) : 0 ≤ ∑ᶠ v, (⨆ i, c v i) :=
  finsum_nonneg h.iSup_nonneg

/-- At every place the largest weight is at most `1`. -/
theorem iSup_le_one (h : IsTwistedData L c) (v : Place K) : ⨆ i, c v i ≤ 1 :=
  (single_le_finsum v h.hasFiniteSupport_iSup h.iSup_nonneg).trans h.sum_max_le_one

/-- Every weight is at most `1`. -/
theorem le_one (h : IsTwistedData L c) (v : Place K) (i : Fin n) : c v i ≤ 1 :=
  (le_ciSup (Set.finite_range _).bddAbove i).trans (h.iSup_le_one v)

variable [NumberField K]

/-- Under the normalization, the local factors of the twisted height of a nonzero point are `1`
at all but finitely many places. -/
theorem hasFiniteMulSupport_twistedLocalHeight (h : IsTwistedData L c) {Q : ℝ}
    {x : Fin n → K} (hx : x ≠ 0) :
    HasFiniteMulSupport fun v ↦ twistedLocalHeight L c Q v x :=
  TauCeti.hasFiniteMulSupport_twistedLocalHeight h.linearIndependent h.finite_forms
    h.finite_support hx

/-- Under the normalization, the twisted height of a nonzero point is positive for `Q > 0`. -/
theorem twistedHeight_pos (h : IsTwistedData L c) {Q : ℝ} (hQ : 0 < Q) {x : Fin n → K}
    (hx : x ≠ 0) : 0 < twistedHeight L c Q x :=
  TauCeti.twistedHeight_pos hQ h.linearIndependent hx

/-- Under the normalization, the determinant product `Δ_L` is positive. -/
theorem deltaL_pos (h : IsTwistedData L c) : 0 < deltaL L :=
  TauCeti.deltaL_pos fun v ↦ Matrix.linearIndependent_row_iff_isUnit.mp (h.linearIndependent v)

end IsTwistedData

/-! ### Permuting the forms and weights -/

section Perm

/-- Permuting the forms and the weights simultaneously, independently at every place, preserves the
normalization. -/
theorem IsTwistedData.perm (h : IsTwistedData L c) (σ : Place K → Equiv.Perm (Fin n)) :
    IsTwistedData (fun v i ↦ L v (σ v i)) (fun v i ↦ c v (σ v i)) where
  two_le := h.two_le
  linearIndependent v := (linearIndependent_equiv (σ v)).mpr (h.linearIndependent v)
  finite_forms := by
    refine ((h.finite_forms.prod (Set.finite_univ (α := Equiv.Perm (Fin n)))).image
      fun p ↦ fun i ↦ p.1 (p.2 i)).subset ?_
    rintro _ ⟨v, rfl⟩
    exact ⟨(L v, σ v), ⟨⟨v, rfl⟩, trivial⟩, rfl⟩
  finite_support := Set.Finite.subset h.finite_support fun v hv hcv ↦
    hv (funext fun i ↦ by simp [hcv])
  sum_eq_zero v := (Equiv.sum_comp (σ v) (c v)).trans (h.sum_eq_zero v)
  sum_max_le_one := by
    simpa only [(σ _).iSup_comp] using h.sum_max_le_one

/-- Permuting the forms and the weights simultaneously, independently at every place, preserves
the normalization. -/
@[simp]
theorem isTwistedData_perm_iff (σ : Place K → Equiv.Perm (Fin n)) :
    IsTwistedData (fun v i ↦ L v (σ v i)) (fun v i ↦ c v (σ v i)) ↔ IsTwistedData L c := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.perm σ⟩
  simpa using h.perm fun v ↦ (σ v)⁻¹

variable [NumberField K]

/-- Permuting the forms and the weights simultaneously at a place does not change the local factor
of the twisted height there. -/
@[simp]
theorem twistedLocalHeight_perm (σ : Place K → Equiv.Perm (Fin n)) (Q : ℝ) (v : Place K)
    (x : Fin n → K) :
    twistedLocalHeight (fun w i ↦ L w (σ w i)) (fun w i ↦ c w (σ w i)) Q v x =
      twistedLocalHeight L c Q v x := by
  simp only [twistedLocalHeight_def]
  exact (σ v).iSup_comp (g := fun i ↦ normAbs v (L v i ⬝ᵥ x) * Q ^ (-c v i))

/-- Permuting the forms and the weights simultaneously, independently at every place, does not
change the twisted height. -/
@[simp]
theorem twistedHeight_perm (σ : Place K → Equiv.Perm (Fin n)) (Q : ℝ) (x : Fin n → K) :
    twistedHeight (fun w i ↦ L w (σ w i)) (fun w i ↦ c w (σ w i)) Q x =
      twistedHeight L c Q x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  simp only [twistedHeight_of_ne_zero hx, twistedLocalHeight_perm]

end Perm

/-! ### Zero weights and weights at a single place -/

/-- Data with zero weights are normalized exactly when `n ≥ 2`, the forms are locally independent
and only finitely many systems of forms occur. -/
theorem isTwistedData_zero_iff :
    IsTwistedData L 0 ↔
      2 ≤ n ∧ (∀ v, LinearIndependent K (L v)) ∧ (Set.range L).Finite := by
  refine ⟨fun h ↦ ⟨h.two_le, h.linearIndependent, h.finite_forms⟩,
    fun ⟨hn, hL, hfin⟩ ↦ ⟨hn, hL, hfin, ?_, fun v ↦ by simp, ?_⟩⟩
  · simp [HasFiniteSupport]
  · simp [Real.iSup_const_zero]

variable (K) in
/-- In dimension `n ≥ 2`, the coordinate forms with zero weights are normalized data. -/
theorem isTwistedData_coordForms_zero (hn : 2 ≤ n) : IsTwistedData (coordForms K n) 0 := by
  refine isTwistedData_zero_iff.mpr ⟨hn, fun v ↦ ?_, ?_⟩
  · convert (Pi.basisFun K (Fin n)).linearIndependent using 1
    ext i : 1
    simp
  · exact (Set.finite_singleton (fun i : Fin n ↦ Pi.single i (1 : K))).subset <| by
      rintro _ ⟨v, rfl⟩
      exact funext (coordForms_apply v)

/-- Weights supported at a single place `v₀` are normalized exactly when, besides the conditions
on `n` and the forms, they sum to zero at `v₀` and their maximum there is at most `1`. -/
theorem isTwistedData_single_iff [DecidableEq (Place K)] (v₀ : Place K) (w : Fin n → ℝ) :
    IsTwistedData L (Pi.single v₀ w) ↔
      2 ≤ n ∧ (∀ v, LinearIndependent K (L v)) ∧ (Set.range L).Finite ∧
        ∑ i, w i = 0 ∧ ⨆ i, w i ≤ 1 := by
  have hmax : (∑ᶠ v, ⨆ i, Pi.single (M := fun _ ↦ Fin n → ℝ) v₀ w v i) = ⨆ i, w i := by
    rw [finsum_eq_single _ v₀ fun v hv ↦ by simp [hv, Real.iSup_const_zero]]
    simp
  refine ⟨fun h ↦ ⟨h.two_le, h.linearIndependent, h.finite_forms, by
      simpa using h.sum_eq_zero v₀, hmax ▸ h.sum_max_le_one⟩,
    fun ⟨hn, hL, hfin, hw, hw1⟩ ↦ ⟨hn, hL, hfin, ?_, fun v ↦ ?_, hmax ▸ hw1⟩⟩
  · exact (Set.finite_singleton v₀).subset fun v hv ↦ by
      by_contra hne
      exact hv (by simp [show v ≠ v₀ by simpa using hne])
  · rcases eq_or_ne v v₀ with rfl | hv
    · simpa using hw
    · simp [hv]

end TauCeti
