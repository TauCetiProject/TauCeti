/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.Twisted.Basic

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

`TauCeti.IsTwistedData L c` bundles these six conditions. Its fields supply the hypotheses of the
general lemmas on twisted heights: the local factors of a nonzero point are `1` at all but finitely
many places (`TauCeti.hasFiniteMulSupport_twistedLocalHeight`), and for `Q > 0` the local factors
and the twisted height of a nonzero point are positive (`TauCeti.twistedLocalHeight_pos`,
`TauCeti.twistedHeight_pos`).

## Main definitions

* `TauCeti.IsTwistedData`: the normalization (2.4)–(2.9) of the data `(L, c)`.

## Main results

* `TauCeti.IsTwistedData.iSup_nonneg`, `TauCeti.IsTwistedData.iSup_le_one`: each local maximum of
  the weights lies in `[0, 1]`; in particular every weight is at most `1`.
* `TauCeti.isTwistedData_perm_iff`: permuting the forms and the weights simultaneously,
  independently at every place, preserves the normalization.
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

/-- At every place the largest weight is at most `1`. -/
theorem iSup_le_one (h : IsTwistedData L c) (v : Place K) : ⨆ i, c v i ≤ 1 :=
  (single_le_finsum v h.hasFiniteSupport_iSup h.iSup_nonneg).trans h.sum_max_le_one

/-- Every weight is at most `1`. -/
theorem le_one (h : IsTwistedData L c) (v : Place K) (i : Fin n) : c v i ≤ 1 :=
  (le_ciSup (Set.finite_range _).bddAbove i).trans (h.iSup_le_one v)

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

end Perm

/-! ### Zero weights and weights at a single place -/

/-- Data with zero weights are normalized exactly when `n ≥ 2`, the forms are locally independent
and only finitely many systems of forms occur. -/
@[simp]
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
  all_goals rw [funext fun v ↦ funext (coordForms_apply (K := K) (n := n) v)]
  · exact Pi.linearIndependent_single_one (Fin n) K
  · exact Set.finite_range_const

/-- Weights supported at a single place `v₀` are normalized exactly when, besides the conditions
on `n` and the forms, they sum to zero at `v₀` and their maximum there is at most `1`. -/
@[simp]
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
  · exact (Set.finite_singleton v₀).subset Pi.support_single_subset
  · rcases eq_or_ne v v₀ with rfl | hv
    · simpa using hw
    · simp [hv]

end TauCeti
