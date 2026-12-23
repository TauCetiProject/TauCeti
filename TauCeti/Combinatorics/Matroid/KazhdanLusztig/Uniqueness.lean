/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Reverse
public import TauCeti.Combinatorics.Matroid.CharacteristicPolynomial.Basic
public import TauCeti.Combinatorics.Matroid.Flat.Interval
import TauCeti.Algebra.Polynomial.Reverse

/-!
# Uniqueness of matroid Kazhdan–Lusztig polynomials

`TauCeti.isKL_unique` shows that two families satisfying `TauCeti.IsKL` on the same
ambient type agree at every finite loopless matroid. The ambient type may be infinite.
Values on infinite matroids and on matroids with loops are unconstrained.
This file proves only uniqueness.

For each flat `F`, the reflection identity in `TauCeti.isKL_iff` weights the family value on
the contraction `M ／ F` by `Matroid.characteristicPolynomial` of the restriction `M ↾ F`.
Elias–Proudfoot–Wakefield call `M ↾ F` the localization and `M ／ F` the restriction.
`TauCeti.IsKL.reflect_sub_self_eq_sum` removes the empty flat. Each remaining contraction
is loopless and has a strictly smaller ground set.

## References

* B. Elias, N. Proudfoot and M. Wakefield, *The Kazhdan–Lusztig polynomial of a
  matroid*, arXiv:1412.7408v2, Theorem 2.2 (uniqueness).
* `TauCeti.PConditions.reflect_sub_self_eq_sum` and `TauCeti.PConditions.eq` give the
  analogous separation of the endpoint and uniqueness for Coxeter groups.
-/

public section

namespace TauCeti

open Matroid Polynomial

variable {α : Type*}

/-- The Kazhdan–Lusztig conditions on finite loopless matroids. At rank zero the value is
one. At positive rank the degree is strictly less than half the rank. The reflection identity
holds at every rank. -/
structure IsKL (P : Matroid α → ℤ[X]) : Prop where
  /-- The normalization at rank zero, when looplessness forces the ground set to be empty. -/
  eq_one_of_eRank_eq_zero : ∀ {M : Matroid α}, M.Loopless → M.eRank = 0 → P M = 1
  /-- The strict half-degree bound at positive rank. -/
  two_mul_natDegree_lt : ∀ {M : Matroid α} [M.Finite], M.Loopless → 0 < M.eRank →
    2 * (P M).natDegree < M.eRank.toNat
  /-- Reflection in the rank gives the sum over all flats. -/
  reflect_eq_sum : ∀ {M : Matroid α} [M.Finite], M.Loopless → (P M).reflect M.eRank.toNat =
    ∑ F ∈ Finset.Icc (⊥ : M.Flat) ⊤, (M ↾ F).characteristicPolynomial * P (M ／ F)

variable {P P' : Matroid α → ℤ[X]}

/-- A family satisfies the Kazhdan–Lusztig conditions exactly when it has the
normalization, degree bound and flat recursion on each finite loopless matroid. -/
theorem isKL_iff : IsKL P ↔
    ∀ (M : Matroid α) [M.Finite], M.Loopless →
      (M.eRank = 0 → P M = 1) ∧
      (0 < M.eRank → 2 * (P M).natDegree < M.eRank.toNat) ∧
      (P M).reflect M.eRank.toNat =
        ∑ F ∈ Finset.Icc (⊥ : M.Flat) ⊤, (M ↾ F).characteristicPolynomial * P (M ／ F) := by
  constructor
  · intro h M _ hM
    exact ⟨h.eq_one_of_eRank_eq_zero hM, h.two_mul_natDegree_lt hM, h.reflect_eq_sum hM⟩
  · intro h
    refine ⟨?_, fun hM ↦ (h _ hM).2.1, fun hM ↦ (h _ hM).2.2⟩
    intro M hM hr
    rw [eRank_eq_zero_iff, eq_loopyOn_iff_loops, loops_eq_empty] at hr
    obtain rfl := ground_eq_empty_iff.mp hr.1.symm
    exact (h _ hM).1 (eRank_emptyOn _)

/-- On a finite loopless matroid the difference between the reflection and the family
value is the sum over nonempty flats. -/
theorem IsKL.reflect_sub_self_eq_sum (h : IsKL P) {M : Matroid α} [M.Finite] (hM : M.Loopless) :
    (P M).reflect M.eRank.toNat - P M =
      ∑ F ∈ Finset.Ioc (⊥ : M.Flat) ⊤, (M ↾ F).characteristicPolynomial * P (M ／ F) := by
  rw [h.reflect_eq_sum hM, ← Finset.sum_Ioc_add_eq_sum_Icc bot_le]
  simp

/-- Two Kazhdan–Lusztig families on the same ambient type agree at every finite
loopless matroid. -/
theorem isKL_unique (h : IsKL P) (h' : IsKL P') (M : Matroid α) [hfin : M.Finite]
    (hM : M.Loopless) : P M = P' M := by
  induction M using (measure fun N : Matroid α ↦ N.E.ncard).wf.induction generalizing hfin with
  | h M ih =>
    obtain hr | hr := eq_zero_or_pos M.eRank
    · rw [h.eq_one_of_eRank_eq_zero hM hr, h'.eq_one_of_eRank_eq_zero hM hr]
    apply Polynomial.eq_of_reflect_sub_self_eq (h.two_mul_natDegree_lt hM hr)
      (h'.two_mul_natDegree_lt hM hr)
    rw [h.reflect_sub_self_eq_sum hM, h'.reflect_sub_self_eq_sum hM]
    refine Finset.sum_congr rfl fun F hF ↦ ?_
    rw [ih (M ／ F) ?_ F.isFlat.contract_loopless]
    refine Set.ncard_lt_ncard ?_ M.ground_finite
    rw [contract_ground]
    exact F.coe_subset_ground.sdiff_ssubset_of_nonempty
      (Set.nonempty_of_ssubset' (SetLike.coe_ssubset_coe.mpr (Finset.mem_Ioc.mp hF).1))

end TauCeti
