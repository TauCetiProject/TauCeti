/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.NumberTheory.Hypergeometric.Hodge.Vector
public import TauCeti.NumberTheory.Hypergeometric.Hodge.Symmetry
import Mathlib.Tactic.NormNum
import TauCeti.Algebra.AddCircle

/-!
# Examples of Hodge symmetry

* For `zigzagHalfQuarter`, `-zigzagHalfQuarter = zigzagHalfQuarter`, so `swap` fixes its Hodge
  vector `[1, 1]`.
* The asymmetric pair `α = {1/4, 1/4, 1/2}`, `β = {1/3, 2/3, 1}` has `hodgeVector = [1, 2]`, and
  its swap has the reversed Hodge vector `[2, 1]`.
-/

public section

open TauCeti.Hypergeometric

namespace TauCeti.Hypergeometric.Examples

-- Negating `zigzagHalfQuarter` fixes it, so swapping preserves its Hodge vector.
example : zigzagHalfQuarter.swap.hodgeVector = [1, 1] := by
  have hneg : -zigzagHalfQuarter = zigzagHalfQuarter := by
    ext1
    · simp only [Parameters.neg_α, zigzagHalfQuarter_α, Multiset.insert_eq_cons, Multiset.map_cons,
        Multiset.map_singleton]
      rw [AddCircle.neg_coe_eq_coe_of_add_eq (b := 1 / 2) (by norm_num)]
    · simp only [Parameters.neg_β, zigzagHalfQuarter_β, Multiset.insert_eq_cons, Multiset.map_cons,
        Multiset.map_singleton]
      rw [AddCircle.neg_coe_eq_coe_of_add_eq (b := 3 / 4) (by norm_num),
        AddCircle.neg_coe_eq_coe_of_add_eq (b := 1 / 4) (by norm_num)]
      exact Multiset.pair_comm _ _
  rw [Parameters.hodgeVector_swap_of_neg_eq hneg, hodgeVector_zigzagHalfQuarter]

/-- An asymmetric pair `α = {1/4, 1/4, 1/2}`, `β = {1/3, 2/3, 1}` with non-palindromic
Hodge vector `(1, 2)`. -/
noncomputable def asymmetricQuarter : Parameters where
  α := {((1 / 4 : ℚ) : AddCircle (1 : ℚ)), ((1 / 4 : ℚ) : AddCircle (1 : ℚ)),
    ((1 / 2 : ℚ) : AddCircle (1 : ℚ))}
  β := {((1 / 3 : ℚ) : AddCircle (1 : ℚ)), ((2 / 3 : ℚ) : AddCircle (1 : ℚ)),
    ((1 : ℚ) : AddCircle (1 : ℚ))}
  card_eq := rfl
  disjoint := by
    rw [Multiset.disjoint_iff_ne]
    rintro x hx y hy
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      exact coe_ne_coe (by norm_num) (by norm_num) (by norm_num)

private theorem countingFunction_asymmetricQuarter {x : ℚ} (hx : x = 1 / 4 ∨ x = 1 / 2) :
    asymmetricQuarter.countingFunction x = 2 := by
  simp only [Parameters.countingFunction_def, asymmetricQuarter, Multiset.insert_eq_cons,
    Multiset.filter_cons, Multiset.filter_singleton,
    rep_coe_of_mem (q := 1 / 4) (by norm_num), rep_half,
    rep_coe_of_mem (q := 1 / 3) (by norm_num),
    rep_coe_of_mem (q := 2 / 3) (by norm_num),
    rep_coe_of_mem (q := 1) (by norm_num)]
  rcases hx with rfl | rfl <;> norm_num

private theorem recordedHeights_asymmetricQuarter :
    asymmetricQuarter.recordedHeights = {0, 1, 1} := by
  have hne : ((4⁻¹ : ℚ) : AddCircle (1 : ℚ)) ≠ ((2⁻¹ : ℚ) : AddCircle (1 : ℚ)) :=
    coe_ne_coe (by norm_num) (by norm_num) (by norm_num)
  have hα : asymmetricQuarter.α =
      {((1 / 4 : ℚ) : AddCircle (1 : ℚ)), ((1 / 4 : ℚ) : AddCircle (1 : ℚ)),
        ((1 / 2 : ℚ) : AddCircle (1 : ℚ))} := (rfl)
  simp [Parameters.recordedHeights_def, hα, Finset.sum_pair hne, hne, hne.symm,
    rep_coe_of_mem (q := 4⁻¹) (by norm_num),
    rep_coe_of_mem (q := 2⁻¹) (by norm_num),
    countingFunction_asymmetricQuarter (x := 4⁻¹) (.inl (by norm_num)),
    countingFunction_asymmetricQuarter (x := 2⁻¹) (.inr (by norm_num)),
    Multiset.range_succ, Multiset.insert_eq_cons]

example : asymmetricQuarter.hodgeVector = [1, 2] ∧
    asymmetricQuarter.swap.hodgeVector = [2, 1] := by
  have hrec := recordedHeights_asymmetricQuarter
  obtain ⟨hmin, _, hw⟩ := asymmetricQuarter.minHeight_maxHeight_weight_of_recordedHeights
    (m := 0) (M := 1) (by simp [hrec]) (by simp [hrec]) (by simp [hrec]) (by simp [hrec])
  have hw1 : asymmetricQuarter.weight = 1 := by rw [hw]; omega
  have hv : asymmetricQuarter.hodgeVector = [1, 2] := by
    simp [Parameters.hodgeVector_def, hw1, List.range_succ, Parameters.hodgeNumber_def, hmin, hrec]
  refine ⟨hv, ?_⟩
  rw [asymmetricQuarter.hodgeVector_swap, hv]
  rfl

end TauCeti.Hypergeometric.Examples
