/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.NumberTheory.Hypergeometric.Hodge.Vector
public import TauCeti.NumberTheory.Hypergeometric.Hodge.Symmetry
import Mathlib.Tactic.NormNum

/-!
# Examples of Hodge symmetry

* For `zigzagHalfQuarter`, `-zigzagHalfQuarter = zigzagHalfQuarter`, so `swap` fixes its Hodge
  vector `[1, 1]`.
* The asymmetric pair `α = {1/4, 1/4, 1/2}`, `β = {1/3, 2/3, 1}` has `hodgeVector = [1, 2]`, and
  its swap has the reversed Hodge vector `[2, 1]`.
-/

public section

open Set TauCeti.Hypergeometric

namespace TauCeti.Hypergeometric.Examples

private theorem coe_ne_coe {x y : ℚ} (hx : x ∈ Ioc (0 : ℚ) 1) (hy : y ∈ Ioc (0 : ℚ) 1)
    (hxy : x ≠ y) : (x : AddCircle (1 : ℚ)) ≠ y :=
  (AddCircle.coe_eq_coe_iff_of_mem_Ioc (a := 0) (by simpa using hx) (by simpa using hy)).not.2 hxy

private theorem neg_coe_eq_coe {a b : ℚ} (h : -a - b = -1) :
    -((a : ℚ) : AddCircle (1 : ℚ)) = b := by
  refine sub_eq_zero.mp ?_
  rw [← AddCircle.coe_neg, ← AddCircle.coe_sub, h, AddCircle.coe_neg, AddCircle.coe_period,
    neg_zero]

-- Negating `zigzagHalfQuarter` fixes it, so swapping preserves its Hodge vector.
example : zigzagHalfQuarter.swap.hodgeVector = [1, 1] := by
  have hneg : -zigzagHalfQuarter = zigzagHalfQuarter := by
    ext1
    · simp only [Parameters.neg_α, zigzagHalfQuarter_α, Multiset.insert_eq_cons, Multiset.map_cons,
        Multiset.map_singleton]
      rw [neg_coe_eq_coe (b := 1 / 2) (by norm_num)]
    · simp only [Parameters.neg_β, zigzagHalfQuarter_β, Multiset.insert_eq_cons, Multiset.map_cons,
        Multiset.map_singleton]
      rw [neg_coe_eq_coe (b := 3 / 4) (by norm_num), neg_coe_eq_coe (b := 1 / 4) (by norm_num)]
      exact Multiset.pair_comm _ _
  rw [Parameters.hodgeVector_swap_of_neg_eq hneg]
  have hrec := recordedHeights_zigzagHalfQuarter
  obtain ⟨hmin, _, hw⟩ := zigzagHalfQuarter.minHeight_maxHeight_weight_of_recordedHeights
    (m := -1) (M := 0) (by simp [hrec]) (by simp [hrec]) (by simp [hrec]) (by simp [hrec])
  have hw1 : zigzagHalfQuarter.weight = 1 := by rw [hw]; omega
  simp [Parameters.hodgeVector_def, hw1, List.range_succ, Parameters.hodgeNumber_def, hmin, hrec]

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
    rep_coe_of_mem (show (1 / 4 : ℚ) ∈ Ioc 0 1 by norm_num), rep_half,
    rep_coe_of_mem (show (1 / 3 : ℚ) ∈ Ioc 0 1 by norm_num),
    rep_coe_of_mem (show (2 / 3 : ℚ) ∈ Ioc 0 1 by norm_num),
    rep_coe_of_mem (show (1 : ℚ) ∈ Ioc 0 1 by norm_num)]
  rcases hx with rfl | rfl <;> norm_num

private theorem recordedHeights_asymmetricQuarter :
    asymmetricQuarter.recordedHeights = {0, 1, 1} := by
  have hne : ((4⁻¹ : ℚ) : AddCircle (1 : ℚ)) ≠ ((2⁻¹ : ℚ) : AddCircle (1 : ℚ)) :=
    coe_ne_coe (by norm_num) (by norm_num) (by norm_num)
  have hα : asymmetricQuarter.α =
      {((1 / 4 : ℚ) : AddCircle (1 : ℚ)), ((1 / 4 : ℚ) : AddCircle (1 : ℚ)),
        ((1 / 2 : ℚ) : AddCircle (1 : ℚ))} := (rfl)
  simp [Parameters.recordedHeights_def, hα, Finset.sum_pair hne, hne, hne.symm,
    rep_coe_of_mem (show (4⁻¹ : ℚ) ∈ Ioc 0 1 by norm_num),
    rep_coe_of_mem (show (2⁻¹ : ℚ) ∈ Ioc 0 1 by norm_num),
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
