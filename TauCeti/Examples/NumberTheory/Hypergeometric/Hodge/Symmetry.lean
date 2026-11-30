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

-- Negating `zigzagHalfQuarter` fixes it, so swapping preserves its Hodge vector.
example : zigzagHalfQuarter.swap.hodgeVector = [1, 1] := by
  have hneg : -zigzagHalfQuarter = zigzagHalfQuarter := by
    ext1
    · simp only [Parameters.neg_α, zigzagHalfQuarter_α, Multiset.insert_eq_cons, Multiset.map_cons,
        Multiset.map_singleton]
      have h2 : -((1 / 2 : ℚ) : AddCircle (1 : ℚ)) = ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) :=
        sub_eq_zero.mp (by rw [← AddCircle.coe_neg, ← AddCircle.coe_sub]; norm_num)
      rw [h2]
    · simp only [Parameters.neg_β, zigzagHalfQuarter_β, Multiset.insert_eq_cons, Multiset.map_cons,
        Multiset.map_singleton]
      have h14 : -((1 / 4 : ℚ) : AddCircle (1 : ℚ)) = ((3 / 4 : ℚ) : AddCircle (1 : ℚ)) :=
        sub_eq_zero.mp (by rw [← AddCircle.coe_neg, ← AddCircle.coe_sub]; norm_num)
      have h34 : -((3 / 4 : ℚ) : AddCircle (1 : ℚ)) = ((1 / 4 : ℚ) : AddCircle (1 : ℚ)) :=
        sub_eq_zero.mp (by rw [← AddCircle.coe_neg, ← AddCircle.coe_sub]; norm_num)
      rw [h14, h34]
      exact Multiset.pair_comm _ _
  rw [Parameters.hodgeVector_swap_of_neg_eq hneg]
  exact (weight_hodgeVector_of_recordedHeights (m := -1)
    (by simpa using recordedHeights_zigzagHalfQuarter)).2.2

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
      exact (AddCircle.coe_eq_coe_iff_of_mem_Ioc (a := 0) (by norm_num) (by norm_num)).not.2
        (by norm_num)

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
  have hne : ((1 / 4 : ℚ) : AddCircle (1 : ℚ)) ≠ ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ioc (a := 0) (by norm_num) (by norm_num)).not.2 (by norm_num)
  have hZ14 := countingFunction_asymmetricQuarter (.inl rfl)
  have hZ12 := countingFunction_asymmetricQuarter (.inr rfl)
  rw [Parameters.recordedHeights_def]
  have hα : asymmetricQuarter.α = ((1 / 4 : ℚ) : AddCircle (1 : ℚ)) ::ₘ
      ((1 / 4 : ℚ) : AddCircle (1 : ℚ)) ::ₘ {((1 / 2 : ℚ) : AddCircle (1 : ℚ))} := by
    simp [asymmetricQuarter, Multiset.insert_eq_cons]
  rw [hα, Multiset.toFinset_cons, Multiset.toFinset_cons, Multiset.toFinset_singleton,
    Finset.insert_idem, Finset.sum_insert (Finset.notMem_singleton.mpr hne), Finset.sum_singleton]
  have hc14 : Multiset.count ((1 / 4 : ℚ) : AddCircle (1 : ℚ))
      (((1 / 4 : ℚ) : AddCircle (1 : ℚ)) ::ₘ ((1 / 4 : ℚ) : AddCircle (1 : ℚ)) ::ₘ
        {((1 / 2 : ℚ) : AddCircle (1 : ℚ))}) = 2 := by
    rw [Multiset.count_cons_self, Multiset.count_cons_self, Multiset.count_singleton,
      ite_eq_right hne]
  have hc12 : Multiset.count ((1 / 2 : ℚ) : AddCircle (1 : ℚ))
      (((1 / 4 : ℚ) : AddCircle (1 : ℚ)) ::ₘ ((1 / 4 : ℚ) : AddCircle (1 : ℚ)) ::ₘ
        {((1 / 2 : ℚ) : AddCircle (1 : ℚ))}) = 1 := by
    rw [Multiset.count_cons_of_ne hne.symm, Multiset.count_cons_of_ne hne.symm,
      Multiset.count_singleton, ite_eq_left rfl]
  rw [hc14, hc12, rep_coe_of_mem (show (1 / 4 : ℚ) ∈ Ioc 0 1 by norm_num), rep_half, hZ14, hZ12]
  rw [show (Multiset.range 2).map (fun j : ℕ ↦ (2 : ℤ) - 1 - j) = {0, 1} by
      simp [Multiset.range_succ, Multiset.insert_eq_cons],
    show (Multiset.range 1).map (fun j : ℕ ↦ (2 : ℤ) - 1 - j) = {1} by
      simp [Multiset.range_succ],
    Multiset.insert_eq_cons, Multiset.insert_eq_cons, Multiset.insert_eq_cons,
    Multiset.cons_add, Multiset.singleton_add]

example : asymmetricQuarter.hodgeVector = [1, 2] ∧
    asymmetricQuarter.swap.hodgeVector = [2, 1] := by
  have hrec := recordedHeights_asymmetricQuarter
  obtain ⟨hmin, _, hw⟩ := minHeight_maxHeight_weight_of_recordedHeights (P := asymmetricQuarter)
    (m := 0) (M := 1) (by simp [hrec]) (by simp [hrec]) (by simp [hrec]) (by simp [hrec])
  have hw1 : asymmetricQuarter.weight = 1 := by rw [hw]; omega
  have hv : asymmetricQuarter.hodgeVector = [1, 2] := by
    simp [Parameters.hodgeVector_def, hw1, List.range_succ, Parameters.hodgeNumber_def, hmin, hrec]
  refine ⟨hv, ?_⟩
  rw [asymmetricQuarter.hodgeVector_swap, hv]
  rfl

end TauCeti.Hypergeometric.Examples
