/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# A weighted mean bound from the mass at a minimum

Put weight `w i * f (x i) ^ 2` at each node `x i`, where `f` takes the value one at
the minimum `lam`. The mass there is unchanged. A uniform bound on the weighted
gaps `(x i - lam) * f (x i) ^ 2` controls the contribution of the other nodes.
-/

public section

namespace TauCeti

/-- If `θ` is at most the mean with weights `w i * f (x i) ^ 2`, its excess over
`lam` is at most `B` times the ratio of the original mass away from `lam` to the
mass at `lam`. Repeated minima contribute their combined weight. -/
theorem le_add_mul_mass_ratio_of_le_weighted_mean {K ι : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype ι] {x w : ι → K} (hw : ∀ i, 0 ≤ w i)
    {lam B θ : K} (hmin : ∀ i, lam ≤ x i) {f : K → K} (hf : f lam = 1)
    (hB : ∀ i, x i ≠ lam → (x i - lam) * f (x i) ^ 2 ≤ B)
    (hm : 0 < ∑ i ∈ Finset.univ.filter (fun i ↦ x i = lam), w i)
    (hθ : θ * (∑ i, w i * f (x i) ^ 2) ≤ ∑ i, w i * (x i * f (x i) ^ 2)) :
    let mass := ∑ i ∈ Finset.univ.filter (fun i ↦ x i = lam), w i
    θ ≤ lam + B * (((∑ i, w i) - mass) / mass) := by
  classical
  let mass := ∑ i ∈ Finset.univ.filter (fun i ↦ x i = lam), w i
  let N := ∑ i, w i * f (x i) ^ 2
  let G := ∑ i, w i * ((x i - lam) * f (x i) ^ 2)
  have hN : mass ≤ N := by
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i _ _ ↦ mul_nonneg (hw i) (sq_nonneg _)) :
      (∑ i ∈ Finset.univ.filter (fun i ↦ x i = lam), w i * f (x i) ^ 2) ≤ N)
    exact (Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2, hf,
      one_pow, mul_one]).le
  have hG : G ≤ B * ((∑ i, w i) - mass) := by
    dsimp only [G, mass]
    rw [Finset.sum_filter, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases h : x i = lam
    · simp [h]
    · rw [ite_eq_right h, sub_zero, mul_comm B]
      exact mul_le_mul_of_nonneg_left (hB i h) (hw i)
  have h0 : 0 ≤ G := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hw i) (mul_nonneg (sub_nonneg.mpr (hmin i)) (sq_nonneg _))
  have hdiff : (θ - lam) * N ≤ G := by
    dsimp only [G, N]
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, mul_left_comm _ lam,
      ← Finset.mul_sum]
    exact sub_le_sub hθ le_rfl
  dsimp only
  rw [← mul_div_assoc, ← sub_le_iff_le_add', le_div_iff₀ hm]
  refine le_trans ?_ hG
  rcases le_total θ lam with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hm.le).trans h0
  · exact (mul_le_mul_of_nonneg_left hN (sub_nonneg.mpr h)).trans hdiff

end TauCeti
