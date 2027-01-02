/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.NeuralNetwork.ModernHopfield.Basic
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.InnerProductSpace.ScoreGap
import TauCeti.Analysis.SpecialFunctions.Softmax.Concentration
import TauCeti.Analysis.SpecialFunctions.Softmax.InnerProductMean
import TauCeti.Topology.MetricSpace.Contracting

/-!
# Retrieval in the modern Hopfield network

A gap between the self-score of a pattern and its scores against the other patterns
controls both the retrieval error and the derivative of the update. The update takes
values in the compact convex hull of the patterns, so the ambient space need not be complete.

## Main results

* `TauCeti.norm_modernUpdate_sub_le` strengthens Theorem 5 / A9 by replacing the maximum of the
  initial and fixed-point distances to the pattern in the exponent with the initial distance
  alone. It also caps the one-step error at twice the norm bound.
* `TauCeti.norm_fderiv_modernUpdate_le` and `TauCeti.lipschitzOnWith_modernUpdate_closedBall`
  give the contraction estimate with prefactor `4 β M² (N - 1)` for `N` patterns.
* `TauCeti.exists_unique_fixedPoint_closedBall` proves attraction to a unique fixed point
  whenever the ball is invariant by the error bound and the Lipschitz bound is below one
  (a variant of Theorem 4 / A8).

For two patterns separated from each other by `Δ > 2 r²`, the retrieval balls are disjoint
by `TauCeti.disjoint_closedBall_of_le_inner_sub` in
`TauCeti.Analysis.InnerProductSpace.InnerSeparation` (Definition 1).

The exponential estimates use `TauCeti.norm_sum_softmax_inner_smul_sub_le` and
`TauCeti.norm_fderiv_sum_softmax_inner_smul_le`. The fixed point result applies
`LipschitzOnWith.exists_unique_isFixedPt_of_mapsTo` to the ball and its intersection with
the convex hull.

## References

* H. Ramsauer et al., *Hopfield Networks is All You Need*, ICLR 2021, arXiv:2008.02217v3,
  Definition 1, Theorem 4 (Theorem A8) and Theorem 5 (Theorem A9).
-/

public section

noncomputable section

open scoped RealInnerProductSpace Topology
open Filter Metric

namespace TauCeti

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma modernUpdate_eq_sum_softmax (X : ι → E) (β : ℝ) :
    modernUpdate X β = fun ξ ↦ ∑ j, softmax (fun k ↦ β * ⟪X k, ξ⟫) j • X j := by
  funext ξ
  simp only [modernUpdate_def, softWeight_eq_softmax, Pi.smul_def, smul_eq_mul,
    patternScores_apply]

/-- The one-step error is at most `2 M` and decays exponentially in `β` when the
separation exceeds `2 M ‖ξ - X i‖`. -/
theorem norm_modernUpdate_sub_le (X : ι → E) {β : ℝ} (hβ : 0 ≤ β) {M Δ : ℝ}
    (hM : ∀ j, ‖X j‖ ≤ M) (i : ι)
    (hΔ : ∀ j ≠ i, Δ ≤ ⟪X i, X i⟫ - ⟪X i, X j⟫) (ξ : E) :
    ‖modernUpdate X β ξ - X i‖ ≤
      min (2 * M) (2 * (Fintype.card ι - 1) * M * Real.exp (-(β * (Δ - 2 * M * ‖ξ - X i‖)))) := by
  have : Nonempty ι := ⟨i⟩
  refine le_min ?_ ?_
  · apply mem_closedBall_iff_norm.mp
    refine convexHull_min ?_ (convex_closedBall _ _) (modernUpdate_mem_convexHull X β ξ)
    rintro _ ⟨j, rfl⟩
    exact mem_closedBall_iff_norm.mpr ((norm_sub_le_of_le (hM j) (hM i)).trans_eq (two_mul M).symm)
  rw [modernUpdate_eq_sum_softmax]
  exact norm_sum_softmax_inner_smul_sub_le ξ hβ hM hΔ

/-- The derivative norm is at most `4 β M² (N - 1)` times the exponential factor
in the one-step retrieval bound for `N` patterns. -/
theorem norm_fderiv_modernUpdate_le (X : ι → E) {β : ℝ} (hβ : 0 ≤ β) {M Δ : ℝ}
    (hM : ∀ j, ‖X j‖ ≤ M) (i : ι)
    (hΔ : ∀ j ≠ i, Δ ≤ ⟪X i, X i⟫ - ⟪X i, X j⟫) (ξ : E) :
    ‖fderiv ℝ (modernUpdate X β) ξ‖ ≤
      4 * β * M ^ 2 * (Fintype.card ι - 1) * Real.exp (-(β * (Δ - 2 * M * ‖ξ - X i‖))) := by
  rw [modernUpdate_eq_sum_softmax]
  refine (norm_fderiv_sum_softmax_inner_smul_le X β ξ (X i)).trans ?_
  have h := norm_sum_softmax_smul_sub_le (z := fun k ↦ β * ⟪X k, ξ⟫)
    (x := fun j ↦ ‖X j - X i‖ ^ 2) (i := i)
    (δ := β * (Δ - 2 * M * ‖ξ - X i‖)) (D := (2 * M) ^ 2)
    (fun j hj ↦ by
      linarith [mul_le_mul_of_nonneg_left
        (real_inner_le_real_inner_sub_add ξ (hM i) (hM j) (hΔ j hj)) hβ])
    (fun j _ ↦ by
      rw [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), sub_zero, Real.norm_of_nonneg
        (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sub_le_of_le (hM j) (hM i)).trans_eq (two_mul M).symm) 2)
  simp only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), sub_zero, smul_eq_mul] at h
  rw [abs_of_nonneg hβ]
  exact (mul_le_mul_of_nonneg_left ((Real.le_norm_self _).trans h) hβ).trans_eq (by ring)

/-- Uniform Lipschitz bound on the closed ball around a separated pattern. -/
theorem lipschitzOnWith_modernUpdate_closedBall (X : ι → E) {β : ℝ} (hβ : 0 ≤ β) {M Δ r : ℝ}
    (hM : ∀ j, ‖X j‖ ≤ M) (i : ι)
    (hΔ : ∀ j ≠ i, Δ ≤ ⟪X i, X i⟫ - ⟪X i, X j⟫) :
    LipschitzOnWith
      (4 * β * M ^ 2 * (Fintype.card ι - 1) * Real.exp (-(β * (Δ - 2 * M * r)))).toNNReal
      (modernUpdate X β) (closedBall (X i) r) := by
  refine (convex_closedBall (X i) r).lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ) ?_ ?_
  · intro ξ _
    rw [modernUpdate_eq_sum_softmax]
    exact (hasFDerivAt_sum_softmax_inner_smul X β ξ).differentiableAt
  intro ξ hξ
  have hcard : (0 : ℝ) ≤ Fintype.card ι - 1 :=
    sub_nonneg.mpr (by exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩)
  have hM₀ := (norm_nonneg _).trans (hM i)
  rw [mem_closedBall_iff_norm] at hξ
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  refine (norm_fderiv_modernUpdate_le X hβ hM i hΔ ξ).trans (le_trans ?_ (Real.le_coe_toNNReal _))
  gcongr

/-- If the retrieval bound keeps the ball invariant and the Lipschitz bound is below one,
the ball contains a unique fixed point attracting every initial state in the ball. -/
theorem exists_unique_fixedPoint_closedBall (X : ι → E) {β : ℝ} (hβ : 0 ≤ β) {M Δ r : ℝ}
    (hM : ∀ j, ‖X j‖ ≤ M) (i : ι)
    (hΔ : ∀ j ≠ i, Δ ≤ ⟪X i, X i⟫ - ⟪X i, X j⟫)
    (hself : min (2 * M) (2 * (Fintype.card ι - 1) * M *
      Real.exp (-(β * (Δ - 2 * M * r)))) ≤ r)
    (hL : 4 * β * M ^ 2 * (Fintype.card ι - 1) * Real.exp (-(β * (Δ - 2 * M * r))) < 1) :
    ∃ z ∈ closedBall (X i) r, modernUpdate X β z = z ∧
      (∀ w ∈ closedBall (X i) r, modernUpdate X β w = w → w = z) ∧
      ∀ ξ ∈ closedBall (X i) r,
        ‖modernUpdate X β ξ - z‖ ≤
            4 * β * M ^ 2 * (Fintype.card ι - 1) *
              Real.exp (-(β * (Δ - 2 * M * r))) * ‖ξ - z‖ ∧
          Tendsto (fun t ↦ (modernUpdate X β)^[t] ξ) atTop (𝓝 z) := by
  have : Nonempty ι := ⟨i⟩
  have hM₀ := (norm_nonneg _).trans (hM i)
  have hcard : (0 : ℝ) ≤ Fintype.card ι - 1 :=
    sub_nonneg.mpr (by exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩)
  have hr : 0 ≤ r := le_trans (by positivity) hself
  have hmaps : Set.MapsTo (modernUpdate X β) (closedBall (X i) r)
      (closedBall (X i) r ∩ convexHull ℝ (Set.range X)) := by
    intro ξ hξ
    refine ⟨?_, modernUpdate_mem_convexHull X β ξ⟩
    rw [mem_closedBall_iff_norm] at hξ ⊢
    refine (norm_modernUpdate_sub_le X hβ hM i hΔ ξ).trans (le_trans ?_ hself)
    gcongr
  have hLip := lipschitzOnWith_modernUpdate_closedBall (r := r) X hβ hM i hΔ
  have hL₀ : 0 ≤ 4 * β * M ^ 2 * (Fintype.card ι - 1) *
      Real.exp (-(β * (Δ - 2 * M * r))) := by positivity
  have hK := NNReal.coe_lt_one.mp ((Real.coe_toNNReal _ hL₀).trans_lt hL)
  have hc := ((Set.finite_range X).isCompact_convexHull ℝ).inter_left
    (isClosed_closedBall (x := X i) (ε := r))
  obtain ⟨z, hz, hfz, hu, ht⟩ := hLip.exists_unique_isFixedPt_of_mapsTo hK hmaps
    Set.inter_subset_left hc.isComplete ⟨X i, mem_closedBall_self hr⟩
  refine ⟨z, hz.1, hfz, hu, fun ξ hξ ↦ ⟨?_, ht ξ hξ⟩⟩
  simpa only [hfz.eq, dist_eq_norm, Real.coe_toNNReal _ hL₀]
    using hLip.dist_le_mul ξ hξ z hz.1

end TauCeti
