/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Dynamics.TopologicalEntropy.NetEntropy
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Analysis.Normed.Group.Uniform
import TauCeti.Dynamics.TopologicalEntropy.DynamicalDistance

/-!
# Bowen covering estimates for additive endomorphisms

The Bowen ball at zero of a map fixing zero consists of the points whose iterates stay small in
norm. Every Bowen ball of a continuous additive endomorphism is a translate of the ball at zero.
A dynamical net packs disjoint translates of this ball. Its cardinality is therefore bounded by
the reciprocal of the ball's Haar probability. The comparison between dynamical nets and covers
also bounds the cardinality of a spanning set at twice the radius. Conversely, the translates
centered at the points of a dynamical cover fill the group, so its cardinality is at least this
reciprocal. Hence the topological entropy is given by the growth rates of the reciprocal
probabilities
(`MeasureTheory.Measure.coverEntropy_eq_iSup_expGrowthSup_inv_measure_dynEntourage_ball`).

## References

* R. Bowen, *Entropy for group endomorphisms and homogeneous spaces*, Trans. Amer. Math. Soc. 153
  (1971), 401–414.
* P. Walters, *An Introduction to Ergodic Theory*, Graduate Texts in Mathematics 79, Springer,
  1982, §8.4.
-/

public section

open Dynamics ExpGrowth Filter MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Function SetRel

namespace Dynamics

variable {G : Type*} [SeminormedAddCommGroup G]

/-- The Bowen ball at zero of a map fixing zero is the set of points whose first `n` iterates
have norm below `r`. -/
theorem dynEntourage_dist_lt_ball_zero {T : G → G} (hT : T 0 = 0) (r : ℝ) (n : ℕ) :
    (dynEntourage T {p | dist p.1 p.2 < r} n).ball 0 = {x | ∀ k < n, ‖T^[k] x‖ < r} := by
  ext x
  simp only [SetRel.mem_ball, mem_dynEntourage, mem_ofPred_eq]
  refine forall₂_congr fun k _ ↦ ?_
  rw [Function.iterate_fixed hT k, dist_zero_right]

end Dynamics

namespace AddMonoidHom

variable {G : Type*} [SeminormedAddCommGroup G]

/-- A Bowen ball for an additive endomorphism is the translate of the ball at zero. -/
theorem dynEntourage_dist_lt_ball_eq_preimage_add (T : G →+ G) (r : ℝ) (n : ℕ) (x : G) :
    (dynEntourage T {p | dist p.1 p.2 < r} n).ball x =
      (fun y ↦ -x + y) ⁻¹' (dynEntourage T {p | dist p.1 p.2 < r} n).ball 0 := by
  ext y
  simp only [mem_preimage, mem_ball_dynEntourage, iterate_map_zero, iterate_map_add,
    iterate_map_neg]
  refine forall₂_congr fun k _ ↦ ?_
  simp only [SetRel.mem_ball, mem_ofPred_eq]
  rw [dist_zero_right, neg_add_eq_sub, ← dist_eq_norm]

end AddMonoidHom

namespace MeasureTheory.Measure

variable {G : Type*} [SeminormedAddCommGroup G]
variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsAddLeftInvariant μ]

/-- All Bowen balls of the same radius and horizon have the same measure. -/
theorem measure_dynEntourage_dist_lt_ball (T : G →+ G) (r : ℝ) (n : ℕ) (x : G) :
    μ ((dynEntourage T {p | dist p.1 p.2 < r} n).ball x) =
      μ ((dynEntourage T {p | dist p.1 p.2 < r} n).ball 0) := by
  rw [T.dynEntourage_dist_lt_ball_eq_preimage_add, measure_preimage_add]

/-- The cardinality of a finite dynamical net times the measure of the Bowen ball at zero of the
same radius and horizon is at most the total measure of the group. -/
theorem card_mul_measure_dynEntourage_dist_lt_ball_le (T : G →+ G) (hT : Continuous T)
    {r : ℝ} {n : ℕ} {s : Finset G}
    (hs : IsDynNetIn T univ {p | dist p.1 p.2 < r} n s) :
    (s.card : ℝ≥0∞) * μ ((dynEntourage T {p | dist p.1 p.2 < r} n).ball 0) ≤ μ univ := by
  let U : SetRel G G := {p | dist p.1 p.2 < r}
  have hsymm : U.IsSymm := ⟨fun x y h ↦ by
    simpa only [U, mem_ofPred_eq, dist_comm] using h⟩
  have hi : (dynEntourage T U n).inv = dynEntourage T U n :=
    SetRel.inv_eq_self _
  have hsU : IsDynNetIn T univ U n s := hs
  have hd : (s : Set G).PairwiseDisjoint fun x ↦ (dynEntourage T U n).ball x := by
    simpa only [hi] using hsU.2
  calc (s.card : ℝ≥0∞) * μ ((dynEntourage T U n).ball 0)
      = ∑ x ∈ s, μ ((dynEntourage T U n).ball x) := by
        simp only [U, measure_dynEntourage_dist_lt_ball μ T r n, Finset.sum_const, nsmul_eq_mul]
    _ = μ (⋃ x ∈ s, (dynEntourage T U n).ball x) :=
      (measure_biUnion_finset hd fun x _ ↦
        (TauCeti.isOpen_dynEntourage_dist_lt_ball hT r n x).measurableSet).symm
    _ ≤ μ univ := measure_mono (subset_univ _)

/-- The maximal Bowen-net cardinality is bounded by reciprocal Bowen-ball probability. -/
theorem netMaxcard_dist_lt_toENNReal_le_inv_measure_dynEntourage_ball [IsProbabilityMeasure μ]
    (T : G →+ G) (hT : Continuous T) (r : ℝ) (n : ℕ) :
    (netMaxcard T univ {p | dist p.1 p.2 < r} n).toENNReal ≤
      (μ ((dynEntourage T {p | dist p.1 p.2 < r} n).ball 0))⁻¹ := by
  rw [netMaxcard]
  simp only [ENat.toENNReal_iSup, ENat.toENNReal_coe]
  exact iSup₂_le fun _ hs ↦ ENNReal.le_inv_iff_mul_le.2 <|
    (card_mul_measure_dynEntourage_dist_lt_ball_le μ T hT hs).trans_eq measure_univ

/-- A spanning set at twice the radius has minimal cardinality at most the reciprocal of the
smaller Bowen-ball probability. -/
theorem coverMincard_dist_lt_two_mul_toENNReal_le_inv_measure_dynEntourage_ball
    [IsProbabilityMeasure μ] (T : G →+ G) (hT : Continuous T) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    (coverMincard T univ {p | dist p.1 p.2 < 2 * r} n).toENNReal ≤
      (μ ((dynEntourage T {p | dist p.1 p.2 < r} n).ball 0))⁻¹ := by
  let U : SetRel G G := {p | dist p.1 p.2 < r}
  have hsymm : U.IsSymm := ⟨fun x y h ↦ by
    simpa only [U, mem_ofPred_eq, dist_comm] using h⟩
  have hrefl : U.IsRefl := ⟨fun x ↦ by
    simpa only [U, mem_ofPred_eq, dist_self] using hr⟩
  have hcomp : U ○ U ⊆ {p | dist p.1 p.2 < 2 * r} := by
    rintro ⟨x, z⟩ h
    obtain ⟨y, hxy, hyz⟩ := SetRel.mem_comp.1 h
    simp only [U, mem_ofPred_eq] at hxy hyz ⊢
    exact (dist_triangle x y z).trans_lt (by linarith)
  exact (ENat.toENNReal_mono ((coverMincard_antitone T univ n hcomp).trans
    (coverMincard_le_netMaxcard T univ n))).trans
      (netMaxcard_dist_lt_toENNReal_le_inv_measure_dynEntourage_ball μ T hT r n)

/-- The total measure of the group is at most the cardinality of a finite dynamical cover times the
measure of the Bowen ball at zero of the same radius and horizon. -/
theorem measure_univ_le_card_mul_measure_dynEntourage_dist_lt_ball (T : G →+ G) {r : ℝ} {n : ℕ}
    {s : Finset G} (hs : IsDynCoverOf T univ {p | dist p.1 p.2 < r} n s) :
    μ univ ≤ s.card * μ ((dynEntourage T {p | dist p.1 p.2 < r} n).ball 0) := by
  have hcover : univ ⊆ ⋃ x ∈ s, (dynEntourage T {p | dist p.1 p.2 < r} n).ball x := by
    simpa only [Finset.mem_coe] using SetRel.IsCover.subset_iUnion_ball hs
  calc μ univ ≤ ∑ x ∈ s, μ ((dynEntourage T {p | dist p.1 p.2 < r} n).ball x) :=
        (measure_mono hcover).trans (measure_biUnion_finset_le s _)
    _ = s.card * μ ((dynEntourage T {p | dist p.1 p.2 < r} n).ball 0) := by
        simp only [measure_dynEntourage_dist_lt_ball μ T r n, Finset.sum_const, nsmul_eq_mul]

/-- The minimal cardinality of a dynamical cover is at least the reciprocal Bowen-ball
probability. -/
theorem inv_measure_dynEntourage_ball_le_coverMincard_dist_lt_toENNReal [IsProbabilityMeasure μ]
    (T : G →+ G) (r : ℝ) (n : ℕ) :
    (μ ((dynEntourage T {p | dist p.1 p.2 < r} n).ball 0))⁻¹ ≤
      (coverMincard T univ {p | dist p.1 p.2 < r} n).toENNReal := by
  rcases eq_top_or_lt_top (coverMincard T univ {p | dist p.1 p.2 < r} n) with h | h
  · simp [h]
  · obtain ⟨s, hs, hcard⟩ := (coverMincard_finite_iff _ _ _ _).1 h
    rw [← hcard, ENat.toENNReal_coe, ← one_div]
    exact ENNReal.div_le_of_le_mul <| measure_univ.symm.trans_le
      (measure_univ_le_card_mul_measure_dynEntourage_dist_lt_ball μ T hs)

/-- **The entropy of an additive endomorphism from the volumes of Bowen balls.** The topological
entropy is the supremum over the radii of the upper growth rates of reciprocal Bowen-ball
probabilities. -/
theorem coverEntropy_eq_iSup_expGrowthSup_inv_measure_dynEntourage_ball
    [IsProbabilityMeasure μ] (T : G →+ G) (hT : Continuous T) :
    coverEntropy T univ = ⨆ (r : ℝ) (_ : 0 < r),
      expGrowthSup fun n ↦ (μ ((dynEntourage T {p | dist p.1 p.2 < r} n).ball 0))⁻¹ := by
  refine le_antisymm ?_ ?_
  · rw [coverEntropy_eq_iSup_basis_netEntropyEntourage Metric.uniformity_basis_dist]
    exact iSup₂_mono fun r _ ↦ expGrowthSup_monotone fun n ↦
      netMaxcard_dist_lt_toENNReal_le_inv_measure_dynEntourage_ball μ T hT r n
  · rw [coverEntropy_eq_iSup_basis Metric.uniformity_basis_dist]
    exact iSup₂_mono fun r _ ↦ expGrowthSup_monotone fun n ↦
      inv_measure_dynEntourage_ball_le_coverMincard_dist_lt_toENNReal μ T r n

end MeasureTheory.Measure
