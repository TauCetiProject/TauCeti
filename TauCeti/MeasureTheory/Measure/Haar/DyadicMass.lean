/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.TypeStar

/-!
# Dyadic ball masses at almost every center

Integrating ball masses over their centers gives the total mass times the Haar measure of a
ball. In positive dimension, dyadic rescaling contributes one more power of the radius than the
codimension-one weight. Thus the weighted masses are summable and tend to zero at almost every
center. Local finiteness suffices since the balls are bounded.

These estimates select centers where local coning can control the mass near the cone vertex.
-/

public section

open Filter Metric Module Set
open scoped ENNReal Topology

namespace MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

/-- In positive dimension, the masses that a finite measure assigns to shrinking dyadic
closed balls, weighted by the inverse codimension-one scaling, have finite sum
at Haar-almost every center. -/
private theorem ae_tsum_pow_mul_measure_closedBall_lt_top_of_isFiniteMeasure
    (μ ν : Measure E) [ν.IsAddHaarMeasure] [IsFiniteMeasure μ] (R : ℝ) :
    ∀ᵐ p ∂ν,
      (∑' n : ℕ, (2 : ℝ≥0∞) ^ (n * (finrank ℝ E - 1)) *
        μ (closedBall p (R / (2 : ℝ) ^ n))) < ∞ := by
  have hmeas (r : ℝ) : MeasurableSet {z : E × E | dist z.1 z.2 ≤ r} :=
    (isClosed_le (continuous_fst.dist continuous_snd) continuous_const).measurableSet
  have hsection (p : E) (r : ℝ) :
      Prod.mk p ⁻¹' {z : E × E | dist z.1 z.2 ≤ r} = closedBall p r := by
    ext q
    simp only [mem_preimage, mem_ofPred_eq, mem_closedBall, dist_comm p q]
  have hball (r : ℝ) : Measurable fun p : E ↦ μ (closedBall p r) := by
    simpa only [hsection] using measurable_measure_prodMk_left (ν := μ) (hmeas r)
  have havg (r : ℝ) :
      (∫⁻ p, μ (closedBall p r) ∂ν) = ν (closedBall (0 : E) r) * μ univ := by
    calc
      (∫⁻ p, μ (closedBall p r) ∂ν) =
          ν.prod μ {z : E × E | dist z.1 z.2 ≤ r} := by
        simp only [Measure.prod_apply (hmeas r), hsection]
      _ = ν (closedBall (0 : E) r) * μ univ := by
        rw [Measure.prod_apply_symm (hmeas r), ← lintegral_const]
        congr with q
        exact Measure.addHaar_closedBall_center ν q r
  have hscale (n : ℕ) :
      ν (closedBall (0 : E) (R / (2 : ℝ) ^ n)) =
        ((2 : ℝ≥0∞)⁻¹) ^ (n * finrank ℝ E) * ν (closedBall (0 : E) R) := by
    rw [div_eq_inv_mul, Measure.addHaar_closedBall_mul_of_pos ν (0 : E)
      (by positivity), ← inv_pow, ← pow_mul,
      ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  have hterm (n : ℕ) :
      (2 : ℝ≥0∞) ^ (n * (finrank ℝ E - 1)) *
          (ν (closedBall (0 : E) (R / (2 : ℝ) ^ n)) * μ univ) =
        (ν (closedBall (0 : E) R) * μ univ) * ((2 : ℝ≥0∞)⁻¹) ^ n := by
    have hexp : n * finrank ℝ E = n * (finrank ℝ E - 1) + n := by
      have hd : finrank ℝ E = (finrank ℝ E - 1) + 1 :=
        (Nat.sub_add_cancel Module.finrank_pos).symm
      calc n * finrank ℝ E = n * ((finrank ℝ E - 1) + 1) := congrArg (n * ·) hd
        _ = _ := by ring
    rw [hscale, hexp, pow_add, ← ENNReal.inv_pow]
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel (by positivity) (by simp),
      one_mul]
    ac_rfl
  apply ae_lt_top (Measurable.tsum fun _ ↦ (hball _).const_mul _)
  simp_rw [lintegral_tsum (fun _ ↦ ((hball _).const_mul _).aemeasurable),
    lintegral_const_mul _ (hball _), havg, hterm, ENNReal.tsum_mul_left,
    ENNReal.tsum_geometric_two]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top measure_closedBall_lt_top.ne (measure_ne_top _ _))
    (by simp)

/-- In a nontrivial finite-dimensional real normed space, the masses of shrinking dyadic
closed balls for a locally finite measure, weighted by the inverse codimension-one scaling,
have finite sum at Haar-almost every center. -/
theorem ae_tsum_pow_mul_measure_closedBall_lt_top (μ ν : Measure E) [ν.IsAddHaarMeasure]
    [IsLocallyFiniteMeasure μ] (R : ℝ) :
    ∀ᵐ p ∂ν,
      (∑' n : ℕ, (2 : ℝ≥0∞) ^ (n * (finrank ℝ E - 1)) *
        μ (closedBall p (R / (2 : ℝ) ^ n))) < ∞ := by
  let B (m : ℕ) := closedBall (0 : E) ((m : ℝ) + max R 0)
  have hlocal : ∀ᵐ p ∂ν, ∀ m : ℕ,
      (∑' n : ℕ, (2 : ℝ≥0∞) ^ (n * (finrank ℝ E - 1)) * (μ.restrict (B m))
        (closedBall p (R / (2 : ℝ) ^ n))) < ∞ := by
    refine ae_all_iff.2 fun m ↦ ?_
    have : IsFiniteMeasure (μ.restrict (B m)) :=
      isFiniteMeasure_restrict.2 (isCompact_closedBall _ _).measure_lt_top.ne
    exact ae_tsum_pow_mul_measure_closedBall_lt_top_of_isFiniteMeasure (μ.restrict (B m)) ν R
  filter_upwards [hlocal] with p hp
  obtain ⟨m, hm⟩ := exists_nat_ge ‖p‖
  have hinter (n : ℕ) : closedBall p (R / (2 : ℝ) ^ n) ∩ B m =
      closedBall p (R / (2 : ℝ) ^ n) := by
    have hrad : R / (2 : ℝ) ^ n ≤ max R 0 :=
      (div_le_div_of_nonneg_right (le_max_left R 0) (by positivity)).trans
        (div_le_self (le_max_right R 0) (one_le_pow₀ (by norm_num)))
    refine inter_eq_left.mpr (closedBall_subset_closedBall' ?_)
    rw [dist_zero_right]
    linarith
  simpa only [Measure.restrict_apply measurableSet_closedBall, hinter] using hp m

/-- For Haar-almost every center in positive dimension, the inverse codimension-one scaling
of the mass in dyadic closed balls tends to zero. -/
theorem ae_tendsto_pow_mul_measure_closedBall (μ ν : Measure E) [ν.IsAddHaarMeasure]
    [IsLocallyFiniteMeasure μ] (R : ℝ) :
    ∀ᵐ p ∂ν,
      Tendsto (fun n : ℕ ↦ (2 : ℝ≥0∞) ^ (n * (finrank ℝ E - 1)) *
        μ (closedBall p (R / (2 : ℝ) ^ n)))
        atTop (𝓝 0) :=
  (ae_tsum_pow_mul_measure_closedBall_lt_top μ ν R).mono
    fun _ hp ↦ ENNReal.tendsto_atTop_zero_of_tsum_ne_top hp.ne

end MeasureTheory.Measure
