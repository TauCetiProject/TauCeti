/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca
-/
module

public import TauCeti.MeasureTheory.Integral.RieszPotential.Basic
import Mathlib.Tactic.TypeStar

/-!
# Riesz potentials of finite measures and dyadic ball masses

Integrating ball masses over their centers gives the total mass times the volume of a
ball. Under dyadic rescaling, the volume contributes one more power of the radius than the
codimension-one weight. The resulting geometric series bounds the average over centers.
For the dyadic mass estimate it suffices to assume local finiteness, since the balls are bounded.

The Riesz potential of a finite measure is finite at Haar-almost every point for positive
orders up to the dimension. The kernel is locally integrable in the Haar variable and bounded
outside the unit ball about its pole.
-/

public section

open Filter Metric Module Set
open scoped ENNReal Topology

namespace MeasureTheory

variable {k : ℕ}

local notation "D[" d "]" => EuclideanSpace ℝ (Fin d)

/-- In dimension `k + 2`, the masses that a finite measure assigns to the shrinking
dyadic closed balls, weighted by the inverse codimension-one scaling, have finite sum
at Lebesgue-almost every center. -/
private theorem ae_tsum_pow_mul_measure_closedBall_lt_top_of_isFiniteMeasure (μ : Measure D[k + 2])
    [IsFiniteMeasure μ] (R : ℝ) :
    ∀ᵐ p ∂volume,
      (∑' n : ℕ, (2 : ℝ≥0∞) ^ (n * (k + 1)) * μ (closedBall p (R / (2 : ℝ) ^ n))) < ∞ := by
  have hmeas (r : ℝ) : MeasurableSet {z : D[k + 2] × D[k + 2] | dist z.1 z.2 ≤ r} :=
    (isClosed_le (continuous_fst.dist continuous_snd) continuous_const).measurableSet
  have hsection (p : D[k + 2]) (r : ℝ) :
      Prod.mk p ⁻¹' {z : D[k + 2] × D[k + 2] | dist z.1 z.2 ≤ r} = closedBall p r := by
    ext q
    change (dist p q ≤ r) ↔ dist q p ≤ r
    rw [dist_comm p q]
  have hball (r : ℝ) : Measurable fun p : D[k + 2] ↦ μ (closedBall p r) := by
    simpa only [hsection] using measurable_measure_prodMk_left (ν := μ) (hmeas r)
  have havg (r : ℝ) :
      (∫⁻ p, μ (closedBall p r) ∂volume) = volume (closedBall (0 : D[k + 2]) r) * μ univ := by
    calc
      (∫⁻ p, μ (closedBall p r) ∂volume) =
          volume.prod μ {z : D[k + 2] × D[k + 2] | dist z.1 z.2 ≤ r} := by
        simp only [Measure.prod_apply (hmeas r), hsection]
      _ = volume (closedBall (0 : D[k + 2]) r) * μ univ := by
        rw [Measure.prod_apply_symm (hmeas r), ← lintegral_const]
        congr with q
        exact Measure.addHaar_closedBall_center volume q r
  have hscale (n : ℕ) :
      volume (closedBall (0 : D[k + 2]) (R / (2 : ℝ) ^ n)) =
        ((2 : ℝ≥0∞)⁻¹) ^ (n * (k + 2)) * volume (closedBall (0 : D[k + 2]) R) := by
    rw [div_eq_inv_mul, Measure.addHaar_closedBall_mul_of_pos volume (0 : D[k + 2])
      (by positivity), finrank_euclideanSpace_fin, ← inv_pow, ← pow_mul,
      ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  have hterm (n : ℕ) :
      (2 : ℝ≥0∞) ^ (n * (k + 1)) *
          (volume (closedBall (0 : D[k + 2]) (R / (2 : ℝ) ^ n)) * μ univ) =
        (volume (closedBall (0 : D[k + 2]) R) * μ univ) * ((2 : ℝ≥0∞)⁻¹) ^ n := by
    rw [hscale, show n * (k + 2) = n * (k + 1) + n by ring, pow_add, ← ENNReal.inv_pow]
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel (by positivity) (by simp),
      one_mul]
    ac_rfl
  apply ae_lt_top (Measurable.tsum fun _ ↦ (hball _).const_mul _)
  simp_rw [lintegral_tsum (fun _ ↦ ((hball _).const_mul _).aemeasurable),
    lintegral_const_mul _ (hball _), havg, hterm, ENNReal.tsum_mul_left,
    ENNReal.tsum_geometric_two]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top measure_closedBall_lt_top.ne (measure_ne_top _ _))
    (by simp)

/-- At almost every center in dimension `k + 2`, the masses of the shrinking dyadic closed
balls, weighted by the inverse codimension-one scaling, have finite sum. -/
theorem ae_tsum_pow_mul_measure_closedBall_lt_top (μ : Measure D[k + 2])
    [IsLocallyFiniteMeasure μ] (R : ℝ) :
    ∀ᵐ p ∂volume,
      (∑' n : ℕ, (2 : ℝ≥0∞) ^ (n * (k + 1)) * μ (closedBall p (R / (2 : ℝ) ^ n))) < ∞ := by
  let B (m : ℕ) := closedBall (0 : D[k + 2]) ((m : ℝ) + max R 0)
  have hlocal : ∀ᵐ p ∂volume, ∀ m : ℕ,
      (∑' n : ℕ, (2 : ℝ≥0∞) ^ (n * (k + 1)) * (μ.restrict (B m))
        (closedBall p (R / (2 : ℝ) ^ n))) < ∞ := by
    refine ae_all_iff.2 fun m ↦ ?_
    have : IsFiniteMeasure (μ.restrict (B m)) :=
      isFiniteMeasure_restrict.2 (isCompact_closedBall _ _).measure_lt_top.ne
    exact ae_tsum_pow_mul_measure_closedBall_lt_top_of_isFiniteMeasure (μ.restrict (B m)) R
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

/-- For Lebesgue-almost every center, the inverse codimension-one scaling of the mass in
dyadic closed balls tends to zero. -/
theorem ae_tendsto_pow_mul_measure_closedBall (μ : Measure D[k + 2])
    [IsLocallyFiniteMeasure μ] (R : ℝ) :
    ∀ᵐ p ∂volume,
      Tendsto (fun n : ℕ ↦ (2 : ℝ≥0∞) ^ (n * (k + 1)) * μ (closedBall p (R / (2 : ℝ) ^ n)))
        atTop (𝓝 0) :=
  (ae_tsum_pow_mul_measure_closedBall_lt_top μ R).mono
    fun _ hp ↦ ENNReal.tendsto_atTop_zero_of_tsum_ne_top hp.ne

end MeasureTheory

namespace TauCeti

open MeasureTheory

/-- The Riesz potential of a finite measure of positive order at most the dimension is finite
at Haar-almost every point. It is the potential of the constant function `1` for that measure. -/
theorem ae_rieszPotential_const_lt_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (ν μ : Measure E) [ν.IsAddHaarMeasure] [IsFiniteMeasure μ]
    {α : ℝ} (hα : 0 < α) (hαd : α ≤ finrank ℝ E) :
    ∀ᵐ p ∂ν, rieszPotential μ α (fun _ ↦ (1 : ℝ)) p < ∞ := by
  by_cases heq : α = (finrank ℝ E : ℝ)
  · exact Eventually.of_forall fun _ ↦ by simp [rieszPotential_def, heq]
  have hd : 0 < finrank ℝ E := by exact_mod_cast hα.trans_le hαd
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos hd
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hd
  let s : ℝ := α - finrank ℝ E
  have hs : s < 0 := sub_neg.mpr (lt_of_le_of_ne hαd heq)
  let K : E → ℝ≥0∞ := (ball 0 1).indicator fun z ↦ ‖z‖ₑ ^ s
  have hK : Measurable K := (show Measurable (fun z : E ↦ ‖z‖ₑ ^ s) by fun_prop).indicator
    measurableSet_ball
  have hKfinite : (∫⁻ z, K z ∂ν) < ∞ := by
    simp only [K, lintegral_indicator measurableSet_ball]
    have hint : IntegrableOn (fun z : E ↦ ‖z‖ ^ s) (ball 0 1) ν :=
      integrableOn_norm_rpow_ball (by dsimp only [s]; linarith)
    refine (lt_of_eq_of_lt (lintegral_congr_ae ?_) ((hasFiniteIntegral_iff_ofReal ?_).mp hint.2))
    · have hzero : ∀ᵐ z : E ∂ν, z ≠ 0 := ae_iff.2 (by simp)
      filter_upwards [ae_restrict_of_ae hzero (s := ball (0 : E) 1)] with z hz
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr hz)]
    · exact Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hprod : Measurable fun z : E × E ↦ K (z.1 - z.2) :=
    hK.comp (measurable_fst.sub measurable_snd)
  have hpotential : ∀ᵐ p ∂ν, (∫⁻ y, K (p - y) ∂μ) < ∞ := by
    refine ae_lt_top (hprod.lintegral_prod_right' (ν := μ)) ?_
    rw [lintegral_lintegral_swap (μ := ν) (ν := μ) (f := fun p y ↦ K (p - y)) hprod.aemeasurable]
    simp_rw [lintegral_sub_right_eq_self (μ := ν) K, lintegral_const]
    exact ENNReal.mul_ne_top hKfinite.ne (measure_ne_top μ univ)
  filter_upwards [hpotential] with p hp
  simp only [rieszPotential_def, eNorm_one, mul_one, ← show s = α - finrank ℝ E from rfl]
  calc
    (∫⁻ y, ‖p - y‖ₑ ^ s ∂μ) ≤ ∫⁻ y, K (p - y) + 1 ∂μ := by
      refine lintegral_mono fun y ↦ ?_
      by_cases hy : p - y ∈ ball (0 : E) 1
      · simp only [K, indicator_of_mem hy]
        exact le_self_add
      · refine (ENNReal.rpow_le_one_of_one_le_of_neg ?_ hs).trans le_add_self
        have hnorm : 1 ≤ ‖p - y‖ := by simpa [mem_ball, dist_eq_norm] using hy
        simpa using ENNReal.ofReal_le_ofReal hnorm
    _ < ∞ := by
      rw [lintegral_add_right _ measurable_const, lintegral_const, one_mul]
      exact ENNReal.add_lt_top.mpr ⟨hp, measure_lt_top μ univ⟩

end TauCeti
