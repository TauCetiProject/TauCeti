/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Local integral and L² bounds for holomorphic functions

Holomorphic functions with values in a complete complex normed space satisfy the mean-value
norm bound and a local evaluation estimate in terms of their class in `L²(μ)`, for any measure `μ`
that dominates Lebesgue measure near the point up to a finite factor; for instance Lebesgue
measure restricted to the open domain, which need not have finite measure.

## References

* J. B. Conway, *Functions of One Complex Variable II*, Chapter I.
-/

public noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology InnerProductSpace
open scoped ENNReal

namespace TauCeti.HolomorphicFunctions

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {U : Opens ℂ}

/-- The norm at a point is bounded by the average norm on any ball whose closure lies in the
holomorphic domain. -/
theorem norm_le_ball_integral {f : ℂ → F} (hf : DifferentiableOn ℂ f U)
    {x : ℂ} {r : ℝ} (hr : 0 < r) (hball : closedBall x r ⊆ U) :
    ‖f x‖ ≤ (volume.real (ball (0 : ℂ) r))⁻¹ * ∫ y in ball x r, ‖f y‖ := by
  have hh : HarmonicOnNhd f (closedBall x r) := fun y hy ↦
    (hf.analyticAt (U.isOpen.mem_nhds (hball hy))).harmonicAt
  have hpos : 0 < volume.real (ball x r) :=
    Metric.measureReal_ball_pos volume x hr
  have heq := hh.setIntegral_ball_eq (μ := volume)
  calc
    ‖f x‖ = (volume.real (ball x r))⁻¹ * ‖∫ y in ball x r, f y‖ := by
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos hpos, ← mul_assoc,
        inv_mul_cancel₀ hpos.ne', one_mul]
    _ ≤ (volume.real (ball x r))⁻¹ * ∫ y in ball x r, ‖f y‖ :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.2 hpos.le)
    _ = _ := by rw [Measure.addHaar_real_ball_center]

/-- Local evaluation of a holomorphic representative is controlled by the `L²(μ)` norm of its
class, with an explicit constant depending on the radius and on `c`, whenever Lebesgue measure on
the ball is at most `c • μ`. -/
theorem norm_le_Lp_norm {μ : Measure ℂ} {u : Lp F 2 μ} {f : ℂ → F} (hf : DifferentiableOn ℂ f U)
    (hu : u =ᵐ[μ] f) {x : ℂ} {r : ℝ} (hr : 0 < r) (hball : closedBall x r ⊆ U) {c : ℝ≥0∞}
    (hc : c ≠ ∞) (hle : volume.restrict (ball x r) ≤ c • μ) :
    ‖f x‖ ≤ (volume.real (ball (0 : ℂ) r))⁻¹ * ((volume (ball (0 : ℂ) r)) ^ (1 / 2 : ℝ)).toReal *
      (c ^ (1 / 2 : ℝ)).toReal * ‖u‖ := by
  have hac : volume.restrict (ball x r) ≪ μ := Measure.absolutelyContinuous_of_le_smul hle
  have hae : (u : ℂ → F) =ᵐ[volume.restrict (ball x r)] f := hac.ae_le hu
  have hfm := ((Lp.aestronglyMeasurable u).mono_ac hac).congr hae
  have htwo : eLpNorm f 2 (volume.restrict (ball x r)) ≤ c ^ (1 / 2 : ℝ) * eLpNorm u 2 μ := by
    rw [← eLpNorm_congr_ae hae]
    refine (eLpNorm_mono_measure _ hle).trans_eq ?_
    rw [eLpNorm_smul_measure_of_ne_zero_of_ne_top two_ne_zero ENNReal.ofNat_ne_top, smul_eq_mul]
    norm_num
  have hbound := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) one_le_two hfm
  have hpow : ((volume.restrict (ball x r)) univ) ^
      (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) =
      volume (ball (0 : ℂ) r) ^ (1 / 2 : ℝ) := by
    norm_num [Measure.addHaar_ball_center]
  rw [hpow] at hbound
  have hfin : c ^ (1 / 2 : ℝ) * eLpNorm u 2 μ * volume (ball (0 : ℂ) r) ^ (1 / 2 : ℝ) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hc)
      (Lp.eLpNorm_ne_top u)) (ENNReal.rpow_ne_top_of_nonneg (by norm_num) measure_ball_lt_top.ne)
  have hone := ENNReal.toReal_mono hfin (hbound.trans
    (mul_le_mul htwo le_rfl (by positivity) (by positivity)))
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← Lp.norm_def] at hone
  have hint : ∫ y in ball x r, ‖f y‖ = (eLpNorm f 1 (volume.restrict (ball x r))).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm hfm]
    exact integral_norm_eq_lintegral_eNorm hfm
  refine (norm_le_ball_integral hf hr hball).trans ?_
  rw [hint]
  calc (volume.real (ball (0 : ℂ) r))⁻¹ * (eLpNorm f 1 (volume.restrict (ball x r))).toReal
      ≤ (volume.real (ball (0 : ℂ) r))⁻¹ * ((c ^ (1 / 2 : ℝ)).toReal * ‖u‖ *
          ((volume (ball (0 : ℂ) r)) ^ (1 / 2 : ℝ)).toReal) :=
        mul_le_mul_of_nonneg_left hone (by positivity)
    _ = _ := by ring

/-- **Uniform local evaluation on compact sets.** If Lebesgue measure on each compact subset of
`U` is at most a finite multiple of `μ`, the values on a compact subset `K` of `U` of holomorphic
representatives of classes `u ∈ L²(μ)` are bounded by a constant, depending only on `K`, `U` and
`μ` (not on `u` or the representative), times `‖u‖`. -/
theorem exists_norm_le_mul_Lp_norm {μ : Measure ℂ}
    (hμ : ∀ K, IsCompact K → K ⊆ U → ∃ c ≠ ∞, volume.restrict K ≤ c • μ)
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Lp F 2 μ) (f : ℂ → F), DifferentiableOn ℂ f U → u =ᵐ[μ] f →
      ∀ x ∈ K, ‖f x‖ ≤ C * ‖u‖ := by
  obtain ⟨r, hr, hrU⟩ := hK.exists_cthickening_subset_open U.isOpen hKU
  obtain ⟨c, hc, hle⟩ := hμ _ (hK.cthickening (r := r)) hrU
  refine ⟨(volume.real (ball (0 : ℂ) r))⁻¹ * ((volume (ball (0 : ℂ) r)) ^ (1 / 2 : ℝ)).toReal *
    (c ^ (1 / 2 : ℝ)).toReal, by positivity, fun u f hf hu x hx ↦ ?_⟩
  have hsub : closedBall x r ⊆ cthickening r K := closedBall_subset_cthickening hx r
  exact norm_le_Lp_norm hf hu hr (hsub.trans hrU) hc
    ((Measure.restrict_mono_set volume (ball_subset_closedBall.trans hsub)).trans hle)

end TauCeti.HolomorphicFunctions
