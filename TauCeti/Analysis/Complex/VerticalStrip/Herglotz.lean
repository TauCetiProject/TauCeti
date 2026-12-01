/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Poisson.Integral
public import TauCeti.Analysis.Complex.VerticalStrip.UnitDisc

/-!
# Herglotz–Riesz multipliers on the vertical strip

Given `0 < θ < 1`, `δ > 0`, and continuous real boundary data `ψ` on `sphere 0 1`, pulling back
the exponential of the Herglotz–Riesz integral on a concentric disc `closedBall 0 r` (`r ∈ (0, 1)`)
along `TauCeti.stripToUnitDisc θ` produces a bounded holomorphic multiplier `c` on the unit
vertical strip with `c θ = 1` and
`‖c z‖ = exp (circleAverage ψ 0 1 - planarPoissonIntegral ψ 0 1 (r * stripToUnitDisc θ z))`,
arbitrarily close on `sphere 0 1` to `ψ` (`TauCeti.exists_herglotz_multiplier`).

## Main results

* `TauCeti.exists_herglotz_multiplier`: existence of a bounded holomorphic strip multiplier from
  continuous data on the unit circle.
-/

public noncomputable section

open Complex Complex.HadamardThreeLines TauCeti.Complex.HadamardThreeLines
open Filter Metric Real Set
open scoped Topology

namespace TauCeti

/-- For `0 < θ < 1`, `0 < δ`, and real boundary data `ψ` continuous on `sphere 0 1`, there exist
`r ∈ (0, 1)`, a scalar function `c` holomorphic on `verticalStrip 0 1` and continuous and bounded
on `verticalClosedStrip 0 1` with `c θ = 1`, whose modulus on the closed strip is
`exp (circleAverage ψ 0 1 - planarPoissonIntegral ψ 0 1 (r * stripToUnitDisc θ z))` while the
radial Poisson approximation on `sphere 0 |1|` stays within `δ` of `ψ`. -/
theorem exists_herglotz_multiplier {θ δ : ℝ} (hθ : θ ∈ Ioo 0 1) (hδ : 0 < δ)
    {ψ : ℂ → ℝ} (hψ : ContinuousOn ψ (sphere 0 1)) :
    ∃ (r : ℝ) (c : ℂ → ℂ) (K : ℝ), r ∈ Ioo 0 1 ∧
      DiffContOnCl ℂ c (verticalStrip 0 1) ∧
      (∀ z ∈ verticalClosedStrip 0 1, ‖c z‖ ≤ K) ∧
      c θ = 1 ∧
      (∀ ζ ∈ sphere 0 |1|, |ψ ζ - planarPoissonIntegral ψ 0 1 ((r : ℂ) * ζ)| < δ) ∧
      ∀ z ∈ verticalClosedStrip 0 1,
        ‖c z‖ = Real.exp (circleAverage ψ 0 1 -
          planarPoissonIntegral ψ 0 1 ((r : ℂ) * stripToUnitDisc θ z)) := by
  have hψ' : ContinuousOn ψ (sphere 0 |1|) := by simpa using hψ
  have hψi : CircleIntegrable ψ 0 1 := hψ'.circleIntegrable'
  have hψic : CircleIntegrable (fun ζ ↦ (ψ ζ : ℂ)) 0 1 :=
    (Complex.continuous_ofReal.comp_continuousOn hψ').circleIntegrable'
  let H : ℂ → ℂ := fun w ↦ circleAverage (fun ζ ↦ herglotzRieszKernel 0 w ζ • (ψ ζ : ℂ)) 0 1
  have hH_re {w : ℂ} (hw : w ∈ ball 0 1) : (H w).re = planarPoissonIntegral ψ 0 1 w := by
    rw [planarPoissonIntegral_def, poissonKernel_eq_re_herglotzRieszKernel]
    exact re_circleAverage_herglotzRieszKernel_smul hψi (by simpa using (mem_ball_zero_iff.1 hw).ne)
  have hH0 : (H 0).re = circleAverage ψ 0 1 := by
    rw [hH_re (mem_ball_self zero_lt_one), planarPoissonIntegral_def]
    exact circleAverage_congr_sphere fun ζ hζ ↦ by
      simp [poissonKernel_def, (by simpa using hζ : ‖ζ‖ = 1)]
  obtain ⟨r, hr_dist, hr_mem⟩ := ((Metric.tendstoUniformlyOn_iff.1
    (tendstoUniformlyOn_planarPoissonIntegral_smul one_ne_zero hψ') δ hδ).and
    (Ioo_mem_nhdsLT zero_lt_one)).exists
  let c : ℂ → ℂ := fun z ↦ exp (H 0 - H ((r : ℂ) * stripToUnitDisc θ z))
  have hc_ball {z : ℂ} (hz : z ∈ verticalClosedStrip 0 1) :
      (r : ℂ) * stripToUnitDisc θ z ∈ closedBall 0 r := by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_of_nonneg hr_mem.1.le]
    exact mul_le_of_le_one_right hr_mem.1.le (norm_stripToUnitDisc_le_one hθ hz)
  have hcb_sub : closedBall (0 : ℂ) r ⊆ (sphere 0 |1|)ᶜ := fun w hw ↦ by
    simpa only [mem_compl_iff, mem_sphere_zero_iff_norm, abs_one] using
      ((mem_closedBall_zero_iff.1 hw).trans_lt hr_mem.2).ne
  have hc_diff : DifferentiableOn ℂ c (verticalClosedStrip 0 1) := fun z hz ↦
    ((differentiableAt_const _).sub ((hasDerivAt_circleAverage_herglotzRieszKernel_smul hψic
      (hcb_sub (hc_ball hz))).differentiableAt.comp z
      ((differentiableAt_stripToUnitDisc hθ hz).const_mul (r : ℂ)))).cexp.differentiableWithinAt
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
    (continuous_exp.comp_continuousOn (continuousOn_const.sub
      ((differentiableOn_circleAverage_herglotzRieszKernel_smul hψic).continuousOn.mono hcb_sub)))
  exact ⟨r, c, K, hr_mem,
    ⟨hc_diff.mono (verticalStrip_subset_verticalClosedStrip 0 1),
      hc_diff.continuousOn.mono (closure_verticalStrip_subset 0 1)⟩,
    fun _ hz ↦ hK _ (hc_ball hz), by simp [c],
    fun ζ hζ ↦ by simpa [Real.dist_eq, Complex.real_smul] using hr_dist ζ hζ, fun z hz ↦ by
      rw [Complex.norm_exp, sub_re, hH0, hH_re (closedBall_subset_ball hr_mem.2 (hc_ball hz))]⟩

end TauCeti

end
