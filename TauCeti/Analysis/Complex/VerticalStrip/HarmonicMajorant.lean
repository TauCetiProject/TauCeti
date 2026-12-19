/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.CircleAverage
public import TauCeti.Analysis.Complex.VerticalStrip.Disk
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.Analysis.Complex.VerticalStrip.Basic

/-!
# Holomorphic multipliers on the strip with prescribed boundary modulus

Let `0 < θ < 1` and let `φ` be continuous on the unit circle. Transport `φ` to the two boundary
lines of the strip `0 ≤ re z ≤ 1` by the map
`TauCeti.Complex.HadamardThreeLines.stripToDisk θ`, which sends `θ` to the centre of the disc.
For every `η > 0` this file constructs a bounded function `m`, holomorphic on the open strip and
continuous on its closure, with

`‖m z‖ ≤ exp (η - φ (stripToDisk θ z))` on both boundary lines and `‖m θ‖ = exp (-⨍ φ)`,

where `⨍ φ` is the average of `φ` over the unit circle. Multiplying a holomorphic function on the
strip by `m` turns pointwise bounds `exp ∘ φ ∘ stripToDisk θ` on its boundary values into the
uniform bound `exp η`, at the price of the factor `exp (⨍ φ)` at `θ`.

The multiplier is `exp (-H (r • stripToDisk θ z))`, where `H` is the Herglotz–Riesz integral of
`φ` over the unit circle, holomorphic off the circle (Mathlib's
`differentiableOn_circleAverage_herglotzRieszKernel_smul`), whose real part is the Poisson
integral of `φ` (`TauCeti.planarPoissonIntegral_eq_re_circleAverage_herglotzRieszKernel_smul`).
The dilation `r < 1` keeps `H` away from the circle, where the harmonic conjugate of continuous
data need not extend continuously; uniform boundary recovery of the Poisson integral
(`TauCeti.exists_dist_planarPoissonIntegral_lt`) lets `r → 1` cost at most `η` on the boundary.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Grundlehren 223,
  Springer, 1976, Lemma 4.3.2.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, Springer,
  2016, Lemma C.2.10.
-/

public section

open Complex Complex.HadamardThreeLines Metric Set
open scoped Real

namespace TauCeti.Complex.HadamardThreeLines

variable {θ : ℝ}

/-- For continuous data `φ` on the unit circle, some radius `r < 1` makes the Poisson integral of
`φ` at `r • ζ` uniformly `η`-close to `φ ζ` for `ζ` on the unit circle. -/
private theorem exists_dist_planarPoissonIntegral_smul_lt {φ : ℂ → ℝ}
    (hφ : ContinuousOn φ (sphere 0 |1|)) {η : ℝ} (hη : 0 < η) :
    ∃ r ∈ Ioo (0 : ℝ) 1, ∀ ζ ∈ sphere (0 : ℂ) 1,
      dist (TauCeti.planarPoissonIntegral φ 0 1 (r • ζ)) (φ ζ) < η := by
  obtain ⟨δ, hδ, hδη⟩ := TauCeti.exists_dist_planarPoissonIntegral_lt hφ hη
  set r := max (1 / 2) (1 - δ / 2)
  have hr0 : 0 < r := lt_max_of_lt_left one_half_pos
  have hr1 : r < 1 := max_lt (by norm_num) (by linarith)
  refine ⟨r, ⟨hr0, hr1⟩, fun ζ hζ ↦ ?_⟩
  have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.1 hζ
  refine hδη _ ?_ ζ (by simpa using hζ) ?_
  · rw [abs_one, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr0.le, hζ1, mul_one]
    exact hr1
  · have hsub : r • ζ - ζ = -((1 - r) • ζ) := by
      rw [sub_smul, one_smul]
      abel
    rw [dist_eq_norm, hsub, norm_neg, norm_smul, Real.norm_of_nonneg (by linarith), hζ1, mul_one]
    have : 1 - δ / 2 ≤ r := le_max_right _ _
    linarith

/-- **Multipliers with prescribed boundary modulus.** Let `0 < θ < 1`, let `φ` be continuous on the
unit circle and `η > 0`. There is a function `m`, holomorphic on the open strip `0 < re z < 1`,
continuous and bounded on its closure, with `‖m z‖ ≤ exp (η - φ (stripToDisk θ z))` on the two
boundary lines and `‖m θ‖ = exp (-⨍ φ)`, where `⨍ φ` is the average of `φ` over the unit circle. -/
theorem exists_diffContOnCl_norm_le_exp_sub_stripToDisk (hθ : θ ∈ Ioo 0 1) {φ : ℂ → ℝ}
    (hφ : ContinuousOn φ (sphere 0 1)) {η : ℝ} (hη : 0 < η) :
    ∃ m : ℂ → ℂ, DiffContOnCl ℂ m (verticalStrip 0 1) ∧
      (∃ K, ∀ z ∈ verticalClosedStrip 0 1, ‖m z‖ ≤ K) ∧
      (∀ t : ℝ, ‖m (t * I)‖ ≤ Real.exp (η - φ (stripToDisk θ (t * I)))) ∧
      (∀ t : ℝ, ‖m (1 + t * I)‖ ≤ Real.exp (η - φ (stripToDisk θ (1 + t * I)))) ∧
      ‖m θ‖ = Real.exp (-Real.circleAverage φ 0 1) := by
  -- `H` is the Herglotz–Riesz integral of `φ`; its real part is the Poisson integral `P` of `φ`.
  have hφ' : ContinuousOn φ (sphere 0 |1|) := by rwa [abs_one]
  have hφc : CircleIntegrable (fun ζ ↦ (φ ζ : ℂ)) 0 1 :=
    (continuous_ofReal.comp_continuousOn hφ').circleIntegrable'
  set H : ℂ → ℂ := fun w ↦ Real.circleAverage (fun ζ ↦ herglotzRieszKernel 0 w ζ • (φ ζ : ℂ)) 0 1
  obtain ⟨r, ⟨hr0, hr1⟩, hr⟩ := exists_dist_planarPoissonIntegral_smul_lt hφ' hη
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn hφ
  -- The dilated point `r • stripToDisk θ z` stays in the open disc.
  have hball (z : ℂ) (hz : z ∈ verticalClosedStrip 0 1) :
      r • stripToDisk θ z ∈ ball (0 : ℂ) |1| := by
    rw [abs_one, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr0.le]
    exact (mul_le_of_le_one_right hr0.le
      (norm_stripToDisk_le_one (Ioo_subset_Icc_self hθ) hz)).trans_lt hr1
  have hnot (z : ℂ) (hz : z ∈ verticalClosedStrip 0 1) :
      r • stripToDisk θ z ∉ sphere (0 : ℂ) |1| :=
    Set.disjoint_right.mp sphere_disjoint_ball (hball z hz)
  have hnorm (z : ℂ) (hz : z ∈ verticalClosedStrip 0 1) :
      ‖exp (-H (r • stripToDisk θ z))‖ =
        Real.exp (-TauCeti.planarPoissonIntegral φ 0 1 (r • stripToDisk θ z)) := by
    rw [norm_exp, neg_re]
    exact congrArg (fun x ↦ Real.exp (-x))
      (TauCeti.planarPoissonIntegral_eq_re_circleAverage_herglotzRieszKernel_smul
        hφ'.circleIntegrable' (hnot z hz)).symm
  -- On the boundary lines, `P (r • ·)` is `η`-close to `φ`.
  have hline (z : ℂ) (hz : z ∈ verticalClosedStrip 0 1) (hz1 : ‖stripToDisk θ z‖ = 1) :
      ‖exp (-H (r • stripToDisk θ z))‖ ≤ Real.exp (η - φ (stripToDisk θ z)) := by
    rw [hnorm z hz, Real.exp_le_exp]
    have := hr _ (mem_sphere_zero_iff_norm.2 hz1)
    rw [Real.dist_eq, abs_lt] at this
    linarith
  refine ⟨fun z ↦ exp (-H (r • stripToDisk θ z)), ?_, ⟨Real.exp C, fun z hz ↦ ?_⟩,
    fun t ↦ hline _ (by simp) (norm_stripToDisk_mul_I hθ t),
    fun t ↦ hline _ (by simp) (norm_stripToDisk_one_add_mul_I hθ t), ?_⟩
  · refine DifferentiableOn.diffContOnCl fun z hz ↦ ?_
    rw [closure_verticalStrip zero_lt_one] at hz
    have hH := (hφc.hasDerivAt_circleAverage_herglotzRieszKernel_smul (hnot z hz)).differentiableAt
    exact (hH.comp z ((differentiableAt_stripToDisk hθ hz).const_smul r)).neg.cexp
      |>.differentiableWithinAt
  · -- The Poisson integral of `φ` is at least the lower bound `-C` of `φ`.
    rw [hnorm z hz, Real.exp_le_exp, neg_le,
      ← TauCeti.planarPoissonIntegral_const (hball z hz) (-C)]
    refine TauCeti.planarPoissonIntegral_mono continuousOn_const.circleIntegrable'
      hφ'.circleIntegrable' (hball z hz) fun ζ hζ ↦ ?_
    exact (abs_le.1 (Real.norm_eq_abs _ ▸ hC ζ (by simpa using hζ))).1
  · beta_reduce
    rw [stripToDisk_self, smul_zero, norm_exp, neg_re,
      ← TauCeti.planarPoissonIntegral_self φ 0 one_ne_zero]
    exact congrArg (fun x ↦ Real.exp (-x))
      (TauCeti.planarPoissonIntegral_eq_re_circleAverage_herglotzRieszKernel_smul
        hφ'.circleIntegrable' (by simp)).symm

end TauCeti.Complex.HadamardThreeLines
