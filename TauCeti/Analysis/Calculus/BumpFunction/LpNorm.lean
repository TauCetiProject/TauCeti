/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import TauCeti.Analysis.Calculus.BumpFunction.Normed
import TauCeti.Analysis.Convolution.Young

/-!
# The `Lᵖ` norm of a smooth bump

A smooth bump `f` centred at `c` in a finite-dimensional real normed space is continuous with
compact support and equals `1` at `c`. So it lies in every `Lᵖ` of a measure that is finite on
compact sets, and its `Lᵖ` norm is positive when the measure charges every nonempty open set and
`p ≠ 0` (`ContDiffBump.lpNorm_pos`).

Moreover, convolving with the normalized bump `φ.normed μ` (which has `L¹` norm `1`) is a
contraction on `Lᵖ` for every `1 ≤ p ≤ ∞` by Young's inequality
(`ContDiffBump.eLpNorm_normed_convolution_le`).
-/

public section

open ContinuousLinearMap MeasureTheory
open scoped Convolution

namespace ContDiffBump

section Pos

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E] {c : E}

/-- A smooth bump has positive `Lᵖ` norm, for `p ≠ 0` and a measure that is finite on compact
sets and positive on nonempty open sets. -/
theorem lpNorm_pos (f : ContDiffBump c) {p : ENNReal} (hp : p ≠ 0) (μ : Measure E)
    [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] : 0 < lpNorm f p μ := by
  refine lpNorm_nonneg.lt_of_ne fun h => ?_
  have hf : MemLp f p μ := f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport
  have h0 : (f : E → ℝ) = 0 := (Continuous.ae_eq_iff_eq μ f.continuous continuous_const).1
    ((lpNorm_eq_zero hf hp).1 h.symm)
  have hc : f c = 1 := f.one_of_mem_closedBall (Metric.mem_closedBall_self f.rIn_pos.le)
  exact one_ne_zero (hc.symm.trans (congrFun h0 c))

end Pos

section Convolution

variable {E F : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {mu : Measure E} [mu.IsAddHaarMeasure] {p : ENNReal} [Fact (1 ≤ p)]

/-- Convolution with a normalized smooth bump does not increase the `Lᵖ` seminorm,
for `1 ≤ p ≤ ∞`. -/
theorem eLpNorm_normed_convolution_le (phi : ContDiffBump (0 : E)) {f : E → F}
    (hf : AEStronglyMeasurable f mu) :
    eLpNorm (phi.normed mu ⋆[lsmul ℝ ℝ, mu] f) p mu ≤ eLpNorm f p mu := by
  have h1 : eLpNorm (phi.normed mu) 1 mu = 1 := by
    rw [eLpNorm_one_eq_lintegral_eNorm phi.continuous_normed.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm phi.integrable_normed]
    simp_rw [Real.norm_of_nonneg (phi.nonneg_normed _)]
    rw [phi.integral_normed, ENNReal.ofReal_one]
  have hyoung := eLpNorm_convolution_le (L := lsmul ℝ ℝ) (f := phi.normed mu)
    (phi.continuous_normed (μ := mu)).aestronglyMeasurable hf (Fact.out : 1 ≤ p)
  have hL : ‖(lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (opNorm_lsmul_le (𝕜 := ℝ) (E := F))
  calc eLpNorm (phi.normed mu ⋆[lsmul ℝ ℝ, mu] f) p mu
      ≤ ‖(lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)‖ₑ * eLpNorm (phi.normed mu) 1 mu *
          eLpNorm f p mu := hyoung
    _ ≤ 1 * 1 * eLpNorm f p mu := by gcongr; exact h1.le
    _ = eLpNorm f p mu := by rw [one_mul, one_mul]

end Convolution

end ContDiffBump
