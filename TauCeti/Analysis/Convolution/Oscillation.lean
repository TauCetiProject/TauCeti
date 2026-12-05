/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.Topology.MetricSpace.LogLipschitz
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# The derivative of a convolution and the oscillation of a function

Let `ρ` be a compactly supported `C¹` kernel and `f` a locally integrable function. The integral
of the derivative of `ρ` vanishes, so a constant may be subtracted from `f` in

`D(ρ ⋆ f)(x) = ∫ Dρ(t) f(x - t) dt`.

Hence the derivative at `x` is bounded by the oscillation of `f` around `x` at the scale of the
support of `ρ` (`HasCompactSupport.norm_fderiv_convolution_left_le_of_dist_le`). This bounds the
derivative of the mollification of a function which is neither bounded nor Lipschitz, if it has a
modulus of continuity. For example, the convolution of `ρ` with a log-Lipschitz map `f` is
Lipschitz, with a constant that depends only on `ρ` and on the constant of `f`
(`TauCeti.LogLipschitzWith.lipschitzWith_convolution_left`).
-/

public section

open ContinuousLinearMap MeasureTheory
open scoped Convolution NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {ρ : E → ℝ} {f : E → F}

/-- **The derivative of a convolution is bounded by the oscillation.** Let `ρ` be a compactly
supported `C¹` kernel and `f` a locally integrable function. If `f (x - t)` is within `M` of `f x`
for every `t` in the support of `ρ`, then `‖D(ρ ⋆ f)(x)‖ ≤ M ∫ ‖Dρ‖`. -/
theorem HasCompactSupport.norm_fderiv_convolution_left_le_of_dist_le
    (hρc : HasCompactSupport ρ) (hρ : ContDiff ℝ 1 ρ) (hf : LocallyIntegrable f μ) {x : E}
    {M : ℝ} (hM : ∀ t ∈ tsupport ρ, dist (f (x - t)) (f x) ≤ M) :
    ‖fderiv ℝ (ρ ⋆[lsmul ℝ ℝ, μ] f) x‖ ≤ M * ∫ t, ‖fderiv ℝ ρ t‖ ∂μ := by
  have hDc := hρ.continuous_fderiv one_ne_zero
  have hD : Integrable (fderiv ℝ ρ) μ := hDc.integrable_of_hasCompactSupport (hρc.fderiv ℝ)
  set L := (lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).precompL E
  -- Subtract the constant `f x`, against which the derivative of `ρ` integrates to `0`.
  have hconst : ∫ t, L (fderiv ℝ ρ t) (f x) ∂μ = 0 := by
    simpa [TauCeti.integral_fderiv_eq_zero_of_hasCompactSupport hρ hρc] using
      (L.flip (f x)).integral_comp_comm hD
  have hintc : Integrable (fun t ↦ L (fderiv ℝ ρ t) (f x)) μ := (L.flip (f x)).integrable_comp hD
  have hint : Integrable (fun t ↦ L (fderiv ℝ ρ t) (f (x - t))) μ :=
    (hρc.fderiv ℝ).convolutionExists_left L hDc hf x
  rw [(hρc.hasFDerivAt_convolution_left _ hρ hf x).fderiv, convolution_def, ← sub_zero (∫ _, _ ∂μ),
    ← hconst, ← integral_sub hint hintc, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hD.norm.const_mul M) (.of_forall fun t ↦ ?_)
  rw [← map_sub, mul_comm M]
  by_cases ht : t ∈ tsupport ρ
  · refine opNorm_le_bound _ (by positivity [dist_nonneg.trans (hM t ht)]) fun v ↦ ?_
    have hMt : ‖f (x - t) - f x‖ ≤ M := by simpa [dist_eq_norm] using hM t ht
    calc ‖L (fderiv ℝ ρ t) (f (x - t) - f x) v‖ = ‖fderiv ℝ ρ t v‖ * ‖f (x - t) - f x‖ := by
          simp [L, norm_smul, -map_sub]
      _ ≤ ‖fderiv ℝ ρ t‖ * ‖v‖ * M := by
          gcongr
          exact le_opNorm _ _
      _ = ‖fderiv ℝ ρ t‖ * M * ‖v‖ := by ring
  · simp [fderiv_of_notMem_tsupport ℝ ht]

/-- **The convolution of a log-Lipschitz map with a compactly supported `C¹` kernel is
Lipschitz.** If the support of `ρ` lies in the closed ball of radius `R` around `0` and `f` is
log-Lipschitz with constant `C`, then `ρ ⋆ f` is Lipschitz with constant `C (R + 1) ∫ ‖Dρ‖`. -/
theorem TauCeti.LogLipschitzWith.lipschitzWith_convolution_left {C : ℝ≥0}
    (hf : LogLipschitzWith C f) (hρc : HasCompactSupport ρ) (hρ : ContDiff ℝ 1 ρ) {R : ℝ}
    (hR : ∀ t ∈ tsupport ρ, ‖t‖ ≤ R) :
    LipschitzWith (C * (R + 1) * ∫ t, ‖fderiv ℝ ρ t‖ ∂μ).toNNReal (ρ ⋆[lsmul ℝ ℝ, μ] f) := by
  have hloc : LocallyIntegrable f μ := hf.continuous.locallyIntegrable
  refine lipschitzWith_of_nnNorm_fderiv_le
    ((hρc.contDiff_convolution_left _ hρ hloc).differentiable one_ne_zero) fun x ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  refine (hρc.norm_fderiv_convolution_left_le_of_dist_le hρ hloc fun t ht ↦ ?_).trans
    (Real.le_coe_toNNReal _)
  refine (hf.dist_le_mul_add_one _ _).trans ?_
  gcongr
  simpa using hR t ht
