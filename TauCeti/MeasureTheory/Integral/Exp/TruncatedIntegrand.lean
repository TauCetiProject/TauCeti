/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.RealParameter

/-!
# Complex exponentials of integrands with finite truncated integral

Let `f : X → ℝ` satisfy `∫ min (|f|, 1) dμ < ∞`. Since `exp (i y)` lies within `2 min (|y|, 1)`
of `1`, the function `exp (i f) - 1` is then integrable, and `∫ (exp (i g) - 1) dμ` depends
continuously on `g` under almost-everywhere convergence dominated by `|f|`. The finiteness of the
truncated integral is the integrability condition for integrals against a Poisson random measure,
and these are the estimates that take its characteristic functional from bounded integrands with
support of finite measure to general ones.

## Main results

* `TauCeti.MeasureTheory.integrable_min_abs_one`: `min (|f|, 1)` is integrable.
* `TauCeti.MeasureTheory.integrable_cexp_I_mul_sub_one`: `exp (i f) - 1` is integrable.
* `TauCeti.MeasureTheory.tendsto_integral_cexp_I_mul_sub_one`:
  `∫ (exp (i gₖ) - 1) dμ → ∫ (exp (i f) - 1) dμ` when `gₖ → f` almost everywhere with
  `|gₖ| ≤ |f|`.
-/

public section

open MeasureTheory Filter Complex
open scoped ENNReal Topology

namespace TauCeti.MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}

/-- If `∫ min (‖f‖, 1) dμ < ∞` for an almost everywhere strongly measurable real `f`, then
`min (|f|, 1)` is integrable. -/
theorem integrable_min_abs_one (hf : AEStronglyMeasurable f μ)
    (hfin : ∫⁻ x, min ‖f x‖ₑ 1 ∂μ < ∞) : Integrable (fun x ↦ min |f x| 1) μ := by
  refine ⟨(continuous_abs.min continuous_const).comp_aestronglyMeasurable hf, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  convert hfin using 3 with x
  rw [Real.eNorm_of_nonneg (le_min (abs_nonneg _) zero_le_one), ENNReal.ofReal_min,
    Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_one]

/-- If `∫ min (‖f‖, 1) dμ < ∞` for an almost everywhere strongly measurable real `f`, then
`exp (i f) - 1` is integrable. -/
theorem integrable_cexp_I_mul_sub_one (hf : AEStronglyMeasurable f μ)
    (hfin : ∫⁻ x, min ‖f x‖ₑ 1 ∂μ < ∞) : Integrable (fun x ↦ cexp (I * f x) - 1) μ :=
  ((integrable_min_abs_one hf hfin).const_mul 2).mono'
    ((by fun_prop : Continuous fun y : ℝ ↦ cexp (I * y) - 1).comp_aestronglyMeasurable hf)
    (.of_forall fun x ↦ norm_exp_I_mul_ofReal_sub_one_le_two_mul_min (f x))

/-- If real functions `g i` converge almost everywhere to `f`, with `|g i| ≤ |f|` and
`∫ min (‖f‖, 1) dμ < ∞`, then `∫ (exp (i g i) - 1) dμ` converges to `∫ (exp (i f) - 1) dμ`. -/
theorem tendsto_integral_cexp_I_mul_sub_one {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {g : ι → X → ℝ} (hg : ∀ i, AEStronglyMeasurable (g i) μ)
    (hfin : ∫⁻ x, min ‖f x‖ₑ 1 ∂μ < ∞) (hgf : ∀ i, ∀ᵐ x ∂μ, |g i x| ≤ |f x|)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ g i x) l (𝓝 (f x))) :
    Tendsto (fun i ↦ ∫ x, (cexp (I * g i x) - 1) ∂μ) l
      (𝓝 (∫ x, (cexp (I * f x) - 1) ∂μ)) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  have hf : AEStronglyMeasurable f μ := aestronglyMeasurable_of_tendsto_ae l hg hlim
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ 2 * min |f x| 1)
    (.of_forall fun i ↦
      (by fun_prop : Continuous fun y : ℝ ↦ cexp (I * y) - 1).comp_aestronglyMeasurable (hg i))
    (.of_forall fun i ↦ ?_) ((integrable_min_abs_one hf hfin).const_mul 2) ?_
  · filter_upwards [hgf i] with x hx
    refine (norm_exp_I_mul_ofReal_sub_one_le_two_mul_min _).trans ?_
    gcongr
  · filter_upwards [hlim] with x hx
    exact ((((continuous_ofReal.tendsto _).const_mul I).cexp).sub_const 1).comp hx

end TauCeti.MeasureTheory
