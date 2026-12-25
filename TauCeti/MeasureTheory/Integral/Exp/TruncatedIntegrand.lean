/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.RealParameter

/-!
# Complex exponentials of integrands with finite truncated integral

Let `f : X → ℝ` satisfy `∫ min (|f|, 1) dμ < ∞`. Since `exp (i y)` lies within `2 min (|y|, 1)`
of `1`, the function `exp (i f) - 1` is then integrable, and `∫ (exp (i g) - 1) dμ` depends
continuously on `g` under almost-everywhere convergence dominated by `|f|`. For any normed `f`,
the condition makes `min (‖f‖, 1)` integrable, so a strongly measurable `f` vanishes outside a set
of σ-finite measure and has simple approximants of finite-measure support. The finiteness of the
truncated integral is the integrability condition for integrals against a Poisson random measure,
and these are the estimates that take its characteristic functional from bounded integrands with
support of finite measure to general ones.

## Main results

* `TauCeti.MeasureTheory.integrable_min_norm_one`: `min (‖f‖, 1)` is integrable.
* `TauCeti.MeasureTheory.finStronglyMeasurable_of_lintegral_min_enorm_one_lt_top`: a strongly
  measurable such `f` is finitely strongly measurable, so it has simple approximants of
  finite-measure support dominated by `‖f‖`.
* `TauCeti.MeasureTheory.integrable_cexp_I_mul_sub_one`: `exp (i f) - 1` is integrable.
* `TauCeti.MeasureTheory.tendsto_integral_cexp_I_mul_sub_one`:
  `∫ (exp (i gₖ) - 1) dμ → ∫ (exp (i f) - 1) dμ` when `gₖ → f` almost everywhere with
  `|gₖ| ≤ |f|`.
-/

public section

open MeasureTheory Filter Complex
open scoped ENNReal Topology

namespace TauCeti.MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- If `∫ min (‖f‖, 1) dμ < ∞` for an almost everywhere strongly measurable `f`, then
`min (‖f‖, 1)` is integrable. -/
theorem integrable_min_norm_one {E : Type*} [SeminormedAddGroup E] {f : X → E}
    (hf : AEStronglyMeasurable f μ) (hfin : ∫⁻ x, min ‖f x‖ₑ 1 ∂μ < ∞) :
    Integrable (fun x ↦ min ‖f x‖ 1) μ := by
  refine ⟨(continuous_norm.min continuous_const).comp_aestronglyMeasurable hf, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  convert hfin using 3 with x
  rw [Real.eNorm_of_nonneg (le_min (norm_nonneg _) zero_le_one), ENNReal.ofReal_min,
    ofReal_norm, ENNReal.ofReal_one]

/-- A strongly measurable `f` with `∫ min (‖f‖, 1) dμ < ∞` is finitely strongly measurable: it
vanishes outside a set on which `μ` is σ-finite, namely where the integrable function
`min (‖f‖, 1)` is nonzero. -/
theorem finStronglyMeasurable_of_lintegral_min_enorm_one_lt_top {E : Type*} [NormedAddCommGroup E]
    {f : X → E} (hf : StronglyMeasurable f) (hfin : ∫⁻ x, min ‖f x‖ₑ 1 ∂μ < ∞) :
    FinStronglyMeasurable f μ := by
  have hu := memLp_one_iff_integrable.mpr (integrable_min_norm_one hf.aestronglyMeasurable hfin)
  obtain ⟨t, ht, hzero, hσ⟩ := (hu.finStronglyMeasurable_of_stronglyMeasurable
    ((continuous_norm.min continuous_const).comp_stronglyMeasurable hf)
    ENNReal.one_ne_top).exists_set_sigmaFinite
  refine hf.finStronglyMeasurable_of_set_sigmaFinite ht (fun x hx ↦ ?_) hσ
  have h0 : min ‖f x‖ 1 = 0 := hzero x hx
  rcases min_choice ‖f x‖ 1 with h | h <;> rw [h] at h0
  · exact norm_eq_zero.mp h0
  · exact absurd h0 one_ne_zero

variable {f : X → ℝ}

/-- If `∫ min (‖f‖, 1) dμ < ∞` for an almost everywhere strongly measurable real `f`, then
`exp (i f) - 1` is integrable. -/
theorem integrable_cexp_I_mul_sub_one (hf : AEStronglyMeasurable f μ)
    (hfin : ∫⁻ x, min ‖f x‖ₑ 1 ∂μ < ∞) : Integrable (fun x ↦ cexp (I * f x) - 1) μ :=
  ((integrable_min_norm_one hf hfin).const_mul 2).mono'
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
    (.of_forall fun i ↦ ?_) ((integrable_min_norm_one hf hfin).const_mul 2) ?_
  · filter_upwards [hgf i] with x hx
    refine (norm_exp_I_mul_ofReal_sub_one_le_two_mul_min _).trans ?_
    gcongr
  · filter_upwards [hlim] with x hx
    exact ((((continuous_ofReal.tendsto _).const_mul I).cexp).sub_const 1).comp hx

end TauCeti.MeasureTheory
