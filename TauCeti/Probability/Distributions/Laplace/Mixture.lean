/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Laplace.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Moments of Laplace mixtures

For a random location in `[-1, 1]` and fixed positive scale, `lintegral_sq_comp_laplace_le`
bounds the second moment of the mixture. The theorem `comp_laplace_moments` gives square
integrability, preservation of the mean and a variance bound.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti.Probability

/-- Under a law with no mass outside `[-1, 1]`, the release through a kernel `L` that adds Laplace
noise of scale `b > 0` has second moment at most `1 + 2 b²`. -/
theorem lintegral_sq_comp_laplace_le {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : P (Icc (-1 : ℝ) 1)ᶜ = 0) {b : ℝ} (hb : 0 < b) (L : Kernel ℝ ℝ)
    (hL : ∀ x, L x = laplaceMeasure x b) :
    ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂(L ∘ₘ P) ≤ ENNReal.ofReal (1 + 2 * b ^ 2) := by
  have hae : ∀ᵐ x ∂P, x ∈ Icc (-1 : ℝ) 1 := mem_ae_iff.2 hP
  rw [Measure.lintegral_bind L.aemeasurable (by fun_prop)]
  refine (lintegral_mono_ae (g := fun _ ↦ ENNReal.ofReal (1 + 2 * b ^ 2))
    (hae.mono fun x hx ↦ ?_)).trans_eq (by simp)
  rw [hL x]
  have := isProbabilityMeasure_laplaceMeasure hb x
  have hv := variance_id_laplaceMeasure hb x
  have hid := memLp_two_of_variance_ne_zero (by fun_prop) (hv.trans_ne (by positivity))
  rw [variance_eq_sub hid] at hv
  simp only [Pi.pow_apply, id_eq, integral_id_laplaceMeasure hb] at hv
  change MemLp (fun y : ℝ ↦ y) 2 (laplaceMeasure x b) at hid
  rw [← ofReal_integral_eq_lintegral_ofReal hid.integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [hx.1, hx.2]

/-- Under a law `P` with no mass outside `[-1, 1]`, the release through a Markov kernel `L` that
adds Laplace noise of scale `b > 0` is square integrable, has the mean of `P` as its mean, and has
variance at most `1 + 2 b²`. -/
theorem comp_laplace_moments {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : P (Icc (-1 : ℝ) 1)ᶜ = 0) {b : ℝ} (hb : 0 < b) (L : Kernel ℝ ℝ) [IsMarkovKernel L]
    (hL : ∀ x, L x = laplaceMeasure x b) :
    MemLp (fun y : ℝ ↦ y) 2 (L ∘ₘ P) ∧ ∫ y, y ∂(L ∘ₘ P) = ∫ x, x ∂P ∧
      variance (fun y : ℝ ↦ y) (L ∘ₘ P) ≤ 1 + 2 * b ^ 2 := by
  have hlin := lintegral_sq_comp_laplace_le hP hb L hL
  have hid : MemLp (fun y : ℝ ↦ y) 2 (L ∘ₘ P) :=
    aemeasurable_id.memLp_two_iff_lintegral_ofReal_sq_ne_top.2
      (hlin.trans_lt ENNReal.ofReal_lt_top).ne
  have hmean : ∫ y, y ∂(L ∘ₘ P) = ∫ x, x ∂P := by
    rw [Measure.integral_bind L.aemeasurable (hid.integrable one_le_two)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [hL x, integral_id_laplaceMeasure hb x]
  refine ⟨hid, hmean, ?_⟩
  -- the variance is at most the second moment
  refine (variance_le_expectation_sq (X := fun y : ℝ ↦ y) (by fun_prop)).trans ?_
  simp only [Pi.pow_apply]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) (by fun_prop)]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlin

end TauCeti.Probability
