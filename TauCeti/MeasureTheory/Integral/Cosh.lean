/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Integrals involving the hyperbolic cosine

An integrand dominated by `C * cosh (k * t)` has a primitive bounded by
`C * cosh (k * t) / |k|` for `k ≠ 0`, in either time direction. This estimate controls
Picard iteration in a weighted space of bounded continuous functions on the whole real line.

In the other direction, `1 / cosh x ^ 2`, the derivative of `Real.tanh`, is integrable on the line
with integral `2`: `TauCeti.integrable_one_div_cosh_sq` and `TauCeti.integral_one_div_cosh_sq`.
So `(cosh x)⁻¹` is square integrable (`TauCeti.memLp_inv_cosh`), which makes it the decaying
solution of `v' = -tanh(s) v`. This scalar equation describes both the kernel of `d/ds + tanh` and
the cokernel (the kernel of the formal adjoint) of `d/ds - tanh`.

Since `|tanh| ≤ 1`, every power of `tanh ∘ f` is integrable for a finite measure
(`AEMeasurable.integrable_tanh_pow`). The integral of `tanh² ∘ f` vanishes only if `f` vanishes
almost everywhere (`TauCeti.integral_tanh_sq_eq_zero_iff`).
-/

public section

open MeasureTheory Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A hyperbolic-cosine bound on an integrand gives a hyperbolic-cosine bound on its interval
integral from zero, for either sign of the endpoint and of the rate `k ≠ 0`. Only an
almost-everywhere bound on the interval of integration is required. -/
theorem norm_intervalIntegral_le_cosh {k C : ℝ} (hk : k ≠ 0) (hC : 0 ≤ C)
    {F : ℝ → E} (t : ℝ)
    (hF : ∀ᵐ s ∂volume.restrict (uIoc 0 t), ‖F s‖ ≤ C * Real.cosh (k * s)) :
    ‖∫ s in (0 : ℝ)..t, F s‖ ≤ C * Real.cosh (k * t) / |k| := by
  have hg : Continuous fun s : ℝ ↦ C * Real.cosh (k * s) := by fun_prop
  have hderiv (s : ℝ) : HasDerivAt (fun s : ℝ ↦ C * Real.sinh (k * s) / k)
      (C * Real.cosh (k * s)) s := by
    simpa [← mul_assoc, hk] using
      (((hasDerivAt_id s).const_mul k).sinh.const_mul C).div_const k
  calc ‖∫ s in (0 : ℝ)..t, F s‖
      ≤ |∫ s in (0 : ℝ)..t, C * Real.cosh (k * s)| :=
        intervalIntegral.norm_integral_le_abs_of_norm_le hF (hg.intervalIntegrable _ _)
    _ = C * |Real.sinh (k * t)| / |k| := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
          (hg.intervalIntegrable _ _)]
        simp [abs_div, abs_mul, abs_of_nonneg hC]
    _ ≤ C * Real.cosh (k * t) / |k| := by
        gcongr
        rw [Real.abs_sinh, ← Real.cosh_abs (k * t)]
        exact (Real.sinh_lt_cosh _).le

/-- `1 / cosh x ^ 2` is integrable on the line: it is bounded by `4 * exp (-(2 * |x|))`. -/
theorem integrable_one_div_cosh_sq : Integrable fun x : ℝ ↦ 1 / Real.cosh x ^ 2 := by
  refine ((integrable_exp_neg_mul_abs two_pos).const_mul 4).mono'
    (continuous_const.div (by fun_prop) fun x ↦
      (pow_pos (Real.cosh_pos x) 2).ne').aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), ← Real.one_sub_tanh_sq]
  exact Real.one_sub_tanh_sq_le x

/-- `∫ x, 1 / cosh x ^ 2 = 2`: the integrand is the derivative of `Real.tanh`, which increases
from `-1` to `1`. -/
theorem integral_one_div_cosh_sq : ∫ x : ℝ, 1 / Real.cosh x ^ 2 = 2 := by
  rw [integral_of_hasDerivAt_of_tendsto Real.hasDerivAt_tanh integrable_one_div_cosh_sq
    Real.tendsto_tanh_atBot Real.tendsto_tanh_atTop]
  norm_num

/-- `(cosh x)⁻¹` is square integrable on the line: its square `1 / cosh x ^ 2` is integrable. -/
theorem memLp_inv_cosh : MemLp (fun x : ℝ ↦ (Real.cosh x)⁻¹) 2 :=
  (memLp_two_iff_integrable_sq (by fun_prop)).2 <| by
    simpa [inv_pow, one_div] using integrable_one_div_cosh_sq

section Tanh

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ}

/-- Every power of the hyperbolic tangent of an almost everywhere measurable function is integrable
for a finite measure. -/
theorem _root_.AEMeasurable.integrable_tanh_pow (hf : AEMeasurable f μ) (n : ℕ) :
    Integrable (fun x ↦ Real.tanh (f x) ^ n) μ :=
  .of_bound
    ((Real.continuous_tanh.measurable.comp_aemeasurable hf).pow_const n).aestronglyMeasurable 1
    (.of_forall fun x ↦ by
      rw [norm_pow, Real.norm_eq_abs]
      exact pow_le_one₀ (abs_nonneg _) (Real.abs_tanh_lt_one _).le)

/-- For a finite measure and an almost everywhere measurable function `f`, the integral of
`tanh² ∘ f` vanishes exactly when `f` vanishes almost everywhere. -/
theorem integral_tanh_sq_eq_zero_iff (hf : AEMeasurable f μ) :
    ∫ x, Real.tanh (f x) ^ 2 ∂μ = 0 ↔ f =ᵐ[μ] 0 := by
  rw [integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) (hf.integrable_tanh_pow 2)]
  exact Filter.eventually_congr (.of_forall fun x ↦ by
    simpa using Real.tanh_strictMono.injective.eq_iff (a := f x) (b := 0))

/-- A probability measure on `ℝ` for which `tanh²` has integral `0` is the point mass at `0`. -/
theorem integral_tanh_sq_eq_zero_iff_eq_dirac {κ : Measure ℝ} [IsProbabilityMeasure κ] :
    ∫ x, Real.tanh x ^ 2 ∂κ = 0 ↔ κ = .dirac 0 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; simp⟩
  have h₀ : (fun x : ℝ ↦ x) =ᵐ[κ] fun _ ↦ 0 := (integral_tanh_sq_eq_zero_iff aemeasurable_id').1 h
  simpa using Measure.map_congr h₀

end Tanh

end TauCeti
