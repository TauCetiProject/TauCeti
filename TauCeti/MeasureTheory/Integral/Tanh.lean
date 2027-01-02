/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Integrals involving the hyperbolic tangent

Let `f` be almost everywhere measurable for a finite measure. Since `|tanh| ≤ 1`, every power of
`tanh ∘ f` is integrable, and the integral of `tanh² ∘ f` vanishes only if `f` vanishes almost
everywhere.

## Main results

* `AEMeasurable.integrable_tanh_pow`: every power of `tanh ∘ f` is integrable.
* `TauCeti.integral_tanh_sq_eq_zero_iff`: the integral of `tanh² ∘ f` vanishes exactly when `f`
  vanishes almost everywhere.
* `TauCeti.integral_tanh_sq_eq_zero_iff_eq_dirac`: a probability measure on `ℝ` for which the
  integral of `tanh²` vanishes is the point mass at `0`.
-/

public section

open MeasureTheory

namespace TauCeti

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

end TauCeti
