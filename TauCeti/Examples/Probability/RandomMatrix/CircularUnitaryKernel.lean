/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomMatrices.CircularUnitary.Kernel

/-!
# Checks for the CUE kernel

The roadmap checks for the kernel of the circular unitary ensemble, relative to Lebesgue measure
on `[0, 2π)`:

* `K(θ, θ) = n / (2π)` and `∫₀^{2π} K(θ, θ) dθ = n`; at `n = 2` these are `1 / π` and `2`;
* at `n = 2`, `∫∫ |e^{iθ₁} - e^{iθ₂}|² dθ₁ dθ₂ = 2 (2π)²` over `[0, 2π)²`, so the eigenangle
  density `((2π)² 2!)⁻¹ |e^{iθ₁} - e^{iθ₂}|²` has mass `1`.
-/

public section

open MeasureTheory Complex Finset
open scoped Nat

namespace TauCeti.Probability.CircularUnitaryKernelExamples

/-- The diagonal of the CUE kernel of size `2` is `1 / π`. -/
example (θ : ℝ) : cueKernel 2 θ θ = 1 / Real.pi := by
  rw [cueKernel_self]
  push_cast
  field_simp

/-- The diagonal of the CUE kernel of size `2` integrates to `2` over `[0, 2π)`. -/
example : ∫ θ in Set.Ico 0 (2 * Real.pi), cueKernel 2 θ θ = 2 := by
  simpa using integral_cueKernel_self 2

/-- At `n = 2`, `∫∫ |e^{iθ₁} - e^{iθ₂}|² = 2 (2π)²` over `[0, 2π)²`. -/
example : ∫ θ : Fin 2 → ℝ, ‖exp (θ 1 * I) - exp (θ 0 * I)‖ ^ 2
      ∂Measure.pi (fun _ ↦ volume.restrict (Set.Ico 0 (2 * Real.pi))) =
      2 * (2 * Real.pi) ^ 2 := by
  have h := integral_prod_norm_exp_mul_I_sub_sq 2
  have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  simp only [Fin.prod_univ_two, Fin.Ioi_zero_eq_map, h1, prod_empty, mul_one] at h
  simpa [mul_comm] using h

end TauCeti.Probability.CircularUnitaryKernelExamples
