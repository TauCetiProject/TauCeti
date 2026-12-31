/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Orthogonality of a function on the line and its derivative

Let `f : ℝ → F` be differentiable and square integrable, with values in a real inner product space.
If `⟪f, f'⟫` is integrable on the line, then `2 ⟪f, f'⟫` is the integrable derivative of the
integrable function `‖f‖²`, so its integral vanishes. This applies when `f'` is also square
integrable, and then the `L²` norm of `f' - a f`, for a real number `a`, is given by Pythagoras'
theorem. This is the energy of `f` for the first-order operators
with constant coefficients to which scale-invariant operators reduce in logarithmic coordinates.

## Main results

* `MeasureTheory.integral_inner_self_deriv_eq_zero`: `∫ ⟪f, f'⟫ = 0` for `f` square integrable.
* `MeasureTheory.integral_norm_deriv_sub_smul_sq`: `∫ ‖f' - a f‖² = ∫ ‖f'‖² + a² ∫ ‖f‖²` for `f`
  and `f'` square integrable.
-/

public section

open scoped RealInnerProductSpace

namespace MeasureTheory

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {f : ℝ → F}

/-- A differentiable function on the line that is square integrable is orthogonal to its derivative:
`∫ ⟪f, f'⟫ = 0`. The derivative need not be square integrable; if `⟪f, f'⟫` is not integrable, the
statement holds because its Bochner integral is zero by convention. -/
theorem integral_inner_self_deriv_eq_zero (hd : Differentiable ℝ f) (hf : MemLp f 2) :
    ∫ t, ⟪f t, deriv f t⟫ = 0 := by
  by_cases hi : Integrable fun t ↦ ⟪f t, deriv f t⟫
  swap
  · exact integral_undef hi
  have h := integral_eq_zero_of_hasDerivAt_of_integrable
    (fun t ↦ (hd t).hasDerivAt.norm_sq) (hi.const_mul 2)
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf)
  rwa [integral_const_mul, mul_eq_zero_iff_left two_ne_zero] at h

/-- For a differentiable function `f` on the line that is square integrable together with its
derivative, and a real number `a`, `∫ ‖f' - a f‖² = ∫ ‖f'‖² + a² ∫ ‖f‖²`. -/
theorem integral_norm_deriv_sub_smul_sq (hd : Differentiable ℝ f) (hf : MemLp f 2)
    (hf' : MemLp (deriv f) 2) (a : ℝ) :
    ∫ t, ‖deriv f t - a • f t‖ ^ 2 = (∫ t, ‖deriv f t‖ ^ 2) + a ^ 2 * ∫ t, ‖f t‖ ^ 2 := by
  have h1 : Integrable fun t ↦ ‖f t‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have h2 : Integrable fun t ↦ ‖deriv f t‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm hf'.aestronglyMeasurable).1 hf'
  have h3 : Integrable fun t ↦ ⟪f t, deriv f t⟫ := hf.integrable_inner hf'
  have h (t : ℝ) : ‖deriv f t - a • f t‖ ^ 2 =
      ‖deriv f t‖ ^ 2 + a ^ 2 * ‖f t‖ ^ 2 - 2 * a * ⟪f t, deriv f t⟫ := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
    ring
  simp_rw [h]
  rw [integral_sub (f := fun t ↦ ‖deriv f t‖ ^ 2 + a ^ 2 * ‖f t‖ ^ 2) (h2.add (h1.const_mul _))
    (h3.const_mul _), integral_add h2 (h1.const_mul _), integral_const_mul, integral_const_mul,
    integral_inner_self_deriv_eq_zero hd hf, mul_zero, sub_zero]

end MeasureTheory
