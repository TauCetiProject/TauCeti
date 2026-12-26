/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convolution

import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.Gradient

/-!
# The gradient of a convolution of real functions

Let `p` and `q` be real functions on a real Hilbert space `F`. If `p` is integrable and `q` is
`C¹`, bounded, with bounded gradient, then the gradient falls on `q` under the integral:
`∇(p ⋆ q)(z) = ∫ p(y) ∇q(z - y) dy`. This is the gradient form of
`MeasureTheory.hasFDerivAt_convolution_right_of_integrable_of_bounded`, read through the Riesz
isometry `InnerProductSpace.toDual`, which commutes with the integral. Neither factor needs
compact support. For a measure invariant under translations and negation, the same holds with
the roles of the factors exchanged: `∇(p ⋆ q)(z) = ∫ q(z - y) ∇p(y) dy` when `q` is integrable
and `p` is `C¹`, bounded, with bounded gradient.

## Main statements

* `MeasureTheory.Integrable.gradient_convolution_mul_eq_integral_right`: the derivative on the
  second factor.
* `MeasureTheory.Integrable.gradient_convolution_mul_eq_integral_left`: the derivative on the first
  factor.
-/

public section

open ContinuousLinearMap

open scoped Convolution Gradient

namespace MeasureTheory

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] {μ : Measure F}
  {p q : F → ℝ} {M M' : ℝ}

/-- **The gradient of a convolution, derivative on the second factor.** If `p` is integrable and
`q` is `C¹`, bounded, with bounded gradient, then `∇(p ⋆ q)(z) = ∫ p(y) ∇q(z - y) dy`. -/
theorem Integrable.gradient_convolution_mul_eq_integral_right (hp : Integrable p μ)
    (hq : ContDiff ℝ 1 q) (hqM : ∀ x, |q x| ≤ M) (hq'M : ∀ x, ‖∇ q x‖ ≤ M') (z : F) :
    ∇ (p ⋆[mul ℝ ℝ, μ] q) z = ∫ y, p y • ∇ q (z - y) ∂μ := by
  have h := hasFDerivAt_convolution_right_of_integrable_of_bounded (mul ℝ ℝ) hp hq
    (fun x ↦ (Real.norm_eq_abs _).trans_le (hqM x))
    (fun x ↦ (TauCeti.norm_gradient_eq_norm_fderiv _ x).symm.trans_le (hq'M x)) z
  refine (hasGradientAt_iff_hasFDerivAt.2 (h.congr_fderiv ?_)).gradient
  -- The Riesz isometry `toDual` commutes with the integral.
  have hcomm := (InnerProductSpace.toDual ℝ F).toContinuousLinearEquiv.integral_comp_comm
    (μ := μ) fun y ↦ p y • ∇ q (z - y)
  simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv] at hcomm
  rw [← hcomm, convolution_def]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  ext v
  simp [gradient]

/-- **The gradient of a convolution, derivative on the first factor.** For a measure invariant
under translations and negation, if `q` is integrable and `p` is `C¹`, bounded, with bounded
gradient, then `∇(p ⋆ q)(z) = ∫ q(z - y) ∇p(y) dy`. -/
theorem Integrable.gradient_convolution_mul_eq_integral_left [μ.IsAddLeftInvariant]
    [μ.IsNegInvariant] (hq : Integrable q μ) (hp : ContDiff ℝ 1 p) (hpM : ∀ x, |p x| ≤ M)
    (hp'M : ∀ x, ‖∇ p x‖ ≤ M') (z : F) :
    ∇ (p ⋆[mul ℝ ℝ, μ] q) z = ∫ y, q (z - y) • ∇ p y ∂μ := by
  have hpq : p ⋆[mul ℝ ℝ, μ] q = q ⋆[mul ℝ ℝ, μ] p := by
    ext x
    rw [convolution_mul_swap, convolution_def]
    simp only [mul_apply', mul_comm]
  rw [hpq, hq.gradient_convolution_mul_eq_integral_right hp hpM hp'M,
    ← integral_sub_left_eq_self _ μ z]
  simp only [sub_sub_cancel]

end MeasureTheory
