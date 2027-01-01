/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Complex.Wirtinger.Radial

/-!
# Smoothness of the logarithm of a squared norm

For a `Cⁿ` function `f` with values in an inner product space, the function `log ‖f‖²` is `Cⁿ`
wherever `f` does not vanish: `‖f‖²` is `Cⁿ` (`ContDiff.norm_sq`) and positive there, and the
logarithm is smooth away from `0` (`ContDiff.log`).

## Main results

* `ContDiffAt.log_norm_sq`: `log ‖f‖²` is `Cⁿ` at a point where `f` is `Cⁿ` and nonzero.
* `ContDiff.log_norm_sq`: `log ‖f‖²` is `Cⁿ` when `f` is `Cⁿ` and nowhere zero.
* `Complex.hasFDerivAt_ofReal_log_norm_sq`: on `ℂ`, the differential of `log |z|²` at `z ≠ 0` is
  `w ↦ w / z + conj (w / z)`.
-/

public section

variable (𝕜 : Type*) {E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {n : WithTop ℕ∞} {f : F → E}

include 𝕜

/-- Where a `Cⁿ` function `f` does not vanish, `log ‖f‖²` is `Cⁿ`. -/
theorem ContDiffAt.log_norm_sq {x : F} (hf : ContDiffAt ℝ n f x) (hx : f x ≠ 0) :
    ContDiffAt ℝ n (fun y ↦ Real.log (‖f y‖ ^ 2)) x :=
  (hf.norm_sq 𝕜).log (pow_ne_zero 2 (norm_ne_zero_iff.2 hx))

/-- For a nowhere-vanishing `Cⁿ` function `f`, the function `log ‖f‖²` is `Cⁿ`. -/
theorem ContDiff.log_norm_sq (hf : ContDiff ℝ n f) (h : ∀ x, f x ≠ 0) :
    ContDiff ℝ n fun x ↦ Real.log (‖f x‖ ^ 2) :=
  (hf.norm_sq 𝕜).log fun x ↦ pow_ne_zero 2 (norm_ne_zero_iff.2 (h x))

omit 𝕜 in
/-- The differential of `log |z|²`, as a complex-valued function on `ℂ`, at a point `z ≠ 0` is
`w ↦ z⁻¹ w + conj (z⁻¹ w)`. -/
theorem Complex.hasFDerivAt_ofReal_log_norm_sq {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt (fun w : ℂ ↦ (Real.log (‖w‖ ^ 2) : ℂ))
      (ContinuousLinearMap.mul ℝ ℂ z⁻¹ +
        (Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘L ContinuousLinearMap.mul ℝ ℂ z⁻¹) z := by
  refine (TauCeti.hasFDerivAt_ofReal_comp_norm_sq
    (Real.hasDerivAt_log (by simpa using hz))).congr_fderiv ?_
  ext w : 1
  have hre : (‖z‖ ^ 2)⁻¹ * (2 * inner ℝ z w) = 2 * (z⁻¹ * w).re := by
    simp only [Complex.inner, Complex.mul_re, Complex.inv_re, Complex.inv_im, Complex.conj_re,
      Complex.conj_im, Complex.normSq_eq_norm_sq]
    ring
  have h := (congrArg Complex.ofReal hre).trans (Complex.add_conj (z⁻¹ * w)).symm
  simpa [-Complex.inner] using h
