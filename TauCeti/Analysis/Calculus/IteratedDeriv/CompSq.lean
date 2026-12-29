/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz

/-!
# Second derivatives of composed squares

For `q : 𝕜 → E` of class `C²` at `0`, the second derivative of `w ↦ q (w ^ 2)` at `0` is
`2 • deriv q 0` (`ContDiffAt.iteratedDeriv_two_comp_sq_zero`). This is the second-order chain rule
applied to the squaring map.

The second-order consequences of an identity `s w ^ 2 = q (w ^ 2)` near `0` are recorded here.
If `s` is differentiable at `0` with `s 0 ≠ 0`, then `deriv s 0 = 0`
(`DifferentiableAt.deriv_eq_zero_of_sq_eq_comp_sq`). In general,
`deriv s 0 ^ 2 + s 0 * iteratedDeriv 2 s 0 = deriv q 0`
(`ContDiffAt.deriv_sq_add_mul_iteratedDeriv_two_of_sq_eq_comp_sq`), and specializing to `s 0 = 1`
gives `iteratedDeriv 2 s 0 = deriv q 0` (`ContDiffAt.iteratedDeriv_two_of_sq_eq_comp_sq`).
-/

public section

open Filter
open scoped Topology
open TauCeti

section SquaredMap

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- For `q : 𝕜 → E` of class `C²` at `0`, the second derivative of `w ↦ q (w ^ 2)` at `0` is
`2 • deriv q 0`. -/
theorem ContDiffAt.iteratedDeriv_two_comp_sq_zero {q : 𝕜 → E} (hq : ContDiffAt 𝕜 2 q 0) :
    iteratedDeriv 2 (fun w : 𝕜 => q (w ^ 2)) 0 = (2 : 𝕜) • deriv q 0 := by
  have hsq : ContDiffAt 𝕜 2 (fun w : 𝕜 => w ^ 2) 0 := by fun_prop
  have hq' : ContDiffAt 𝕜 2 q ((fun w : 𝕜 => w ^ 2) 0) := by simpa using hq
  have hcomp := iteratedDeriv_scomp_two (f := fun w : 𝕜 => w ^ 2) (g := q) (x := 0) hq' hsq
  have hderiv_sq : deriv (fun w : 𝕜 => w ^ 2) 0 = 0 := by simp
  have hsecond_sq : iteratedDeriv 2 (fun w : 𝕜 => w ^ 2) 0 = (2 : 𝕜) := by
    have hd : deriv (fun w : 𝕜 => w ^ 2) = fun w : 𝕜 => 2 * w := by
      funext w
      simp
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd]
    simp
  simpa only [Function.comp_def, hderiv_sq, hsecond_sq, zero_pow two_ne_zero, zero_smul,
    zero_add] using hcomp

end SquaredMap

section CharZero

variable {𝕜 𝕜' : Type*} [NontriviallyNormedField 𝕜]
  [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜 𝕜'] [CharZero 𝕜']

/-- **Derivative at `0` of a square root of a composed square.** If `s` and `q` are differentiable
at `0`, `s 0 ≠ 0`, and `s w ^ 2 = q (w ^ 2)` near `0`, then `deriv s 0 = 0`. -/
theorem DifferentiableAt.deriv_eq_zero_of_sq_eq_comp_sq {q s : 𝕜 → 𝕜'}
    (hq : DifferentiableAt 𝕜 q 0) (hs : DifferentiableAt 𝕜 s 0) (hs0 : s 0 ≠ 0)
    (hsq : s ^ 2 =ᶠ[𝓝 0] fun z => q (z ^ 2)) :
    deriv s 0 = 0 := by
  have hsq_fun : (fun z : 𝕜 => s z ^ 2) =ᶠ[𝓝 (0 : 𝕜)] fun z => q (z ^ 2) := by
    filter_upwards [hsq] with z hz
    simpa [Pi.pow_apply] using hz
  have hderiv : deriv (fun z : 𝕜 => s z ^ 2) 0 = deriv (fun z : 𝕜 => q (z ^ 2)) 0 :=
    hsq_fun.deriv_eq
  have hL : deriv (fun z : 𝕜 => s z ^ 2) 0 = 2 * s 0 * deriv s 0 := by
    have hfun : (s ^ 2 : 𝕜 → 𝕜') = fun z => s z ^ 2 := by
      funext z
      simp [Pi.pow_apply]
    have h := hs.hasDerivAt.pow 2
    rw [hfun] at h
    simpa using h.deriv
  have hR : deriv (fun z : 𝕜 => q (z ^ 2)) 0 = 0 := by
    have hq0 : DifferentiableAt 𝕜 q ((fun z : 𝕜 => z ^ 2) 0) := by
      simpa using hq
    have hsq : DifferentiableAt 𝕜 (fun z : 𝕜 => z ^ 2) 0 := by fun_prop
    have h := deriv.scomp (x := (0 : 𝕜)) (g₁ := q) (h := fun z : 𝕜 => z ^ 2) hq0 hsq
    simpa [Function.comp_def] using h
  rw [hL, hR] at hderiv
  exact (mul_eq_zero.mp hderiv).resolve_left (mul_ne_zero two_ne_zero hs0)

/-- **Second derivative of a square root of a composed square, general form.** If `s` and `q` are
`C²` at `0` and `s w ^ 2 = q (w ^ 2)` near `0`, then
`deriv s 0 ^ 2 + s 0 * iteratedDeriv 2 s 0 = deriv q 0`. -/
theorem ContDiffAt.deriv_sq_add_mul_iteratedDeriv_two_of_sq_eq_comp_sq {q s : 𝕜 → 𝕜'}
    (hq : ContDiffAt 𝕜 2 q 0) (hs : ContDiffAt 𝕜 2 s 0)
    (hsq : s ^ 2 =ᶠ[𝓝 0] fun z => q (z ^ 2)) :
    deriv s 0 ^ 2 + s 0 * iteratedDeriv 2 s 0 = deriv q 0 := by
  have hsq_fun : (fun w : 𝕜 => s w ^ 2) =ᶠ[𝓝 (0 : 𝕜)] fun w => s w * s w :=
    Filter.Eventually.of_forall fun w => pow_two (s w)
  have h1 : iteratedDeriv 2 (fun w : 𝕜 => s w ^ 2) 0 =
      iteratedDeriv 2 (fun w : 𝕜 => s w * s w) 0 := hsq_fun.iteratedDeriv_eq 2
  have h2 : iteratedDeriv 2 (fun w : 𝕜 => s w * s w) 0 =
      iteratedDeriv 2 s 0 * s 0 + 2 * (deriv s 0 * deriv s 0) + s 0 * iteratedDeriv 2 s 0 :=
    iteratedDeriv_two_fun_mul hs hs
  have h3 : iteratedDeriv 2 (fun w : 𝕜 => q (w ^ 2)) 0 = 2 * deriv q 0 := by
    simpa [Algebra.smul_def, map_ofNat] using ContDiffAt.iteratedDeriv_two_comp_sq_zero hq
  have h4 : iteratedDeriv 2 (fun w : 𝕜 => s w ^ 2) 0 =
      iteratedDeriv 2 (fun w : 𝕜 => q (w ^ 2)) 0 := by
    refine Filter.EventuallyEq.iteratedDeriv_eq 2 ?_
    filter_upwards [hsq] with w hw
    simpa [Pi.pow_apply] using hw
  have h5 : 2 * (deriv s 0 ^ 2 + s 0 * iteratedDeriv 2 s 0) = 2 * deriv q 0 := by
    have h := h2
    rw [← h1, h4, h3] at h
    rw [h]
    ring
  exact mul_left_cancel₀ two_ne_zero h5

/-- **Second derivative of a square root of a composed square.** If `s` is `C²` at `0` with
`s 0 = 1`, and `s w ^ 2 = q (w ^ 2)` near `0` with `q` `C²` at `0`, then
`iteratedDeriv 2 s 0 = deriv q 0`. -/
theorem ContDiffAt.iteratedDeriv_two_of_sq_eq_comp_sq {q s : 𝕜 → 𝕜'}
    (hq : ContDiffAt 𝕜 2 q 0) (hs : ContDiffAt 𝕜 2 s 0) (hs0 : s 0 = 1)
    (hsq : s ^ 2 =ᶠ[𝓝 0] fun z => q (z ^ 2)) :
    iteratedDeriv 2 s 0 = deriv q 0 := by
  have hderiv : deriv s 0 = 0 :=
    DifferentiableAt.deriv_eq_zero_of_sq_eq_comp_sq (hq.differentiableAt two_ne_zero)
      (hs.differentiableAt two_ne_zero) (by rw [hs0]; norm_num) hsq
  have h := ContDiffAt.deriv_sq_add_mul_iteratedDeriv_two_of_sq_eq_comp_sq hq hs hsq
  rw [hderiv, hs0] at h
  simpa using h

end CharZero

end
