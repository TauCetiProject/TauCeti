/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Calculus.IteratedDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz

/-!
# Second derivatives of composed squares and reciprocals

For `q : 𝕜 → E` of class `C²` at `0`, the second derivative of `w ↦ q (w ^ 2)` at `0` is
`2 • deriv q 0` (`ContDiffAt.iteratedDeriv_two_comp_sq_zero`). This is the second-order chain rule
applied to the squaring map.

Two further second-derivative identities are recorded here: the square-root identity
`TauCeti.iteratedDeriv_two_of_sq_eq_comp_sq` recovers `s'' 0` from `s w ^ 2 = q (w ^ 2)` when
`s 0 = 1` and `s' 0 = 0`, and the reciprocal identity `TauCeti.iteratedDeriv_two_inv` computes
`(1 / s)'' x` when `s' x = 0`.
-/

public section

open Filter
open scoped Topology
open TauCeti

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
    rw [iteratedDeriv_two, hd]
    simp
  simpa only [Function.comp_def, hderiv_sq, hsecond_sq, zero_pow two_ne_zero, zero_smul,
    zero_add] using hcomp

namespace TauCeti

/-- **Second derivative of a square root of a composed square.** If `s` is `C²` at `0` with
`s 0 = 1` and `deriv s 0 = 0`, and `s w ^ 2 = q (w ^ 2)` near `0` with `q` `C²` at `0`, then
`iteratedDeriv 2 s 0 = deriv q 0`. -/
theorem iteratedDeriv_two_of_sq_eq_comp_sq {q s : 𝕜 → 𝕜} [CharZero 𝕜]
    (hq : ContDiffAt 𝕜 2 q 0) (hs : ContDiffAt 𝕜 2 s 0)
    (hs0 : s 0 = 1) (hsderiv0 : deriv s 0 = 0)
    (hsq : s ^ 2 =ᶠ[𝓝 0] fun z => q (z ^ 2)) :
    iteratedDeriv 2 s 0 = deriv q 0 := by
  have hsq_fun : (fun w : 𝕜 => s w ^ 2) =ᶠ[𝓝 (0 : 𝕜)] fun w => s w * s w :=
    Filter.Eventually.of_forall fun w => pow_two (s w)
  have h1 : iteratedDeriv 2 (fun w : 𝕜 => s w ^ 2) 0 =
      iteratedDeriv 2 (fun w : 𝕜 => s w * s w) 0 := hsq_fun.iteratedDeriv_eq 2
  have h2 : iteratedDeriv 2 (fun w : 𝕜 => s w * s w) 0 = 2 * iteratedDeriv 2 s 0 := by
    rw [iteratedDeriv_two_fun_mul hs hs, hs0, hsderiv0]
    ring
  have h3 : iteratedDeriv 2 (fun w : 𝕜 => q (w ^ 2)) 0 = 2 * deriv q 0 := by
    simpa [smul_eq_mul] using ContDiffAt.iteratedDeriv_two_comp_sq_zero hq
  have h4 : iteratedDeriv 2 (fun w : 𝕜 => s w ^ 2) 0 =
      iteratedDeriv 2 (fun w : 𝕜 => q (w ^ 2)) 0 := by
    refine Filter.EventuallyEq.iteratedDeriv_eq 2 ?_
    filter_upwards [hsq] with w hw
    simpa [Pi.pow_apply] using hw
  have h5 : 2 * iteratedDeriv 2 s 0 = 2 * deriv q 0 := by
    rw [← h2, ← h3, ← h1]
    exact h4
  exact mul_left_cancel₀ (by norm_num : (2 : 𝕜) ≠ 0) h5

/-- **Second derivative of a reciprocal with vanishing first derivative.** If `s` is `C²` at `x`,
`s x ≠ 0` and `deriv s x = 0`, then
`iteratedDeriv 2 (fun w => (s w)⁻¹) x = - iteratedDeriv 2 s x / (s x) ^ 2`. -/
theorem iteratedDeriv_two_inv {s : 𝕜 → 𝕜} {x : 𝕜} (hs : ContDiffAt 𝕜 2 s x)
    (hsx : s x ≠ 0) (hsderiv : deriv s x = 0) :
    iteratedDeriv 2 (fun w => (s w)⁻¹) x = - iteratedDeriv 2 s x / (s x) ^ 2 := by
  let h : 𝕜 → 𝕜 := fun w => (s w)⁻¹
  have hh : ContDiffAt 𝕜 2 h x := hs.inv hsx
  have hconst : (fun w => h w * s w) =ᶠ[𝓝 x] fun _ => (1 : 𝕜) := by
    filter_upwards [hs.continuousAt.eventually_ne hsx] with w hw
    exact inv_mul_cancel₀ hw
  have h1 : iteratedDeriv 2 (fun w => h w * s w) x = 0 := by
    rw [hconst.iteratedDeriv_eq 2, iteratedDeriv_const]
    simp
  have h2 : iteratedDeriv 2 (fun w => h w * s w) x =
      iteratedDeriv 2 h x * s x + 2 * (deriv h x * deriv s x) + h x * iteratedDeriv 2 s x :=
    iteratedDeriv_two_fun_mul hh hs
  rw [h2, hsderiv] at h1
  simp only [mul_zero, add_zero] at h1
  have hsum : iteratedDeriv 2 h x * s x + (s x)⁻¹ * iteratedDeriv 2 s x = 0 := by
    simpa [h] using h1
  have hsum' : iteratedDeriv 2 h x * s x = - ((s x)⁻¹ * iteratedDeriv 2 s x) := by
    rw [eq_neg_iff_add_eq_zero]
    exact hsum
  rw [eq_div_iff (pow_ne_zero 2 hsx)]
  calc
    iteratedDeriv 2 h x * s x ^ 2 = (iteratedDeriv 2 h x * s x) * s x := by ring
    _ = (-((s x)⁻¹ * iteratedDeriv 2 s x)) * s x := by rw [hsum']
    _ = - iteratedDeriv 2 s x := by field_simp [hsx]

end TauCeti

end
