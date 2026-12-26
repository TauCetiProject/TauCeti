/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Functions
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Wronskian

/-!
# Recurrences of the parabolic cylinder functions

Weber's functions `U(a, z)` and `V(a, z)` satisfy recurrences that shift the parameter `a` by
`±1` (DLMF §12.8(i)). They come from the ladder operators of Weber's equation
`w′′ = (z²/4 + a) w` (DLMF 12.2.2): if `f` solves it with parameter `a`, then
`f′ + (z/2) f` solves it with parameter `a + 1` and `f′ − (z/2) f` with parameter `a − 1`. The
image of `U(a, ·)` or `V(a, ·)` is identified with a multiple of the shifted function by
uniqueness for given value and derivative at `0`, through the initial values DLMF 12.2.6–12.2.9
and the recurrence `(Γ s)⁻¹ = s (Γ(s + 1))⁻¹` of the reciprocal Gamma function. The
identities hold for all complex `a` and `z`.

## Main results

* `TauCeti.weber_ode_deriv_add_mul`: the ladder operators `f ↦ f′ ± (z/2) f` of Weber's
  equation, and `TauCeti.deriv_add_mul_eq_of_weber_ode`: the image of a solution equals a
  multiple of a solution with the shifted parameter once they agree to first order at `0`;
* `TauCeti.parabolicCylinderU_recurrence`, `TauCeti.deriv_parabolicCylinderU`,
  `TauCeti.deriv_parabolicCylinderU_eq_mul_sub`, `TauCeti.two_mul_deriv_parabolicCylinderU`:
  the recurrences DLMF 12.8.1–12.8.4 of `U`, and `TauCeti.parabolicCylinderU_eq_add_two`:
  12.8.1 solved for the function of lowest parameter;
* `TauCeti.parabolicCylinderV_recurrence`, `TauCeti.deriv_parabolicCylinderV_eq_mul_add`,
  `TauCeti.deriv_parabolicCylinderV`, `TauCeti.two_mul_deriv_parabolicCylinderV`: the
  recurrences DLMF 12.8.5–12.8.8 of `V`;
* `TauCeti.parabolicCylinderD_recurrence`, `TauCeti.deriv_parabolicCylinderD`: the recurrences
  in Whittaker's notation `D_ν(z) = U(−ν − ½, z)`.

## References

* NIST Digital Library of Mathematical Functions, §12.8(i), <https://dlmf.nist.gov/12.8.i>.
* W. Magnus, F. Oberhettinger and R. P. Soni, *Formulas and Theorems for the Special Functions
  of Mathematical Physics*, 3rd ed., Springer, 1966, §8.1.3, p. 327.
* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, §16.61, p. 350 (Whittaker's notation).

The proofs are adapted from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>),
files `DLMF/ParabolicCylinder/Basic/WeberEquation.lean` (`parabolicCylinderU_recurrence_sub`,
`parabolicCylinderU_recurrence_add`, `parabolicCylinderU_three_term`,
`parabolicCylinderU_deriv_recurrence`) and `DLMF/ParabolicCylinder/WronskiansAndConnections.lean`
(`parabolicCylinderV_recurrence_add`, `parabolicCylinderV_recurrence_sub`,
`parabolicCylinderV_three_term`, `parabolicCylinderV_deriv_recurrence`), where solutions carry an
explicit derivative function; here the shared ladder step is factored out.
-/

public section

open Complex
open scoped Real

namespace TauCeti

variable {a : ℂ} {f : ℂ → ℂ}

/-! ### Ladder operators of Weber's equation -/

/-- If `f′` is differentiable at `z` and Weber's equation `f′′(z) = (z²/4 + a) f(z)`
(DLMF 12.2.2) holds at `z`, then `f′` has derivative `(z²/4 + a) f(z)` at `z`. -/
theorem hasDerivAt_deriv_of_weber_ode {z : ℂ} (hf' : DifferentiableAt ℂ (deriv f) z)
    (hode : deriv^[2] f z = (z ^ 2 / 4 + a) * f z) :
    HasDerivAt (deriv f) ((z ^ 2 / 4 + a) * f z) z := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at hode
  exact hode ▸ hf'.hasDerivAt

/-- The derivative of the image `f′(w) + σ (w/2) f(w)` of a solution `f` of Weber's equation
(DLMF 12.2.2) under a ladder operator: if `f` and `f′` are differentiable at `z` and the
equation holds at `z`, it is `(z²/4 + a + σ/2) f(z) + σ (z/2) f′(z)`. -/
theorem hasDerivAt_deriv_add_mul_of_weber_ode {z : ℂ} (hf : DifferentiableAt ℂ f z)
    (hf' : DifferentiableAt ℂ (deriv f) z) (hode : deriv^[2] f z = (z ^ 2 / 4 + a) * f z)
    (σ : ℂ) :
    HasDerivAt (fun w => deriv f w + σ * (w / 2) * f w)
      ((z ^ 2 / 4 + a + σ / 2) * f z + σ * (z / 2) * deriv f z) z := by
  refine ((hasDerivAt_deriv_of_weber_ode hf' hode).add
    ((((hasDerivAt_id' z).div_const 2).const_mul σ).mul hf.hasDerivAt)).congr_deriv ?_
  ring

/-- **Ladder operators** of Weber's equation (DLMF 12.2.2): if `f` is an entire solution with
parameter `a` and `σ = ±1`, then `f′(z) + σ (z/2) f(z)` solves it with parameter `a + σ`. -/
theorem weber_ode_deriv_add_mul {σ : ℂ} (hσ : σ ^ 2 = 1) (hf : Differentiable ℂ f)
    (hode : ∀ z, deriv^[2] f z = (z ^ 2 / 4 + a) * f z) (z : ℂ) :
    deriv^[2] (fun w => deriv f w + σ * (w / 2) * f w) z =
      (z ^ 2 / 4 + (a + σ)) * (deriv f z + σ * (z / 2) * f z) := by
  have hG : deriv (fun w => deriv f w + σ * (w / 2) * f w) =
      fun w => (w ^ 2 / 4 + a + σ / 2) * f w + σ * (w / 2) * deriv f w :=
    funext fun w => (hasDerivAt_deriv_add_mul_of_weber_ode (hf w) (hf.deriv w) (hode w) σ).deriv
  have h : HasDerivAt (fun w => (w ^ 2 / 4 + a + σ / 2) * f w + σ * (w / 2) * deriv f w)
      (z / 2 * f z + (z ^ 2 / 4 + a + σ / 2) * deriv f z +
        (σ / 2 * deriv f z + σ * (z / 2) * ((z ^ 2 / 4 + a) * f z))) z := by
    refine ((((((hasDerivAt_pow 2 z).div_const 4).add_const a).add_const (σ / 2)).mul
      (hf z).hasDerivAt).add ((((hasDerivAt_id' z).div_const 2).const_mul σ).mul
      (hasDerivAt_deriv_of_weber_ode (hf.deriv z) (hode z)))).congr_deriv ?_
    push_cast
    ring
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [hG, h.deriv]
  linear_combination (-(z / 2) * f z) * hσ

/-- **Ladder identities** for Weber's equation (DLMF 12.2.2): let `f` be an entire solution with
parameter `a`, let `σ = ±1`, and let `g` be an entire solution with parameter `a + σ`. If
`f′(0) = c g(0)` and `(a + σ/2) f(0) = c g′(0)`, then `f′(z) + σ (z/2) f(z) = c g(z)` for all
`z`. -/
theorem deriv_add_mul_eq_of_weber_ode {σ : ℂ} (hσ : σ ^ 2 = 1) (hf : Differentiable ℂ f)
    (hode : ∀ z, deriv^[2] f z = (z ^ 2 / 4 + a) * f z) {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hgode : ∀ z, deriv^[2] g z = (z ^ 2 / 4 + (a + σ)) * g z) {c : ℂ}
    (h₀ : deriv f 0 = c * g 0) (h₁ : (a + σ / 2) * f 0 = c * deriv g 0) (z : ℂ) :
    deriv f z + σ * (z / 2) * f z = c * g z := by
  have hL : Differentiable ℂ fun w => deriv f w + σ * (w / 2) * f w := by
    have := hf.deriv
    fun_prop
  refine congrFun (eq_of_weber_ode (w := 0) hL (hg.const_mul c)
    (weber_ode_deriv_add_mul hσ hf hode) (weber_ode_const_mul hgode c) ?_ ?_) z
  · simpa using h₀
  · rw [(hasDerivAt_deriv_add_mul_of_weber_ode (hf 0) (hf.deriv 0) (hode 0) σ).deriv,
      deriv_const_mul_field']
    simpa using h₁

/-! ### Recurrences of `U` -/

/-- **DLMF 12.8.2**: `U′(a, z) = −(z/2) U(a, z) − (a + ½) U(a + 1, z)`, for all complex `a`
and `z`. -/
theorem deriv_parabolicCylinderU (a z : ℂ) :
    deriv (parabolicCylinderU a) z =
      -(z / 2) * parabolicCylinderU a z - (a + 1 / 2) * parabolicCylinderU (a + 1) z := by
  have h := deriv_add_mul_eq_of_weber_ode (one_pow 2) (differentiable_parabolicCylinderU a)
    (deriv_deriv_parabolicCylinderU a) (differentiable_parabolicCylinderU (a + 1))
    (deriv_deriv_parabolicCylinderU (a + 1)) (c := -(a + 1 / 2)) ?_ ?_ z
  · linear_combination h
  · have hΓ := one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (1 / 4 + a / 2)
    rw [deriv_parabolicCylinderU_zero_right, parabolicCylinderU_zero_right,
      show (a + 1) / 2 + 1 / 4 = a / 2 - 1 / 4 + 1 by ring,
      show 3 / 4 + (a + 1) / 2 = 1 / 4 + a / 2 + 1 by ring, cpow_add _ _ two_ne_zero, cpow_one]
    linear_combination (-Real.sqrt π * ((2 : ℂ) ^ (a / 2 - 1 / 4))⁻¹ : ℂ) * hΓ
  · rw [deriv_parabolicCylinderU_zero_right, parabolicCylinderU_zero_right,
      show (a + 1) / 2 - 1 / 4 = a / 2 + 1 / 4 by ring,
      show 1 / 4 + (a + 1) / 2 = 3 / 4 + a / 2 by ring]
    ring

/-- **DLMF 12.8.3**: `U′(a, z) = (z/2) U(a, z) − U(a − 1, z)`, for all complex `a` and `z`. -/
theorem deriv_parabolicCylinderU_eq_mul_sub (a z : ℂ) :
    deriv (parabolicCylinderU a) z =
      z / 2 * parabolicCylinderU a z - parabolicCylinderU (a - 1) z := by
  have h := deriv_add_mul_eq_of_weber_ode neg_one_sq (differentiable_parabolicCylinderU a)
    (deriv_deriv_parabolicCylinderU a) (differentiable_parabolicCylinderU (a - 1))
    (fun z => by rw [← sub_eq_add_neg]; exact deriv_deriv_parabolicCylinderU (a - 1) z)
    (c := -1) ?_ ?_ z
  · linear_combination h
  · rw [deriv_parabolicCylinderU_zero_right, parabolicCylinderU_zero_right,
      show (a - 1) / 2 + 1 / 4 = a / 2 - 1 / 4 by ring,
      show 3 / 4 + (a - 1) / 2 = 1 / 4 + a / 2 by ring]
    ring
  · have hΓ := one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (a / 2 - 1 / 4)
    rw [deriv_parabolicCylinderU_zero_right, parabolicCylinderU_zero_right,
      show (a - 1) / 2 - 1 / 4 = a / 2 + 1 / 4 - 1 by ring,
      show 1 / 4 + (a - 1) / 2 = a / 2 - 1 / 4 by ring, cpow_sub _ _ two_ne_zero, cpow_one,
      show 3 / 4 + a / 2 = a / 2 - 1 / 4 + 1 by ring]
    linear_combination (-2 * Real.sqrt π / (2 : ℂ) ^ (a / 2 + 1 / 4) : ℂ) * hΓ

/-- **DLMF 12.8.1**, the three-term recurrence of `U` in the parameter:
`z U(a, z) − U(a − 1, z) + (a + ½) U(a + 1, z) = 0`, for all complex `a` and `z`. -/
theorem parabolicCylinderU_recurrence (a z : ℂ) :
    z * parabolicCylinderU a z - parabolicCylinderU (a - 1) z +
      (a + 1 / 2) * parabolicCylinderU (a + 1) z = 0 := by
  linear_combination deriv_parabolicCylinderU a z - deriv_parabolicCylinderU_eq_mul_sub a z

/-- The recurrence DLMF 12.8.1 at `a + 1`, solved for `U(a, z)`:
`U(a, z) = z U(a + 1, z) + (a + 3/2) U(a + 2, z)`, for all complex `a` and `z`. -/
theorem parabolicCylinderU_eq_add_two (a z : ℂ) : parabolicCylinderU a z =
    z * parabolicCylinderU (a + 1) z + (a + 3 / 2) * parabolicCylinderU (a + 2) z := by
  have h := parabolicCylinderU_recurrence (a + 1) z
  rw [add_sub_cancel_right, show a + 1 + 1 / 2 = a + 3 / 2 by ring,
    show a + 1 + 1 = a + 2 by ring] at h
  linear_combination -h

/-- **DLMF 12.8.4**: `2 U′(a, z) = −U(a − 1, z) − (a + ½) U(a + 1, z)`, for all complex `a`
and `z`. -/
theorem two_mul_deriv_parabolicCylinderU (a z : ℂ) :
    2 * deriv (parabolicCylinderU a) z =
      -parabolicCylinderU (a - 1) z - (a + 1 / 2) * parabolicCylinderU (a + 1) z := by
  linear_combination deriv_parabolicCylinderU_eq_mul_sub a z + deriv_parabolicCylinderU a z

/-! ### Recurrences of `V` -/

/-- **DLMF 12.8.7**: `V′(a, z) = −(z/2) V(a, z) + V(a + 1, z)`, for all complex `a` and `z`. -/
theorem deriv_parabolicCylinderV (a z : ℂ) :
    deriv (parabolicCylinderV a) z =
      -(z / 2) * parabolicCylinderV a z + parabolicCylinderV (a + 1) z := by
  have h := deriv_add_mul_eq_of_weber_ode (one_pow 2) (differentiable_parabolicCylinderV a)
    (deriv_deriv_parabolicCylinderV a) (differentiable_parabolicCylinderV (a + 1))
    (deriv_deriv_parabolicCylinderV (a + 1)) (c := 1) ?_ ?_ z
  · linear_combination h
  · rw [deriv_parabolicCylinderV_zero_right, parabolicCylinderV_zero_right,
      show (a + 1) / 2 + 1 / 4 = a / 2 + 3 / 4 by ring,
      show 3 / 4 - (a + 1) / 2 = 1 / 4 - a / 2 by ring,
      show 1 / 4 + (a + 1) / 2 = 3 / 4 + a / 2 by ring]
    ring
  · have hp := one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (-1 / 4 - a / 2)
    have ht := one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (1 / 4 + a / 2)
    rw [deriv_parabolicCylinderV_zero_right, parabolicCylinderV_zero_right,
      show (a + 1) / 2 + 3 / 4 = a / 2 + 1 / 4 + 1 by ring,
      show 1 / 4 - (a + 1) / 2 = -1 / 4 - a / 2 by ring,
      show 3 / 4 + (a + 1) / 2 = 1 / 4 + a / 2 + 1 by ring,
      cpow_add (a / 2 + 1 / 4) 1 two_ne_zero, cpow_one,
      show 3 / 4 - a / 2 = -1 / 4 - a / 2 + 1 by ring]
    linear_combination ((a + 1 / 2) * π * (2 : ℂ) ^ (a / 2 + 1 / 4) *
        ((Gamma (-1 / 4 - a / 2 + 1))⁻¹) ^ 2) * ht -
      (2 * π * (2 : ℂ) ^ (a / 2 + 1 / 4) * (Gamma (1 / 4 + a / 2 + 1))⁻¹ *
        ((Gamma (-1 / 4 - a / 2))⁻¹ + (-1 / 4 - a / 2) * (Gamma (-1 / 4 - a / 2 + 1))⁻¹)) * hp

/-- **DLMF 12.8.6**: `V′(a, z) = (z/2) V(a, z) + (a − ½) V(a − 1, z)`, for all complex `a`
and `z`. -/
theorem deriv_parabolicCylinderV_eq_mul_add (a z : ℂ) :
    deriv (parabolicCylinderV a) z =
      z / 2 * parabolicCylinderV a z + (a - 1 / 2) * parabolicCylinderV (a - 1) z := by
  have h := deriv_add_mul_eq_of_weber_ode neg_one_sq (differentiable_parabolicCylinderV a)
    (deriv_deriv_parabolicCylinderV a) (differentiable_parabolicCylinderV (a - 1))
    (fun z => by rw [← sub_eq_add_neg]; exact deriv_deriv_parabolicCylinderV (a - 1) z)
    (c := a - 1 / 2) ?_ ?_ z
  · linear_combination h
  · have hq := one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (1 / 4 - a / 2)
    have hr := one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (a / 2 - 1 / 4)
    rw [deriv_parabolicCylinderV_zero_right, parabolicCylinderV_zero_right,
      show (a - 1) / 2 + 1 / 4 = a / 2 - 1 / 4 by ring,
      show 3 / 4 - (a - 1) / 2 = 1 / 4 - a / 2 + 1 by ring,
      show 1 / 4 + (a - 1) / 2 = a / 2 - 1 / 4 by ring,
      show a / 2 + 3 / 4 = a / 2 - 1 / 4 + 1 by ring,
      cpow_add (a / 2 - 1 / 4) 1 two_ne_zero, cpow_one,
      show 3 / 4 + a / 2 = a / 2 - 1 / 4 + 1 by ring]
    linear_combination (2 * π * (2 : ℂ) ^ (a / 2 - 1 / 4) * (Gamma (a / 2 - 1 / 4 + 1))⁻¹ *
        ((Gamma (1 / 4 - a / 2))⁻¹ + (1 / 4 - a / 2) * (Gamma (1 / 4 - a / 2 + 1))⁻¹)) * hq -
      ((a - 1 / 2) * π * (2 : ℂ) ^ (a / 2 - 1 / 4) * ((Gamma (1 / 4 - a / 2 + 1))⁻¹) ^ 2) * hr
  · rw [deriv_parabolicCylinderV_zero_right, parabolicCylinderV_zero_right,
      show (a - 1) / 2 + 3 / 4 = a / 2 + 1 / 4 by ring,
      show 1 / 4 - (a - 1) / 2 = 3 / 4 - a / 2 by ring,
      show 3 / 4 + (a - 1) / 2 = 1 / 4 + a / 2 by ring]
    ring

/-- **DLMF 12.8.5**, the three-term recurrence of `V` in the parameter:
`z V(a, z) − V(a + 1, z) + (a − ½) V(a − 1, z) = 0`, for all complex `a` and `z`. -/
theorem parabolicCylinderV_recurrence (a z : ℂ) :
    z * parabolicCylinderV a z - parabolicCylinderV (a + 1) z +
      (a - 1 / 2) * parabolicCylinderV (a - 1) z = 0 := by
  linear_combination deriv_parabolicCylinderV a z - deriv_parabolicCylinderV_eq_mul_add a z

/-- **DLMF 12.8.8**: `2 V′(a, z) = V(a + 1, z) + (a − ½) V(a − 1, z)`, for all complex `a`
and `z`. -/
theorem two_mul_deriv_parabolicCylinderV (a z : ℂ) :
    2 * deriv (parabolicCylinderV a) z =
      parabolicCylinderV (a + 1) z + (a - 1 / 2) * parabolicCylinderV (a - 1) z := by
  linear_combination deriv_parabolicCylinderV_eq_mul_add a z + deriv_parabolicCylinderV a z

/-! ### Whittaker's notation -/

/-- The three-term recurrence of Whittaker's `D_ν` (Whittaker–Watson §16.61):
`D_{ν+1}(z) − z D_ν(z) + ν D_{ν−1}(z) = 0`, for all complex `ν` and `z`. -/
theorem parabolicCylinderD_recurrence (ν z : ℂ) :
    parabolicCylinderD (ν + 1) z - z * parabolicCylinderD ν z +
      ν * parabolicCylinderD (ν - 1) z = 0 := by
  simp only [parabolicCylinderD_def]
  rw [show -(ν + 1) - 1 / 2 = (-ν - 1 / 2) - 1 by ring,
    show -(ν - 1) - 1 / 2 = (-ν - 1 / 2) + 1 by ring]
  linear_combination -parabolicCylinderU_recurrence (-ν - 1 / 2) z

/-- The derivative of Whittaker's `D_ν` (Whittaker–Watson §16.61):
`D_ν′(z) = −(z/2) D_ν(z) + ν D_{ν−1}(z)`, for all complex `ν` and `z`. -/
theorem deriv_parabolicCylinderD (ν z : ℂ) :
    deriv (parabolicCylinderD ν) z =
      -(z / 2) * parabolicCylinderD ν z + ν * parabolicCylinderD (ν - 1) z := by
  rw [show parabolicCylinderD ν = parabolicCylinderU (-ν - 1 / 2) from
      funext (parabolicCylinderD_def ν), deriv_parabolicCylinderU, parabolicCylinderD_def,
    show -(ν - 1) - 1 / 2 = (-ν - 1 / 2) + 1 by ring]
  ring

end TauCeti
