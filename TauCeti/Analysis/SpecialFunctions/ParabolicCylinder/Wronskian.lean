/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Weber.Equation
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.ODE.Wronskian
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.Values

/-!
# Wronskian, uniqueness and rotations for Weber's equation

An entire solution of Weber's equation `w'' = (z²/4 + a) w` (DLMF 12.2.2) is written with the
explicit hypotheses `Differentiable ℂ f` and `∀ z, deriv^[2] f z = (z ^ 2 / 4 + a) * f z`.
The Wronskian `f g' − f' g` of two such solutions is constant (Abel's identity, DLMF 1.13.5,
without a first-derivative term). For the even and odd solutions `u₁(a, ·)`, `u₂(a, ·)` it is
`1`, by their initial values at `0`. Hence every solution is
`f(0) u₁(a, ·) + f'(0) u₂(a, ·)`, and two solutions with the same value and derivative at one
point agree (DLMF §1.13(i)).

The equation is invariant under rotations of the variable: if `f` solves it with parameter `a`,
then `z ↦ f(c z)` solves `w'' = (c⁴ z²/4 + c² a) w`. For `c⁴ = 1` this is Weber's equation with
parameter `c² a`: `f(−z)` solves it with `a` and `f(± i z)` with `−a`. For `c = e^{± i π/4}` it
is the oscillatory equation `w'' = (a − z²/4) w` (DLMF 12.2.3), when `f` solves DLMF 12.2.2 with
parameter `∓ i a` (Whittaker–Watson §16.51, p. 347).

## Main results

* `TauCeti.wronskian_eq_of_weber_ode`: the Wronskian of two entire solutions is constant.
* `TauCeti.wronskian_mul_eq_add_of_weber_ode`: the linear relation between three entire solutions,
  with their Wronskians as coefficients.
* `TauCeti.parabolicCylinderEven_mul_deriv_sub`: `u₁ u₂' − u₁' u₂ = 1`.
* `TauCeti.eq_parabolicCylinderEven_add_parabolicCylinderOdd_of_wronskian`: a solution in terms
  of its Wronskians with `u₂` and `u₁` at any point.
* `TauCeti.eq_parabolicCylinderEven_add_parabolicCylinderOdd`: every entire solution is
  `f(0) u₁(a, ·) + f'(0) u₂(a, ·)`.
* `TauCeti.eq_of_weber_ode`, `TauCeti.eq_zero_of_weber_ode`: uniqueness for given value and
  derivative at one point.
* `TauCeti.weber_ode_const_mul`: a constant multiple of a solution is a solution.
* `TauCeti.weber_ode_comp_mul_left`: the rotated equation for `z ↦ f(c z)`, and its cases
  `TauCeti.weber_ode_comp_neg`, `TauCeti.weber_ode_comp_mul_I`, `TauCeti.weber_ode_comp_neg_I`,
  `TauCeti.weber_ode_comp_exp_pi_mul_I_div_four` and
  `TauCeti.weber_ode_comp_exp_neg_pi_mul_I_div_four`.

## References

* *NIST Digital Library of Mathematical Functions*, [§1.13(i)](https://dlmf.nist.gov/1.13.i) and
  [§12.2](https://dlmf.nist.gov/12.2).
* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge, 1927,
  §16.51, p. 347.
* N. M. Temme, *Special Functions*, Wiley, 1996, §7.3.3, p. 179.

The uniqueness argument follows the lean-DLMF project (<https://github.com/bjbraams/lean-DLMF>),
file `DLMF/ParabolicCylinder/Basic/WeberEquation.lean` (`IsWeberSolution.wronskian_eq`,
`IsWeberSolution.eq_zero`, `IsWeberSolution.eq_of_initial`), where solutions carry an explicit
derivative function.
-/

public section

open Complex

open scoped Real

namespace TauCeti

variable {a : ℂ} {f g h : ℂ → ℂ}

/-- **Abel's identity** for Weber's equation (DLMF 12.2.2): the Wronskian `f g' − f' g` of two
entire solutions with the same parameter `a` takes the same value at any two points. -/
theorem wronskian_eq_of_weber_ode (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hf' : ∀ z, deriv^[2] f z = (z ^ 2 / 4 + a) * f z)
    (hg' : ∀ z, deriv^[2] g z = (z ^ 2 / 4 + a) * g z) (z w : ℂ) :
    f z * deriv g z - deriv f z * g z = f w * deriv g w - deriv f w * g w :=
  wronskian_eq_of_iteratedDeriv_eq_mul (q := fun z => z ^ 2 / 4 + a) isOpen_univ
    isPreconnected_univ hf.contDiff.contDiffOn (fun x _ => by rw [iteratedDeriv_eq_iterate, hf'])
    hg.contDiff.contDiffOn (fun x _ => by rw [iteratedDeriv_eq_iterate, hg']) (Set.mem_univ z)
    (Set.mem_univ w)

/-- Three entire solutions `f`, `g`, `h` of Weber's equation (DLMF 12.2.2) with the same parameter
`a` satisfy `𝒲{g, h}(w) f(z) = 𝒲{f, h}(w) g(z) + 𝒲{g, f}(w) h(z)`, with the Wronskians
`𝒲{f, g} = f g' − f' g` taken at any one point `w`. -/
theorem wronskian_mul_eq_add_of_weber_ode (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hh : Differentiable ℂ h) (hf' : ∀ z, deriv^[2] f z = (z ^ 2 / 4 + a) * f z)
    (hg' : ∀ z, deriv^[2] g z = (z ^ 2 / 4 + a) * g z)
    (hh' : ∀ z, deriv^[2] h z = (z ^ 2 / 4 + a) * h z) (w z : ℂ) :
    (g w * deriv h w - deriv g w * h w) * f z =
      (f w * deriv h w - deriv f w * h w) * g z + (g w * deriv f w - deriv g w * f w) * h z :=
  wronskian_mul_eq_add_of_iteratedDeriv_eq_mul (q := fun z => z ^ 2 / 4 + a) isOpen_univ
    isPreconnected_univ hf.contDiff.contDiffOn (fun x _ => by rw [iteratedDeriv_eq_iterate, hf'])
    hg.contDiff.contDiffOn (fun x _ => by rw [iteratedDeriv_eq_iterate, hg'])
    hh.contDiff.contDiffOn (fun x _ => by rw [iteratedDeriv_eq_iterate, hh']) (Set.mem_univ z)
    (Set.mem_univ w)

/-- **The Wronskian of the even and odd solutions** (Temme §7.3.3):
`u₁(a, z) u₂'(a, z) − u₁'(a, z) u₂(a, z) = 1` for all complex `a` and `z`. -/
theorem parabolicCylinderEven_mul_deriv_sub (a z : ℂ) :
    parabolicCylinderEven a z * deriv (parabolicCylinderOdd a) z -
      deriv (parabolicCylinderEven a) z * parabolicCylinderOdd a z = 1 := by
  rw [wronskian_eq_of_weber_ode (differentiable_parabolicCylinderEven a)
    (differentiable_parabolicCylinderOdd a) (deriv_deriv_parabolicCylinderEven a)
    (deriv_deriv_parabolicCylinderOdd a) z 0]
  simp

/-- An entire solution `f` of Weber's equation (DLMF 12.2.2) with parameter `a` is
`W(f, u₂)(w) u₁(a, ·) + W(u₁, f)(w) u₂(a, ·)`, with the Wronskians `W(f, g) = f g' − f' g` taken
at any one point `w`. -/
theorem eq_parabolicCylinderEven_add_parabolicCylinderOdd_of_wronskian (hf : Differentiable ℂ f)
    (hode : ∀ z, deriv^[2] f z = (z ^ 2 / 4 + a) * f z) (w z : ℂ) :
    f z = (f w * deriv (parabolicCylinderOdd a) w - deriv f w * parabolicCylinderOdd a w) *
        parabolicCylinderEven a z +
      (parabolicCylinderEven a w * deriv f w - deriv (parabolicCylinderEven a) w * f w) *
        parabolicCylinderOdd a z := by
  rw [← wronskian_mul_eq_add_of_weber_ode hf (differentiable_parabolicCylinderEven a)
    (differentiable_parabolicCylinderOdd a) hode (deriv_deriv_parabolicCylinderEven a)
    (deriv_deriv_parabolicCylinderOdd a) w z, parabolicCylinderEven_mul_deriv_sub, one_mul]

/-- **Uniqueness** for Weber's equation (DLMF 12.2.2): every entire solution `f` with parameter
`a` is `f(0) u₁(a, ·) + f'(0) u₂(a, ·)`. -/
theorem eq_parabolicCylinderEven_add_parabolicCylinderOdd (hf : Differentiable ℂ f)
    (hode : ∀ z, deriv^[2] f z = (z ^ 2 / 4 + a) * f z) :
    f = fun z => f 0 * parabolicCylinderEven a z + deriv f 0 * parabolicCylinderOdd a z :=
  funext fun z => by
    simpa using eq_parabolicCylinderEven_add_parabolicCylinderOdd_of_wronskian hf hode 0 z

/-- Two entire solutions of Weber's equation (DLMF 12.2.2) with the same parameter, the same
value and the same derivative at one point `w` are equal. -/
theorem eq_of_weber_ode (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hf' : ∀ z, deriv^[2] f z = (z ^ 2 / 4 + a) * f z)
    (hg' : ∀ z, deriv^[2] g z = (z ^ 2 / 4 + a) * g z) {w : ℂ} (h₀ : f w = g w)
    (h₁ : deriv f w = deriv g w) : f = g :=
  funext fun z => by
    rw [eq_parabolicCylinderEven_add_parabolicCylinderOdd_of_wronskian hf hf' w z,
      eq_parabolicCylinderEven_add_parabolicCylinderOdd_of_wronskian hg hg' w z, h₀, h₁]

/-- An entire solution of Weber's equation (DLMF 12.2.2) that vanishes together with its
derivative at one point `w` is identically zero. -/
theorem eq_zero_of_weber_ode (hf : Differentiable ℂ f)
    (hode : ∀ z, deriv^[2] f z = (z ^ 2 / 4 + a) * f z) {w : ℂ} (h₀ : f w = 0)
    (h₁ : deriv f w = 0) : f = 0 :=
  eq_of_weber_ode hf (differentiable_const 0) hode (fun z => by simp) h₀ (by simpa using h₁)

/-- A constant multiple of a solution of Weber's equation (DLMF 12.2.2) solves it too. No
differentiability of `f` is needed. -/
theorem weber_ode_const_mul (hode : ∀ z, deriv^[2] f z = (z ^ 2 / 4 + a) * f z) (c z : ℂ) :
    deriv^[2] (fun w => c * f w) z = (z ^ 2 / 4 + a) * (c * f z) := by
  have h := hode z
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at h ⊢
  simp only [deriv_const_mul_field', h]
  ring

/-- **Rotation of Weber's equation**: if `f` solves `w'' = (z²/4 + a) w` (DLMF 12.2.2), then
`z ↦ f(c z)` solves `w'' = (c⁴ z²/4 + c² a) w`, for every complex `c`. No differentiability of
`f` is needed. -/
theorem weber_ode_comp_mul_left (hode : ∀ z, deriv^[2] f z = (z ^ 2 / 4 + a) * f z) (c z : ℂ) :
    deriv^[2] (fun u => f (c * u)) z = (c ^ 4 * z ^ 2 / 4 + c ^ 2 * a) * f (c * z) := by
  simp only [← iteratedDeriv_eq_iterate, iteratedDeriv_comp_mul_left, smul_eq_mul]
  rw [iteratedDeriv_eq_iterate, hode]
  ring

/-- **Reflection**: if `f` solves Weber's equation (DLMF 12.2.2) with parameter `a`, so does
`z ↦ f(−z)`. -/
theorem weber_ode_comp_neg (hode : ∀ z, deriv^[2] f z = (z ^ 2 / 4 + a) * f z) (z : ℂ) :
    deriv^[2] (fun u => f (-u)) z = (z ^ 2 / 4 + a) * f (-z) := by
  simpa [show (-1 : ℂ) ^ 4 = 1 by norm_num] using weber_ode_comp_mul_left hode (-1) z

/-- **Rotation by `i`**: if `f` solves Weber's equation (DLMF 12.2.2) with parameter `a`, then
`z ↦ f(i z)` solves it with parameter `−a`. -/
theorem weber_ode_comp_mul_I (hode : ∀ z, deriv^[2] f z = (z ^ 2 / 4 + a) * f z) (z : ℂ) :
    deriv^[2] (fun u => f (I * u)) z = (z ^ 2 / 4 + -a) * f (I * z) := by
  rw [weber_ode_comp_mul_left hode I z, I_sq, I_pow_four]
  ring

/-- **Rotation by `−i`**: if `f` solves Weber's equation (DLMF 12.2.2) with parameter `a`, then
`z ↦ f(−i z)` solves it with parameter `−a`. -/
theorem weber_ode_comp_neg_I (hode : ∀ z, deriv^[2] f z = (z ^ 2 / 4 + a) * f z) (z : ℂ) :
    deriv^[2] (fun u => f (-I * u)) z = (z ^ 2 / 4 + -a) * f (-I * z) := by
  rw [weber_ode_comp_mul_left hode (-I) z, neg_sq, neg_pow, I_sq, I_pow_four]
  ring

/-- **Weber's equation and its oscillatory form**: if `f` solves Weber's equation (DLMF 12.2.2)
with parameter `−i a`, then `z ↦ f(e^{i π/4} z)` solves `w'' = (a − z²/4) w`, the equation
`w'' + (z²/4 − a) w = 0` (DLMF 12.2.3). -/
theorem weber_ode_comp_exp_pi_mul_I_div_four
    (hode : ∀ z, deriv^[2] f z = (z ^ 2 / 4 + -(I * a)) * f z) (z : ℂ) :
    deriv^[2] (fun u => f (exp (π * I / 4) * u)) z =
      (a - z ^ 2 / 4) * f (exp (π * I / 4) * z) := by
  rw [weber_ode_comp_mul_left hode _ z, exp_pi_mul_I_div_four_pow_four,
    exp_pi_mul_I_div_four_sq]
  linear_combination -a * f (exp (π * I / 4) * z) * I_sq

/-- **Weber's equation and its oscillatory form**: if `f` solves Weber's equation (DLMF 12.2.2)
with parameter `i a`, then `z ↦ f(e^{−i π/4} z)` solves `w'' = (a − z²/4) w`, the equation
`w'' + (z²/4 − a) w = 0` (DLMF 12.2.3). -/
theorem weber_ode_comp_exp_neg_pi_mul_I_div_four
    (hode : ∀ z, deriv^[2] f z = (z ^ 2 / 4 + I * a) * f z) (z : ℂ) :
    deriv^[2] (fun u => f (exp (-(π * I / 4)) * u)) z =
      (a - z ^ 2 / 4) * f (exp (-(π * I / 4)) * z) := by
  rw [weber_ode_comp_mul_left hode _ z, exp_neg_pi_mul_I_div_four_pow_four,
    exp_neg_pi_mul_I_div_four_sq]
  linear_combination -a * f (exp (-(π * I / 4)) * z) * I_sq

end TauCeti
