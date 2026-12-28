/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Ladder
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.CompMul

/-!
# The harmonic-oscillator eigen-equation for the Hermite functions

This file proves the **oscillator identity**: the Hermite functions `ψₙ` (`TauCeti.hermiteFunction`,
`ψₙ(x) = Hₙ(x√2) exp(-x²/2) / √(n!√π)`) are the eigenfunctions of the quantum harmonic oscillator,

`-ψₙ'' + x²·ψₙ = (2n+1)·ψₙ`.

The whole argument stays at the pointwise level and is built directly on the creation and
annihilation identities proved in `TauCeti.Analysis.SpecialFunctions.Hermite.Function.Ladder`:

* `TauCeti.mul_sub_deriv_hermiteFunction` — `x·ψₙ - ψₙ' = √(2(n+1))·ψ_{n+1}` (creation);
* `TauCeti.mul_add_deriv_hermiteFunction` — `x·ψₙ + ψₙ' = √(2n)·ψ_{n-1}` (annihilation).

Writing `c = √(2(n+1))`, the creation identity gives `ψₙ' = x·ψₙ - c·ψ_{n+1}`, so differentiating
once more (product rule) and eliminating `ψ_{n+1}'` through the annihilation identity at index
`n+1` (`x·ψ_{n+1} + ψ_{n+1}' = c·ψₙ`, since `√(2(n+1))` is again `c`) collapses every neighbouring
mode, using only `c² = 2(n+1)`:

`ψₙ'' = ψₙ + x·ψₙ' - c·ψ_{n+1}' = x²·ψₙ - (2n+1)·ψₙ`.

The main results are the closed form of the second derivative, `TauCeti.deriv_deriv_hermiteFunction`
(`ψₙ'' = (x² - (2n+1))·ψₙ`), and the eigen-equation `TauCeti.hermiteFunction_oscillator` in the form
`-ψₙ'' + x²·ψₙ = (2n+1)·ψₙ`.

Dilating, `g(x) = ψₙ(c x)` solves `-g'' + ω² x² g = ω (2n+1) g` with `ω = c²`
(`TauCeti.hermiteFunction_comp_mul_oscillator`). For `c ≠ 0` the dilated Hermite functions are
nonzero and square-integrable, so they are eigenfunctions of the harmonic oscillator of frequency
`ω`; for `c = 0` the identity holds trivially for the constant `ψₙ(0)`.

Rescaling about a centre `c` instead, `t ↦ ψₖ(c + t / s)` has derivative `ψₖ'(c + t / s) / s`
(`TauCeti.hasDerivAt_hermiteFunction_add_div`), and that derivative has derivative
`-(1 + ε(t)) ψₖ(c + t / s)` with `ε(t) = (2k + 1 - (c + t / s)²) / s² - 1`
(`TauCeti.hasDerivAt_deriv_hermiteFunction_add_div`, the rescaled Hermite equation, valid for every
`s` including `s = 0`). These are the forms used to compare `ψₖ(c + t / s)` with trigonometric
functions.

No case split on `n` is needed: the neighbour that would require the Nat-clamped index `n-1` never
enters, because the derivation uses the creation identity at `n` and the annihilation identity at
`n+1`, whose lower index `(n+1)-1 = n` is exact.
-/

public section

namespace TauCeti

open Polynomial

/-- **Second derivative of the Hermite function** (the derivative form). The Hermite function `ψₙ`
solves `ψₙ'' = (x² - (2n+1))·ψₙ`; this states that the derivative of `ψₙ'` at `x` equals
`(x² - (2n+1))·ψₙ(x)`. -/
theorem hasDerivAt_deriv_hermiteFunction (n : ℕ) (x : ℝ) :
    HasDerivAt (deriv (hermiteFunction n))
      ((x ^ 2 - (2 * n + 1)) * hermiteFunction n x) x := by
  set c := Real.sqrt (2 * ((n : ℝ) + 1)) with hc
  have hc2 : c * c = 2 * ((n : ℝ) + 1) := Real.mul_self_sqrt (by positivity)
  -- `ψₙ'` as an explicit function, from the creation identity.
  have hcre_fun : ∀ y : ℝ,
      deriv (hermiteFunction n) y = y * hermiteFunction n y - c * hermiteFunction (n + 1) y := by
    intro y
    have h := mul_sub_deriv_hermiteFunction n y
    rw [← hc] at h
    linarith
  -- The value of `ψₙ''`, assembled from `ψₙ'` and `ψ_{n+1}'` and reduced to `(x² - (2n+1))·ψₙ`.
  have hval :
      (1 * hermiteFunction n x + x * deriv (hermiteFunction n) x)
          - c * deriv (hermiteFunction (n + 1)) x
        = (x ^ 2 - (2 * n + 1)) * hermiteFunction n x := by
    have hcre := hcre_fun x
    have hann : x * hermiteFunction (n + 1) x + deriv (hermiteFunction (n + 1)) x
        = c * hermiteFunction n x := by
      have h := mul_add_deriv_hermiteFunction (n + 1) x
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at h
      rw [← hc] at h
      exact h
    linear_combination x * hcre - c * hann - hermiteFunction n x * hc2
  -- Differentiate the explicit form of `ψₙ'`, then transport back to `deriv (hermiteFunction n)`.
  have p1 := (hasDerivAt_id' (x := x)).mul
    (hasDerivAt_hermiteFunction n x).differentiableAt.hasDerivAt
  have p2 := ((hasDerivAt_hermiteFunction (n + 1) x).differentiableAt.hasDerivAt).const_mul c
  have hP : HasDerivAt (fun y => y * hermiteFunction n y - c * hermiteFunction (n + 1) y)
      ((x ^ 2 - (2 * n + 1)) * hermiteFunction n x) x := by
    have hsub := p1.sub p2
    rwa [hval] at hsub
  exact hP.congr_of_eventuallyEq (Filter.Eventually.of_forall hcre_fun)

/-- **Second derivative of the Hermite function.** `ψₙ'' = (x² - (2n+1))·ψₙ`; the closed form
behind the harmonic-oscillator eigen-equation. -/
@[simp, grind =]
theorem deriv_deriv_hermiteFunction (n : ℕ) (x : ℝ) :
    deriv (deriv (hermiteFunction n)) x = (x ^ 2 - (2 * n + 1)) * hermiteFunction n x :=
  (hasDerivAt_deriv_hermiteFunction n x).deriv

/-- **The harmonic-oscillator eigen-equation.** The Hermite function `ψₙ` is an eigenfunction of the
Schrödinger operator `-d²/dx² + x²` with eigenvalue `2n+1`:

`-ψₙ'' + x²·ψₙ = (2n+1)·ψₙ`. -/
theorem hermiteFunction_oscillator (n : ℕ) (x : ℝ) :
    -deriv (deriv (hermiteFunction n)) x + x ^ 2 * hermiteFunction n x
      = (2 * n + 1) * hermiteFunction n x := by
  rw [deriv_deriv_hermiteFunction]
  ring

/-- The oscillator eigen-equation phrased with `iteratedDeriv 2`. -/
@[simp, grind =]
theorem iteratedDeriv_two_hermiteFunction (n : ℕ) (x : ℝ) :
    iteratedDeriv 2 (hermiteFunction n) x = (x ^ 2 - (2 * n + 1)) * hermiteFunction n x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_deriv_hermiteFunction]

/-- The second derivative of the dilated Hermite function `x ↦ ψₙ(c x)`. -/
theorem deriv_deriv_hermiteFunction_comp_mul (n : ℕ) (c x : ℝ) :
    deriv (deriv fun y ↦ hermiteFunction n (c * y)) x =
      c ^ 2 * ((c * x) ^ 2 - (2 * n + 1)) * hermiteFunction n (c * x) := by
  have h₁ : deriv (fun y ↦ hermiteFunction n (c * y)) =
      fun y ↦ c * deriv (hermiteFunction n) (c * y) :=
    funext fun y ↦ by rw [deriv_comp_mul_left, smul_eq_mul]
  rw [h₁, deriv_const_mul_field']
  dsimp only
  rw [deriv_comp_mul_left, smul_eq_mul, deriv_deriv_hermiteFunction]
  ring

/-- **The harmonic-oscillator eigen-equation at frequency `ω = c²`.** The dilated Hermite function
`g(x) = ψₙ(c x)` satisfies

`-g'' + ω² x² g = ω (2n+1) g`.

For `c ≠ 0` it is a nonzero square-integrable eigenfunction of `-d²/dx² + ω² x²` with eigenvalue
`ω (2n+1)`. -/
theorem hermiteFunction_comp_mul_oscillator (n : ℕ) (c x : ℝ) :
    -deriv (deriv fun y ↦ hermiteFunction n (c * y)) x + (c ^ 2) ^ 2 * x ^ 2 *
        hermiteFunction n (c * x) =
      c ^ 2 * (2 * n + 1) * hermiteFunction n (c * x) := by
  rw [deriv_deriv_hermiteFunction_comp_mul]
  ring

/-- The **derivative of a rescaled Hermite function**: `t ↦ ψₖ(c + t / s)` has derivative
`ψₖ'(c + t / s) / s`. -/
theorem hasDerivAt_hermiteFunction_add_div (k : ℕ) (c s t : ℝ) :
    HasDerivAt (fun t ↦ hermiteFunction k (c + t / s))
      (deriv (hermiteFunction k) (c + t / s) / s) t := by
  have hd : HasDerivAt (fun t : ℝ ↦ c + t / s) (1 / s) t := by
    simpa using ((hasDerivAt_id t).div_const s).const_add c
  have h1 := ((contDiff_hermiteFunction k).differentiable (by simp)).differentiableAt
    (x := c + t / s) |>.hasDerivAt
  exact (h1.comp t hd).congr_deriv (by ring)

/-- The **rescaled Hermite equation**: the derivative `t ↦ ψₖ'(c + t / s) / s` of the rescaled
Hermite function has derivative `-(1 + ε(t)) ψₖ(c + t / s)` with
`ε(t) = (2k + 1 - (c + t / s)²) / s² - 1`. No `s ≠ 0` is needed: for `s = 0` (with `x / 0 = 0`)
the function is `0` and so is the claimed derivative. -/
theorem hasDerivAt_deriv_hermiteFunction_add_div (k : ℕ) (c s t : ℝ) :
    HasDerivAt (fun t ↦ deriv (hermiteFunction k) (c + t / s) / s)
      (-(1 + ((2 * k + 1 - (c + t / s) ^ 2) / s ^ 2 - 1)) * hermiteFunction k (c + t / s)) t := by
  -- for `s = 0` both sides vanish: the function is `0` and the coefficient is `-(1 - 1)`
  rcases eq_or_ne s 0 with rfl | hs
  · simpa using hasDerivAt_const t (0 : ℝ)
  have hd : HasDerivAt (fun t : ℝ ↦ c + t / s) (1 / s) t := by
    simpa using ((hasDerivAt_id t).div_const s).const_add c
  refine (((hasDerivAt_deriv_hermiteFunction k (c + t / s)).comp t hd).div_const s).congr_deriv ?_
  field_simp
  ring

end TauCeti
