/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LFunction.FunctionalEquation
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Gamma.Archimedean
import TauCeti.NumberTheory.LSeries.CentralDerivative

/-!
# The derivative of the level-`N` completed L-function at a zero

Away from the zeros of `Gammaℂ` (the non-positive integers), the level-`N` completed
L-function `CuspForm.frickeCompletedL f N` of a cusp form `f` is
`N^(s/2) (2π)^(-s) Γ(s) L(s, f)`. Its archimedean factor is half of Mathlib's
`Complex.Gammaℂ s = 2 (2π)^(-s) Γ(s)`, so away from those points it is half of the completion
`N^(s/2) Γ_ℂ(s) L(s, f)`.

At a zero `s₀` of `L(·, f)` with `Γ_ℂ(s₀) ≠ 0`, its derivative is
`N^(s₀/2) Γ_ℂ(s₀) L'(s₀, f) / 2`. For a form of weight two the centre is `s = 1`, and a central
zero gives the derivative `√N L'(1, f) / (2π)`, half of the value `√N L'(1, f) / π` for the
completion built from `Γ_ℂ`.

## Main results

* `CuspForm.hasDerivAt_frickeCompletedL_of_L_eq_zero`: the derivative at a zero of the
  L-function away from the zeros of `Gammaℂ`.
* `CuspForm.hasDerivAt_frickeCompletedL_one_of_L_eq_zero` and
  `CuspForm.deriv_frickeCompletedL_one_of_L_eq_zero`: at a zero at `s = 1`, the derivative is
  `√N L'(1, f) / (2π)`.

## References

* L. Cai, J. Shu, Y. Tian, *Explicit Gross–Zagier and Waldspurger formulae*, Algebra Number Theory
  8 (2014), §1.2.
-/

public section

open Complex Filter Topology

namespace CuspForm

variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {k : ℤ}

/-- Near a point where `Gammaℂ` does not vanish, the level-`N` completed L-function agrees with
`N^(s/2) Γ_ℂ(s) L(s, f) / 2`. -/
private theorem frickeCompletedL_eventuallyEq (f : CuspForm Γ k) (N : ℕ+) (hk : 0 < k)
    {s₀ : ℂ} (hΓ : Gammaℂ s₀ ≠ 0) :
    frickeCompletedL f N =ᶠ[𝓝 s₀]
      fun s ↦ ((N : ℕ) : ℂ) ^ (s / 2) * Gammaℂ s * ModularForm.L hk f s / 2 := by
  filter_upwards [(Complex.continuousAt_Gammaℂ hΓ).eventually_ne hΓ] with s hs
  exact frickeCompletedL_eq_cpow_mul_Gammaℂ_mul_L_div_two f N hk hs

/-- **The derivative of the completed L-function at a zero.** If `L(s₀, f) = 0` and
`Γ_ℂ(s₀) ≠ 0`, the level-`N` completed L-function has derivative
`N^(s₀/2) Γ_ℂ(s₀) L'(s₀, f) / 2` at `s₀`. -/
theorem hasDerivAt_frickeCompletedL_of_L_eq_zero (f : CuspForm Γ k) (N : ℕ+) (hk : 0 < k)
    {s₀ : ℂ} (hΓ : Gammaℂ s₀ ≠ 0) (hL : ModularForm.L hk f s₀ = 0) :
    HasDerivAt (frickeCompletedL f N)
      (((N : ℕ) : ℂ) ^ (s₀ / 2) * Gammaℂ s₀ * deriv (ModularForm.L hk f) s₀ / 2) s₀ :=
  ((TauCeti.hasDerivAt_cpow_mul_Gammaℂ_mul_of_eq_zero hΓ
    (differentiable_L hk f s₀).hasDerivAt hL).div_const 2).congr_of_eventuallyEq
    (frickeCompletedL_eventuallyEq f N hk hΓ)

/-- **The completed L-function at a central zero `s = 1`.** If `L(1, f) = 0`, the level-`N`
completed L-function has derivative `√N L'(1, f) / (2π)` at `1`. For a form of weight two,
`s = 1` is the centre of the functional equation. -/
theorem hasDerivAt_frickeCompletedL_one_of_L_eq_zero (f : CuspForm Γ k) (N : ℕ+) (hk : 0 < k)
    (hL : ModularForm.L hk f 1 = 0) :
    HasDerivAt (frickeCompletedL f N)
      (Real.sqrt (N : ℕ) * deriv (ModularForm.L hk f) 1 / (2 * Real.pi)) 1 := by
  convert hasDerivAt_frickeCompletedL_of_L_eq_zero f N hk
    (by simp [Gammaℂ_one, Real.pi_ne_zero]) hL using 1
  rw [Complex.natCast_cpow_one_half, Gammaℂ_one]
  ring

/-- **The completed L-function at a central zero `s = 1`**, as a value of `deriv`: if
`L(1, f) = 0`, then `Λ_N'(1, f) = √N L'(1, f) / (2π)`. -/
theorem deriv_frickeCompletedL_one_of_L_eq_zero (f : CuspForm Γ k) (N : ℕ+) (hk : 0 < k)
    (hL : ModularForm.L hk f 1 = 0) :
    deriv (frickeCompletedL f N) 1 =
      Real.sqrt (N : ℕ) * deriv (ModularForm.L hk f) 1 / (2 * Real.pi) :=
  (hasDerivAt_frickeCompletedL_one_of_L_eq_zero f N hk hL).deriv

end CuspForm
