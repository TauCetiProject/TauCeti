/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.LFunction.Completed.Basic
public import TauCeti.NumberTheory.DirichletCharacter.Conductor
import TauCeti.NumberTheory.DirichletCharacter.Basic

/-!
# The functional equation of an imprimitive Dirichlet L-function

Let `χ` be a Dirichlet character modulo `N`, induced from the primitive character `χ₀` of
conductor `c`. Mathlib's functional equation
`DirichletCharacter.IsPrimitive.completedLFunction_one_sub` concerns `χ₀`. The L-functions of
`χ` and of `χ₀` differ by the Euler factors at the primes dividing `N`
(`DirichletCharacter.LFunction_changeLevel`), and so do those of `χ⁻¹` and `χ₀⁻¹`.
Moving all of these factors to finite products gives, on `Re s < 1`,

`L(s, χ) ∏_{p ∣ N} (1 - χ₀⁻¹(p) p^(s-1))`
`  = ε(χ₀) c^(1/2 - s) (γ_{χ⁻¹}(1 - s) / γ_χ(s)) L(1 - s, χ⁻¹) ∏_{p ∣ N} (1 - χ₀(p) p^(-s))`,

with `ε(χ₀)` the root number and `γ_χ` the archimedean factor, which depends only on the parity
of `χ`. Both L-functions in it are those of characters modulo `N`, so on the right the
L-function of `χ⁻¹` is given by its Euler product over the primes not dividing `N` when
`Re s < 0`. The statement holds for the principal character too, when `χ₀` is the character
modulo `1` and the equation is that of `riemannZeta`, except at `s = 0`. There the completed zeta
function has a pole, and in the uncompleted equation the archimedean factor `γ_χ(0) = Gammaℝ 0`
takes Mathlib's total value `0`, so the right side is `0` while `ζ(0) = -1/2`. At the trivial
zeros both sides vanish, since Mathlib's `Gammaℝ` is `0` at its poles.

## Main results

* `DirichletCharacter.LFunction_mul_prod_eq_rootNumber_mul_cpow_mul`: the functional equation
  above, for every Dirichlet character, on `Re s < 1`.

## References

* H. Davenport, *Multiplicative Number Theory*, 3rd ed., GTM 74, Chapter 9, for the functional
  equation of a primitive character.
-/

public section

open Complex

namespace DirichletCharacter

variable {N : ℕ} [NeZero N]

/-- **The functional equation of an arbitrary Dirichlet L-function on `Re s < 1`.** Let `χ` be a
Dirichlet character modulo `N`, with primitive character `χ₀` of conductor `c` and root number
`ε(χ₀)`. Then

`L(s, χ) ∏_{p ∣ N} (1 - χ₀⁻¹(p) p^(s-1))`
`  = ε(χ₀) c^(1/2 - s) (γ_{χ⁻¹}(1 - s) / γ_χ(s)) L(1 - s, χ⁻¹) ∏_{p ∣ N} (1 - χ₀(p) p^(-s))`.

No primitivity of `χ` is assumed. For the principal character the point `s = 0` is excluded:
the completed L-function of its primitive character has a pole there, and the archimedean factor
`γ_χ(0) = Gammaℝ 0` in the displayed equation takes Mathlib's total value `0`. -/
theorem LFunction_mul_prod_eq_rootNumber_mul_cpow_mul (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : s.re < 1) (h₀ : s ≠ 0 ∨ χ ≠ 1) :
    χ.LFunction s * ∏ p ∈ N.primeFactors, (1 - χ.primitiveCharacter⁻¹ p * (p : ℂ) ^ (s - 1)) =
      χ.primitiveCharacter.rootNumber * (χ.conductor : ℂ) ^ ((1 : ℂ) / 2 - s) *
        (χ⁻¹.gammaFactor (1 - s) / χ.gammaFactor s) * χ⁻¹.LFunction (1 - s) *
        ∏ p ∈ N.primeFactors, (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s)) := by
  set ψ := χ.primitiveCharacter
  have hs₁ : s ≠ 1 := fun h ↦ by simp [h] at hs
  have hre : 0 < (1 - s).re := by simp only [sub_re, one_re]; linarith
  have h₁s₀ : 1 - s ≠ 0 := fun h ↦ by simp [h] at hre
  -- away from `s = 0`, or for a nonprincipal `χ`, neither `ψ` at `s` nor `ψ⁻¹` at `1 - s` is at
  -- a pole
  have hc : s ≠ 0 ∨ χ.conductor ≠ 1 :=
    h₀.imp_right fun hχ hc ↦ hχ (eq_one_iff_conductor_eq_one.mpr hc)
  have h₁ : ψ⁻¹ ≠ 1 ∨ 1 - s ≠ 1 := h₀.symm.imp
    (fun hχ hψ ↦ hχ (by
      rw [← changeLevel_primitiveCharacter χ, (inv_eq_one.mp hψ : χ.primitiveCharacter = 1),
        map_one]))
    fun hs₀ e ↦ hs₀ (by linear_combination -e)
  -- `ψ⁻¹` and `χ⁻¹` have the same parity, hence the same archimedean factor
  have hγ : ψ⁻¹.gammaFactor (1 - s) = χ⁻¹.gammaFactor (1 - s) := by
    apply congrFun (gammaFactor_eq_of_apply_neg_one_eq ?_)
    simp only [MulChar.inv_apply_eq_inv', ψ, primitiveCharacter_apply_neg_one]
  -- pass from `χ` and `χ⁻¹` to `ψ` and `ψ⁻¹`
  have hL : χ.LFunction s = ψ.LFunction s * ∏ p ∈ N.primeFactors, (1 - ψ p * (p : ℂ) ^ (-s)) := by
    conv_lhs => rw [← changeLevel_primitiveCharacter χ]
    exact LFunction_changeLevel _ ψ (.inr hs₁)
  have hL' : χ⁻¹.LFunction (1 - s) = ψ⁻¹.LFunction (1 - s) *
      ∏ p ∈ N.primeFactors, (1 - ψ⁻¹ p * (p : ℂ) ^ (s - 1)) := by
    conv_lhs => rw [← changeLevel_primitiveCharacter χ, ← map_inv]
    simpa only [neg_sub] using LFunction_changeLevel _ ψ⁻¹ h₁
  -- the functional equation of `ψ`
  have hfe := (primitiveCharacter_isPrimitive χ).completedLFunction_one_sub (1 - s)
  have hexp : (1 : ℂ) - s - 1 / 2 = 1 / 2 - s := by ring
  rw [sub_sub_cancel, hexp] at hfe
  have hinv : ψ⁻¹.completedLFunction (1 - s) =
      ψ⁻¹.gammaFactor (1 - s) * ψ⁻¹.LFunction (1 - s) := by
    rw [LFunction_eq_completed_div_gammaFactor ψ⁻¹ (1 - s) (.inl h₁s₀),
      mul_div_cancel₀ _ (ψ⁻¹.gammaFactor_ne_zero_of_re_pos hre)]
  rw [hL, hL', LFunction_eq_completed_div_gammaFactor ψ s hc, hfe, hinv, hγ,
    gammaFactor_primitiveCharacter]
  ring

end DirichletCharacter
