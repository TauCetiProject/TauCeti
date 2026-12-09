/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import TauCeti.NumberTheory.GaussSum.Canonical
import Mathlib.NumberTheory.JacobiSum.Basic
import TauCeti.NumberTheory.JacobiSum.QuadraticChar
import TauCeti.NumberTheory.LegendreSymbol.AddCharacter
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# The Hasse–Davenport duplication formula

Let `F` be a finite field of odd characteristic with quadratic character `η`, let `ψ` be an
additive character of `F` and let `χ` be any multiplicative character of `F`, with values in an
integral domain. Write `g(θ) = g(θ, ψ)` for the Gauss sum. The case `m = 2` of the
Hasse–Davenport product formula is the duplication formula
`g(χ²) g(η) = χ(2)² g(χ) g(χη)`. Against the canonical additive character `ψ_F` of `F`, with
complex values, it reads `g(χ) g(χη) = χ(4)⁻¹ g(χ²) g(η)`.

The proof is elementary. For `χ² ≠ 1`, Mathlib's `jacobiSum_mul_nontrivial` gives
`g(χ²) J(χ, χ) = g(χ)²` and `g(χη) J(χ, η) = g(χ) g(η)`, and
`TauCeti.apply_four_mul_jacobiSum_self` gives `χ(4) J(χ, χ) = J(χ, η)`. These combine to the
formula multiplied by `g(χ)`, which is nonzero when `ψ` is nontrivial; for trivial `ψ` both sides
vanish. For `χ² = 1` the character `χ` is `1` or `η`
(`MulChar.isQuadratic_iff_eq_one_or_eq_quadraticChar`), and both sides are `g(1) g(η)`.

## Main results

* `TauCeti.hasseDavenport_two`: `g(χ², ψ) g(η, ψ) = χ(2)² g(χ, ψ) g(χη, ψ)` for every additive
  character `ψ` and every multiplicative character `χ`.
* `MulChar.gauss_mul_gauss_mul_quadraticChar`: `g(χ) g(χη) = χ(4)⁻¹ g(χ²) g(η)` for the canonical
  Gauss sums.

## References

K. Conrad, *Gauss and Jacobi sums on finite fields and Z/mZ*, Appendix (A.6), p. 19, states the
product formula; the proof here is the elementary one through Jacobi sums.
-/

public section

namespace TauCeti

variable {F R : Type*} [Field F] [Fintype F] [DecidableEq F] [CommRing R] [IsDomain R]

/-- **The Hasse–Davenport duplication formula**: in a finite field of odd characteristic, with
`η` the quadratic character, `g(χ², ψ) g(η, ψ) = χ(2)² g(χ, ψ) g(χη, ψ)` for every additive
character `ψ` and every multiplicative character `χ`, with values in an integral domain. When
`2 ≠ 0` in the domain, `η` has exact order `2`, and this is the case `n = 2`, `λ = η` of the
product relation `g(χⁿ) ∏_{j=1}^{n-1} g(λʲ) = χ(n)ⁿ ∏_{j=0}^{n-1} g(χλʲ)`. -/
theorem hasseDavenport_two (hF : ringChar F ≠ 2) (ψ : AddChar F R) (χ : MulChar F R) :
    gaussSum (χ ^ 2) ψ * gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom R)) ψ =
      χ 2 ^ 2 * (gaussSum χ ψ *
        gaussSum (χ * (quadraticChar F).ringHomComp (Int.castRingHom R)) ψ) := by
  set η := (quadraticChar F).ringHomComp (Int.castRingHom R) with hηdef
  have hη : η.IsQuadratic := (quadraticChar_isQuadratic F).comp _
  by_cases h2 : χ ^ 2 = 1
  · -- `χ` is `1` or `η`, and `χ(2)² = χ²(2) = 1`.
    have hχ2 : χ 2 ^ 2 = 1 := by
      rw [← MulChar.pow_apply' χ two_ne_zero, h2, MulChar.one_apply (Ring.two_ne_zero hF).isUnit]
    rw [hχ2, one_mul, h2]
    rcases (χ.isQuadratic_iff_eq_one_or_eq_quadraticChar).mp
      (MulChar.isQuadratic_iff_sq_eq_one.mpr h2) with h | h
    · rw [h, one_mul]
    · rw [h, ← hηdef, ← sq, hη.sq_eq_one, mul_comm]
  have hχχ : χ * χ ≠ 1 := by rwa [← sq]
  have hχη : χ * η ≠ 1 := fun h ↦ h2 (by
    rw [mul_eq_one_iff_eq_inv.mp h, inv_pow, hη.sq_eq_one, inv_one])
  have hχ : χ ≠ 1 := fun h ↦ h2 (by rw [h, one_pow])
  rcases eq_or_ne ψ 1 with rfl | hψ
  · rw [gaussSum_one_right hχ, gaussSum_one_right (by rwa [sq])]
    ring
  have e1 := jacobiSum_mul_nontrivial hχχ ψ
  have e2 := jacobiSum_mul_nontrivial hχη ψ
  have e3 := apply_four_mul_jacobiSum_self hF hχ
  rw [← hηdef] at e3
  have hg := gaussSum_ne_zero (AddChar.natCast_card_ne_zero_of_ne_one hψ) χ
    (AddChar.IsPrimitive.of_ne_one hψ)
  refine mul_left_cancel₀ hg ?_
  rw [← map_pow, sq, show (2 : F) ^ 2 = 4 by norm_num]
  linear_combination (-gaussSum (χ * χ) ψ) * e2 - gaussSum (χ * χ) ψ * gaussSum (χ * η) ψ * e3
    + gaussSum (χ * η) ψ * χ 4 * e1

end TauCeti

namespace MulChar

open TauCeti.FiniteField

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **The Hasse–Davenport duplication formula for the canonical Gauss sums**: in a finite field of
odd characteristic, with `η` the complex quadratic character, `g(χ) g(χη) = χ(4)⁻¹ g(χ²) g(η)` for
every complex multiplicative character `χ`, including those with `χ² = 1`. -/
theorem gauss_mul_gauss_mul_quadraticChar (hF : ringChar F ≠ 2) (χ : MulChar F ℂ) :
    χ.gauss * (χ * (quadraticChar F).ringHomComp (Int.castRingHom ℂ)).gauss =
      (χ 4)⁻¹ * ((χ ^ 2).gauss * ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)).gauss) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : χ 4 ≠ 0 :=
    ((IsUnit.mk0 (4 : F) (by simpa [show (4 : F) = 2 * 2 by norm_num] using h2)).map χ).ne_zero
  rw [eq_inv_mul_iff_mul_eq₀ h4, gauss_def, gauss_def, gauss_def, gauss_def,
    TauCeti.hasseDavenport_two hF, ← map_pow]
  norm_num

end MulChar
