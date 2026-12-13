/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.JacobiSum.Basic
public import TauCeti.NumberTheory.DirichletCharacter.GaussSum
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.JacobiSum.Basic

/-!
# Jacobi sums of Dirichlet characters

For Dirichlet characters `χ` and `ψ` modulo `N`, Mathlib's `jacobiSum χ ψ` is
`J(χ, ψ) = ∑_r χ(r) ψ(1 - r)`. Over a finite field, Mathlib relates it to Gauss sums by
`g(χ ψ) J(χ, ψ) = g(χ) g(ψ)` when `χ ψ ≠ 1` (`jacobiSum_mul_nontrivial`), and by
`J(χ, ψ) = g(χ) g(ψ) / g(χ ψ)` when also the additive character is primitive and `#F` is nonzero
in the values (`jacobiSum_eq_gaussSum_mul_gaussSum_div_gaussSum`). This file proves the same two
relations modulo every positive `N` when `χ ψ` is primitive.

The product of the Gauss sums is `∑_t e(t) ∑_x χ(x) ψ(t - x)`. At a unit `t`, the inner sum is
`(χ ψ)(t) J(χ, ψ)` (`MulChar.sum_mul_apply_sub_eq_mul_jacobiSum`). At a nonunit `t`, the inner
sum vanishes because `χ ψ` is primitive
(`DirichletCharacter.sum_mul_apply_sub_eq_zero_of_isPrimitive`).
The relation needs the primitivity: for `N = 9`, complex-valued characters, a primitive `χ` of
order `6`, `ψ = χ⁻¹` and the additive character `e(t) = exp(2πit/9)`, the sum `J(χ, χ⁻¹)` is `0`,
but `g(χ) g(χ⁻¹) = -9`.

## Main results

* `DirichletCharacter.gaussSum_mul_jacobiSum_of_isPrimitive`: if `χ ψ` is primitive, then
  `g(χ ψ) J(χ, ψ) = g(χ) g(ψ)` for every additive character, with values in a commutative ring
  without zero divisors.
* `DirichletCharacter.jacobiSum_eq_gaussSum_div_of_isPrimitive`: if `χ ψ` is primitive, then
  `J(χ, ψ) = g(χ) g(ψ) / g(χ ψ)` for a primitive additive character, with values in a field.
-/

public section

open Finset

namespace DirichletCharacter

variable {N : ℕ} [NeZero N]

/-- **The Gauss–Jacobi relation modulo `N`**: if `χ ψ` is primitive, then
`g(χ ψ) J(χ, ψ) = g(χ) g(ψ)` for every additive character `e` of `ZMod N`. The values lie in a
commutative ring without zero divisors. -/
theorem gaussSum_mul_jacobiSum_of_isPrimitive {R : Type*} [CommRing R] [NoZeroDivisors R]
    {χ ψ : DirichletCharacter R N} (h : (χ * ψ).IsPrimitive) (e : AddChar (ZMod N) R) :
    gaussSum (χ * ψ) e * jacobiSum χ ψ = gaussSum χ e * gaussSum ψ e := by
  rw [gaussSum_mul, gaussSum, sum_mul]
  refine sum_congr rfl fun t _ ↦ ?_
  by_cases ht : IsUnit t
  · -- At a unit `t`, the inner sum is `(χ ψ)(t) J(χ, ψ)`.
    obtain ⟨v, rfl⟩ := ht
    rw [← sum_mul, MulChar.sum_mul_apply_sub_eq_mul_jacobiSum]
    ring
  · rw [MulChar.map_nonunit _ ht, zero_mul, zero_mul, ← sum_mul,
      sum_mul_apply_sub_eq_zero_of_isPrimitive h ht, zero_mul]

/-- **The Gauss–Jacobi relation modulo `N`**: if `χ ψ` is primitive, then
`J(χ, ψ) = g(χ) g(ψ) / g(χ ψ)` for every primitive additive character `e` of `ZMod N`. The values
lie in a field. -/
theorem jacobiSum_eq_gaussSum_div_of_isPrimitive {F : Type*} [Field F]
    {χ ψ : DirichletCharacter F N} (h : (χ * ψ).IsPrimitive) {e : AddChar (ZMod N) F}
    (he : e.IsPrimitive) :
    jacobiSum χ ψ = gaussSum χ e * gaussSum ψ e / gaussSum (χ * ψ) e := by
  rw [eq_div_iff (gaussSum_ne_zero_of_isPrimitive h he), mul_comm]
  exact gaussSum_mul_jacobiSum_of_isPrimitive h e

end DirichletCharacter
