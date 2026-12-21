/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import TauCeti.Dynamics.RationalMap.Action

/-!
# Checks for the action of rational maps on the projective line

* `z ↦ z²` sends `[2 : 1]` to `[4 : 1]` in `ℙ¹(ℚ)`
  (`TauCeti.Examples.RationalMap.toEnd_ofPolynomial_X_sq_mk_two`).
* `z ↦ z²` fixes `∞ = [1 : 0]`
  (`TauCeti.Examples.RationalMap.toEnd_ofPolynomial_X_sq_mk_one_zero`).
* Its second iterate sends `[2 : 1]` to `[16 : 1]`, as the action of the square of the map
  (`TauCeti.Examples.RationalMap.toEnd_ofPolynomial_X_sq_iterate_two`).
* Over `𝔽_p`, `z ↦ zᵖ` acts on `ℙ¹(𝔽_p)` as the identity although it is not the identity map
  (`TauCeti.Examples.RationalMap.toEnd_ofPolynomial_X_pow_p`).
-/

open Polynomial
open scoped LinearAlgebra.Projectivization

public section

namespace TauCeti.Examples.RationalMap

open TauCeti.RationalMap

/-- `z ↦ z²` sends `[2 : 1]` to `[4 : 1]` in `ℙ¹(ℚ)`. -/
theorem toEnd_ofPolynomial_X_sq_mk_two :
    toEnd (ofPolynomial (X ^ 2 : ℚ[X])) (Projectivization.mk ℚ ![2, 1] (by simp)) =
      Projectivization.mk ℚ ![4, 1] (by simp) := by
  rw [toEnd_ofPolynomial_mk]
  norm_num

/-- `z ↦ z²` fixes `∞ = [1 : 0]`. -/
theorem toEnd_ofPolynomial_X_sq_mk_one_zero {K : Type*} [Field K] :
    toEnd (ofPolynomial (X ^ 2 : K[X])) (Projectivization.mk K ![1, 0] (by simp)) =
      Projectivization.mk K ![1, 0] (by simp) :=
  toEnd_ofPolynomial_mk_one_zero (by simp)

/-- The second iterate of `z ↦ z²` on `ℙ¹(ℚ)` is the action of the square of the map, and sends
`[2 : 1]` to `[16 : 1]`. -/
theorem toEnd_ofPolynomial_X_sq_iterate_two :
    (toEnd (ofPolynomial (X ^ 2 : ℚ[X])))^[2] (Projectivization.mk ℚ ![2, 1] (by simp)) =
      Projectivization.mk ℚ ![16, 1] (by simp) := by
  rw [← toEnd_pow, pow_two, toEnd_mul_apply, toEnd_ofPolynomial_mk, toEnd_ofPolynomial_mk]
  norm_num

/-- Over `𝔽_p`, `z ↦ zᵖ` acts on `ℙ¹(𝔽_p)` as the identity map does, but it is not the identity
map: the action on `ℙ¹(K)` does not determine a rational map over a finite field. -/
theorem toEnd_ofPolynomial_X_pow_p (p : ℕ) [Fact p.Prime] :
    toEnd (ofPolynomial (X ^ p : (ZMod p)[X])) = toEnd 1 ∧
      ofPolynomial (X ^ p : (ZMod p)[X]) ≠ 1 := by
  refine ⟨?_, fun h ↦ (Fact.out : p.Prime).one_lt.ne' ?_⟩
  · rw [map_one, ← toEnd_ofPolynomial_X_pow_card, ZMod.card]
  · simpa using congrArg RationalMap.degree h

end TauCeti.Examples.RationalMap
