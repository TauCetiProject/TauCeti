/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Height.NumberField
public import TauCeti.Dynamics.RationalMap.CanonicalHeight

/-!
# Checks for the relative canonical height of a rational map

* Over `ℚ`, the canonical height of `z ↦ z²` at `[x : 1]` is the height of `x`
  (`TauCeti.Examples.RationalMap.relCanonicalHeight_ofPolynomial_X_sq_mk`), and at `[2 : 1]` it
  is `log 2` (`TauCeti.Examples.RationalMap.relCanonicalHeight_ofPolynomial_X_sq_mk_two`).
* The polynomial map `z ↦ z² - 2` has canonical height `0` at `∞`, a fixed point
  (`TauCeti.Examples.RationalMap.relCanonicalHeight_ofPolynomial_X_sq_sub_two_infty`).
-/

open Polynomial
open scoped LinearAlgebra.Projectivization

public section

namespace TauCeti.Examples.RationalMap

open TauCeti.RationalMap

/-- Over `ℚ`, the canonical height of `z ↦ z²` at `[x : 1]` is the height of `x`. -/
theorem relCanonicalHeight_ofPolynomial_X_sq_mk (x : ℚ) :
    (ofPolynomial (X ^ 2 : ℚ[X])).relCanonicalHeight (Projectivization.mk ℚ ![x, 1] (by simp)) =
      Height.logHeight₁ x := by
  rw [relCanonicalHeight_ofPolynomial_X_pow, Projectivization.logHeight_mk,
    Height.logHeight₁_eq_logHeight]

/-- Over `ℚ`, the canonical height of `z ↦ z²` at `[2 : 1]` is `log 2`. -/
theorem relCanonicalHeight_ofPolynomial_X_sq_mk_two :
    (ofPolynomial (X ^ 2 : ℚ[X])).relCanonicalHeight (Projectivization.mk ℚ ![2, 1] (by simp)) =
      Real.log 2 := by
  rw [relCanonicalHeight_ofPolynomial_X_sq_mk]
  exact_mod_cast Rat.logHeight₁_natCast 2

/-- The polynomial map `z ↦ z² - 2` over `ℚ` has canonical height `0` at its fixed point `∞`. -/
theorem relCanonicalHeight_ofPolynomial_X_sq_sub_two_infty :
    (ofPolynomial (X ^ 2 - C 2 : ℚ[X])).relCanonicalHeight
      (Projectivization.mk ℚ ![1, 0] (by simp)) = 0 :=
  relCanonicalHeight_ofPolynomial_mk_one_zero (by rw [natDegree_X_pow_sub_C])

end TauCeti.Examples.RationalMap
