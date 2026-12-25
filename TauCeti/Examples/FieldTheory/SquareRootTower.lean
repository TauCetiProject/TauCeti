/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.FieldTheory.IntermediateField.SquareRootTower.Galois

/-!
# Checks: towers of square roots over `ℚ`

A cube root of two lies in no field obtained from `ℚ` by successively adjoining square roots, so the
cube cannot be duplicated with ruler and compass. The root of unity `e ^ (2πi/17)` lies in such a
field and `e ^ (2πi/7)` does not, as for the regular polygons with `17` and `7` sides.
-/

open Polynomial

namespace TauCeti.Examples.SquareRootTower

/-- A cube root of two has degree three over `ℚ`, so it lies in no tower of square roots. -/
example {z : ℂ} (hz : z ^ 3 = 2) :
    ¬ ∃ F : IntermediateField ℚ ℂ, F.IsSquareRootTower ∧ z ∈ F := by
  rintro ⟨F, hF, hzF⟩
  have hirr : Irreducible (X ^ 3 - C 2 : ℚ[X]) := by
    refine irreducible_X_pow_sub_C_of_prime Nat.prime_three fun b hb ↦ ?_
    have h := congrArg (padicValRat 2) hb
    have h2 : padicValRat 2 2 = 1 := by exact_mod_cast padicValRat.self (p := 2) one_lt_two
    rw [padicValRat.pow, h2] at h
    omega
  obtain ⟨k, hk⟩ := hF.exists_natDegree_minpoly_eq_two_pow hzF
  rw [← minpoly.eq_of_irreducible_of_monic hirr (by simp [hz])
    (monic_X_pow_sub_C _ three_ne_zero), natDegree_X_pow_sub_C] at hk
  obtain _ | k := k <;> omega

/-- The vertices of the regular `17`-gon are reached by successive square roots. -/
example : ∃ F : IntermediateField ℚ ℂ, F.IsSquareRootTower ∧
    Complex.exp (2 * Real.pi * Complex.I / (17 : ℕ)) ∈ F :=
  ((Complex.isPrimitiveRoot_exp 17 (by norm_num)).exists_isSquareRootTower_mem_iff
    (cyclotomic.irreducible_rat (by norm_num))).2 ⟨4, by decide⟩

/-- The vertices of the regular heptagon are not reached by successive square roots. -/
example : ¬ ∃ F : IntermediateField ℚ ℂ, F.IsSquareRootTower ∧
    Complex.exp (2 * Real.pi * Complex.I / (7 : ℕ)) ∈ F := by
  rw [(Complex.isPrimitiveRoot_exp 7 (by norm_num)).exists_isSquareRootTower_mem_iff
    (cyclotomic.irreducible_rat (by norm_num)), show Nat.totient 7 = 6 by decide]
  rintro ⟨_ | _ | k, hk⟩ <;> omega

end TauCeti.Examples.SquareRootTower
