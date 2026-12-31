/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Field.Basic
import TauCeti.FieldTheory.Finite.Irreducible

/-!
# Roots of quadratics in even-degree extensions of finite fields

Over a finite field `F`, every monic quadratic `X² - t X + d` has a root in every finite field
extension `E/F` of even degree (`TauCeti.exists_mul_self_eq_of_two_dvd_finrank`), and hence in every
quadratic extension (`TauCeti.exists_mul_self_eq_of_finite`). This is the equational form of
`Polynomial.exists_aeval_eq_zero_of_degree_le_two_of_two_dvd_finrank`, which treats every non-unit
polynomial of degree at most `2`.

Applied to `X² - b X + a` with `a ≠ 0`, this writes every `b ∈ F` as `u + a / u` with `u ∈ E`
nonzero (`TauCeti.FiniteField.exists_add_div_eq`), the substitution behind the permutation criterion
for Dickson polynomials. That statement is adapted from the Dickson criterion of B. Braams,
`lean-POLY` (<https://github.com/bjbraams/lean-POLY>), file
`POLY/FiniteField/PermutationPolynomial.lean`.

These roots supply the elliptic conjugacy normal forms of `GL₂(F)`. Their trace and norm are
computed in `TauCeti.RingTheory.Norm.Quadratic`, where the formulas apply to arbitrary quadratic
algebras over a field.

## References

* C. Bonnafé, *Representations of `SL₂(𝔽_q)`* (2011), Chapter 1.
-/

public section

open Polynomial

namespace TauCeti

variable {F : Type*} [Field F]

/-- Over a finite field `F`, every monic quadratic has a root in every finite field extension `E`
of even degree. Finiteness of `F` follows from that of `E`. -/
theorem exists_mul_self_eq_of_two_dvd_finrank {E : Type*} [Field E] [Algebra F E] [Finite E]
    (hE : 2 ∣ Module.finrank F E) (t d : F) :
    ∃ x : E, x * x = algebraMap F E t * x - algebraMap F E d := by
  have hq := isMonicOfDegree_sub_add_two t d
  have hdeg := degree_eq_natDegree hq.ne_zero
  rw [hq.natDegree_eq] at hdeg
  obtain ⟨x, hx⟩ :=
    exists_aeval_eq_zero_of_degree_le_two_of_two_dvd_finrank (by simp [hdeg]) hdeg.le hE
  simp only [map_add, map_sub, map_pow, map_mul, aeval_C, aeval_X] at hx
  exact ⟨x, by linear_combination hx⟩

/-- Over a finite field, every monic quadratic has a root in every degree-two field extension. -/
theorem exists_mul_self_eq_of_finite [Finite F] (E : Type*) [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] (t d : F) :
    ∃ x : E, x * x = algebraMap F E t * x - algebraMap F E d :=
  have : Finite E := Module.finite_of_finite F
  exists_mul_self_eq_of_two_dvd_finrank
    (Algebra.IsQuadraticExtension.finrank_eq_two F E).symm.dvd t d

/-- Over a finite field `F`, for a fixed nonzero `a ∈ F`, every `b ∈ F` has the form `u + a / u`
with `u` a nonzero element of a given finite field extension `E` of even degree. -/
theorem FiniteField.exists_add_div_eq {E : Type*} [Field E] [Algebra F E] [Finite E]
    (hE : 2 ∣ Module.finrank F E) {a : F} (ha : a ≠ 0) (b : F) :
    ∃ u : E, u ≠ 0 ∧ u + algebraMap F E a / u = algebraMap F E b := by
  obtain ⟨u, hu⟩ := exists_mul_self_eq_of_two_dvd_finrank hE b a
  have ha' : algebraMap F E a ≠ 0 := by simpa using ha
  exact ⟨u, ((sq_sub_mul_add_eq_zero_iff ha').1 (by linear_combination hu)).imp_right Eq.symm⟩

end TauCeti
