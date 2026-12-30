/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Field.Basic
import TauCeti.FieldTheory.Finite.Irreducible

/-!
# Quadratic roots in degree-two field extensions

Over a finite field `F`, every non-unit polynomial of degree at most `2` has a root in every finite
field extension `E/F` of even degree (`Polynomial.exists_aeval_eq_zero_of_degree_le_two`). In
particular, every monic quadratic `X² - t X + d` has a root in every such extension
(`TauCeti.exists_mul_self_eq_of_two_dvd_finrank`), and hence in every quadratic extension
(`TauCeti.exists_mul_self_eq_of_finite`).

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

namespace Polynomial

/-- Over a finite field `F`, every non-unit polynomial of degree at most `2` has a root in every
finite field extension `E` of even degree. Finiteness of `F` follows from that of `E`. -/
theorem exists_aeval_eq_zero_of_degree_le_two {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] (p : F[X]) (hp0 : p.degree ≠ 0) (hp2 : p.degree ≤ 2)
    (hE : 2 ∣ Module.finrank F E) :
    ∃ x : E, aeval x p = 0 := by
  rcases eq_or_ne p 0 with rfl | hp
  · exact ⟨0, map_zero _⟩
  by_cases hroot : ∃ a : F, p.IsRoot a
  · obtain ⟨a, ha⟩ := hroot
    exact ⟨algebraMap F E a, by simp [ha.eq_zero]⟩
  push Not at hroot
  have h1 : 1 ≤ p.natDegree :=
    Nat.one_le_iff_ne_zero.2 fun h ↦ hp0 (by rw [degree_eq_natDegree hp, h, Nat.cast_zero])
  have h2 : p.natDegree ≤ 2 := natDegree_le_of_degree_le hp2
  have hirr : Irreducible p :=
    irreducible_of_degree_le_three_of_not_isRoot (Finset.mem_Icc.2 ⟨h1, by omega⟩) hroot
  exact hirr.exists_aeval_eq_zero_of_natDegree_dvd_finrank
    (by rcases (by omega : p.natDegree = 1 ∨ p.natDegree = 2) with h | h <;> simp [h, hE])

end Polynomial

namespace TauCeti

variable {F : Type*} [Field F]

/-- Over a finite field `F`, every monic quadratic has a root in every finite field extension `E`
of even degree. Finiteness of `F` follows from that of `E`. -/
theorem exists_mul_self_eq_of_two_dvd_finrank {E : Type*} [Field E] [Algebra F E] [Finite E]
    (hE : 2 ∣ Module.finrank F E) (t d : F) :
    ∃ x : E, x * x = algebraMap F E t * x - algebraMap F E d := by
  have hdeg : (X ^ 2 - C t * X + C d : F[X]).degree = 2 := by compute_degree!
  obtain ⟨x, hx⟩ :=
    (X ^ 2 - C t * X + C d : F[X]).exists_aeval_eq_zero_of_degree_le_two
      (by rw [hdeg]; decide) hdeg.le hE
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
