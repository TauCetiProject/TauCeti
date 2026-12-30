/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.GroupTheory.SpecificGroups.Cyclic.Basic
public import TauCeti.NumberTheory.NumberField.Cyclotomic.Exceptional
public import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace
public import TauCeti.NumberTheory.NumberField.Quadratic.Model
import TauCeti.NumberTheory.Cyclotomic.Irreducible
import TauCeti.NumberTheory.Cyclotomic.RootsOfUnity
import TauCeti.RingTheory.RootsOfUnity.Eighth

/-!
# Checks for exceptional fields

* `ℚ` is exceptional, but `ℚ(i)` is not: exceptionality does not pass to extensions.
* `ℚ(√-7)` is totally imaginary and exceptional, so exceptionality is not the existence of a real
  place.
* `ℚ(√-2)` is totally imaginary, does not contain `i`, and is not exceptional, so exceptionality is
  not the absence of `i`.
* A field of positive characteristic is not exceptional, and neither is `ℝ`, although complex
  conjugation inverts all its roots of unity: the real-place criterion needs a number field.

Weibel's *K-book* (Chapter VI, the remarks following Proposition 2.3) counts `ℝ` among the
exceptional fields; under the definition, which asks for noncyclic Galois groups
`Gal(F(μ_{2^ν}) / F)` at large `ν`, it is not, as these groups have at most two elements.
-/

public section

open NumberField

namespace TauCeti.Examples.CyclotomicExceptional

example : IsExceptional ℚ := .rat

example : ¬ IsExceptional (CyclotomicField 4 ℚ) := by
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  exact IsExceptional.not_of_sqrt_neg_one_mem (IsCyclotomicExtension.isSquare_neg_one ℚ _)

section SqrtNegSeven

/-- `-7` is not a square, so `QuadraticAlgebra ℚ (-7) 0` is the number field `ℚ(√-7)`. -/
local instance factNotIsSquareNegSeven : Fact (¬ IsSquare (-7 : ℤ)) :=
  ⟨not_isSquare_of_neg (by norm_num)⟩

example : IsTotallyComplex (QuadraticAlgebra ℚ ((-7 : ℤ) : ℚ) 0) :=
  QuadraticAlgebra.isTotallyComplex_iff.2 (by norm_num)

example : IsExceptional (QuadraticAlgebra ℚ ((-7 : ℤ) : ℚ) 0) := by
  refine IsExceptional.of_odd_discr ?_
  rw [QuadraticAlgebra.discr_eq_of_mod_four_eq_one
    (Int.prime_iff_natAbs_prime.2 (by exact Nat.prime_seven)).squarefree (by decide)]
  decide

end SqrtNegSeven

section SqrtNegTwo

/-- `-2` is not a square, so `QuadraticAlgebra ℚ (-2) 0` is the number field `ℚ(√-2)`. -/
local instance factNotIsSquareNegTwo : Fact (¬ IsSquare (-2 : ℚ)) :=
  ⟨not_isSquare_of_neg (by norm_num)⟩

example : IsTotallyComplex (QuadraticAlgebra ℚ (-2) 0) :=
  QuadraticAlgebra.isTotallyComplex_iff.2 (by norm_num)

/-- The element `√-2` of `ℚ(√-2)` is a square root of `-2`. -/
theorem isSquare_neg_two : IsSquare (-2 : QuadraticAlgebra ℚ (-2) 0) :=
  ⟨QuadraticAlgebra.omega, by rw [QuadraticAlgebra.omega_mul_omega_eq_algebraMap]; simp⟩

/-- The field `ℚ(√-2)` contains no square root of `-1`: it would give a primitive eighth root of
unity, of degree `4` over `ℚ`. -/
theorem not_isSquare_neg_one_sqrtNegTwo : ¬ IsSquare (-1 : QuadraticAlgebra ℚ (-2) 0) := fun h ↦ by
  obtain ⟨x, hx⟩ := h.exists_sq
  obtain ⟨s, hs⟩ := isSquare_neg_two.exists_sq
  have hζ := isPrimitiveRoot_one_add_div_of_sq_eq_neg_one_of_sq_eq_neg_two hx.symm hs.symm
  have h := hζ.lcm_totient_le_finrank_rat hζ
  rw [QuadraticAlgebra.finrank_eq_two] at h
  exact absurd h (by decide)

example : ¬ IsExceptional (QuadraticAlgebra ℚ (-2) 0) :=
  IsExceptional.not_of_sqrt_neg_two_mem isSquare_neg_two

end SqrtNegTwo

example : ¬ IsExceptional (ZMod 3) := IsExceptional.not_of_charP 3 three_ne_zero

/-- The cyclotomic extensions of `ℝ` embed in `ℂ`, so their Galois groups have at most two elements
and are cyclic. -/
example : ¬ IsExceptional ℝ := by
  intro h
  obtain ⟨ν, hν⟩ := h.eventually_not_isCyclic.exists
  have := IsCyclotomicExtension.isGalois {2 ^ ν} ℝ (CyclotomicField (2 ^ ν) ℝ)
  have := IsCyclotomicExtension.finiteDimensional {2 ^ ν} ℝ (CyclotomicField (2 ^ ν) ℝ)
  refine hν (isCyclic_of_natCard_le_two ?_)
  rw [IsGalois.card_aut_eq_finrank]
  exact (LinearMap.finrank_le_finrank_of_injective (f := (IsAlgClosed.lift :
    CyclotomicField (2 ^ ν) ℝ →ₐ[ℝ] ℂ).toLinearMap) (RingHom.injective _)).trans
    Complex.finrank_real_complex.le

end TauCeti.Examples.CyclotomicExceptional
