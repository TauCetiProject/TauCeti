/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Localization.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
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

In any ring `K` that is a `ℚ`-vector space of dimension at most two, every element is a root of a
quadratic polynomial with integer coefficients and nonzero leading coefficient
(`TauCeti.exists_int_quadratic_eq_zero`). This makes the Hirzebruch–Jung streams of reduced
elements of degree-two fields purely periodic.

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

section FiniteField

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
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact ha (by simpa using hu)
  refine ⟨u, hu0, ?_⟩
  field_simp
  linear_combination hu

end FiniteField

/-- In a ring that is a `ℚ`-vector space of dimension at most two, every element `x` is a root of
an integral quadratic polynomial with nonzero leading coefficient. -/
theorem exists_int_quadratic_eq_zero {K : Type*} [Ring K] [Module ℚ K] [Module.Finite ℚ K]
    (hK : Module.finrank ℚ K ≤ 2) (x : K) :
    ∃ A B C : ℤ, A ≠ 0 ∧ (A : K) * x ^ 2 + B * x + C = 0 := by
  -- The three elements `1, x, x²` are linearly dependent over `ℚ`, hence over `ℤ`.
  have hdep : ¬LinearIndependent ℤ ![(1 : K), x, x ^ 2] := by
    rw [LinearIndependent.iff_fractionRing ℤ ℚ]
    intro hli
    have := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hdep
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, zsmul_eq_mul, mul_one] at hg
  by_cases h₂ : g 2 = 0
  · simp only [h₂, Int.cast_zero, zero_mul, add_zero] at hg
    by_cases h₁ : g 1 = 0
    · simp only [h₁, Int.cast_zero, zero_mul, add_zero] at hg
      have hg0 : g 0 ≠ 0 := by
        fin_cases i <;> simp_all
      have h10 : (1 : K) = 0 :=
        (smul_eq_zero.1 (by rwa [Int.cast_smul_eq_zsmul ℚ, zsmul_eq_mul, mul_one])).resolve_left
          (Int.cast_ne_zero.2 hg0)
      have : Subsingleton K := subsingleton_of_zero_eq_one h10.symm
      exact ⟨1, 0, 0, one_ne_zero, Subsingleton.elim _ _⟩
    · -- Otherwise `x` is a root of the linear polynomial `g 1 X + g 0`, and of `(g 1 X + g 0) X`.
      refine ⟨g 1, g 0, 0, h₁, ?_⟩
      have hmul : ((g 0 : K) + g 1 * x) * x = 0 := by rw [hg, zero_mul]
      rw [add_mul, mul_assoc, ← sq, add_comm] at hmul
      simpa only [Int.cast_zero, add_zero] using hmul
  · exact ⟨g 2, g 1, g 0, h₂, by abel_nf at hg ⊢; exact hg⟩

end TauCeti
