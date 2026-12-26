/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

-- Proof-only: construct a quadratic extension with a root and embed it into the supplied one.
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
-- Proof-only: clear denominators in a `ℚ`-linear relation among `1, x, x²`.
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Localization.Module

/-!
# Quadratic roots in degree-two field extensions

Over a finite field `F`, every quadratic `X² - t X + d` has a root in every finite field extension
`E/F` of even degree (`TauCeti.exists_mul_self_eq_of_two_dvd_finrank`), in particular in every
quadratic one (`TauCeti.exists_mul_self_eq_of_finite`). A root already in `F` maps into `E`.
Otherwise the quadratic is irreducible, so `AdjoinRoot` is a degree-two extension and embeds
into `E` by `FiniteField.nonempty_algHom_of_finrank_dvd`.

Applied to `X² - b X + a` with `a ≠ 0`, this writes every `b ∈ F` as `u + a / u` with `u ∈ E`
nonzero (`TauCeti.FiniteField.exists_add_div_eq`), the substitution behind the permutation criterion
for Dickson polynomials. That statement is adapted from the Dickson criterion of B. Braams,
`lean-POLY` (<https://github.com/bjbraams/lean-POLY>), file
`POLY/FiniteField/PermutationPolynomial.lean`.

These roots supply the elliptic conjugacy normal forms of `GL₂(F)`. Their trace and norm are
computed in `TauCeti.RingTheory.Norm.Quadratic`, where the formulas apply to arbitrary quadratic
algebras over a field.

In a field `K` of degree at most two over `ℚ`, every element is a root of a quadratic polynomial
with integer coefficients and nonzero leading coefficient (`TauCeti.exists_int_quadratic_eq_zero`):
the three elements `1, x, x²` are linearly dependent. This makes the Hirzebruch–Jung streams of
reduced elements of degree-two fields purely periodic.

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
  classical
  by_cases hroot : ∃ a : F, a * a = t * a - d
  · obtain ⟨a, ha⟩ := hroot
    exact ⟨algebraMap F E a, by simpa only [map_mul, map_sub] using congrArg (algebraMap F E) ha⟩
  push Not at hroot
  have key : ∃ y : E, (Polynomial.aeval y) (X ^ 2 - C t * X + C d : F[X]) = 0 := by
    set p : F[X] := X ^ 2 - C t * X + C d with hpdef
    have hdeg : p.natDegree = 2 := by rw [hpdef]; compute_degree!
    have hmonic : p.Monic := by rw [hpdef]; monicity!
    have hirr : Irreducible p := by
      refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by simp [hdeg]) fun a ha => ?_
      refine hroot a ?_
      rw [Polynomial.IsRoot, hpdef] at ha
      simp only [eval_add, eval_sub, eval_pow, eval_mul, eval_C, eval_X] at ha
      linear_combination ha
    have : Fact (Irreducible p) := ⟨hirr⟩
    have hfr : Module.finrank F (AdjoinRoot p) = 2 := by
      rw [PowerBasis.finrank (AdjoinRoot.powerBasis hmonic.ne_zero), AdjoinRoot.powerBasis_dim,
        hdeg]
    obtain ⟨e⟩ := FiniteField.nonempty_algHom_of_finrank_dvd
      (F := F) (K := AdjoinRoot p) (L := E)
      (by rwa [hfr])
    refine ⟨e (AdjoinRoot.root p), ?_⟩
    rw [Polynomial.aeval_algHom_apply e, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
  obtain ⟨y, hy⟩ := key
  simp only [map_add, map_sub, map_pow, map_mul, aeval_C, aeval_X] at hy
  exact ⟨y, by linear_combination hy⟩

/-- Over a finite field, every monic quadratic has a root in every degree-two field extension. -/
theorem exists_mul_self_eq_of_finite [Finite F] (E : Type*) [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] (t d : F) :
    ∃ x : E, x * x = algebraMap F E t * x - algebraMap F E d :=
  have : Finite E := Module.finite_of_finite F
  exists_mul_self_eq_of_two_dvd_finrank
    (Algebra.IsQuadraticExtension.finrank_eq_two F E).symm.dvd t d

/-- Over a finite field `F`, for a fixed nonzero `a ∈ F`, every `b ∈ F` has the form `u + a / u`
with `u` a nonzero element of a given finite field extension `E` of even degree: take `u` a root
of `X ^ 2 - b X + a`. -/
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

/-- In a field of degree at most two over `ℚ`, every element `x` is a root of an integral quadratic
polynomial with nonzero leading coefficient. -/
theorem exists_int_quadratic_eq_zero {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]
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
  · -- Otherwise `x` is a root of the linear polynomial `g 1 X + g 0`, and of `X (g 1 X + g 0)`.
    have h₁ : g 1 ≠ 0 := by
      intro h₁
      fin_cases i <;> simp_all
    refine ⟨g 1, g 0, 0, h₁, ?_⟩
    simp only [h₂, Int.cast_zero, zero_mul, add_zero] at hg
    linear_combination x * hg
  · exact ⟨g 2, g 1, g 0, h₂, by linear_combination hg⟩

end TauCeti
