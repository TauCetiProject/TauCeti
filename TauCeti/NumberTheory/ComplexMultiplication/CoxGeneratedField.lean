/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.ModularPolynomial.Kronecker
public import TauCeti.NumberTheory.ComplexMultiplication.FirstInclusion
public import TauCeti.NumberTheory.ComplexMultiplication.IdealClassReduction
public import TauCeti.Algebra.Polynomial.Bivariate.Basic

/-!
# Ideal class invariants in the embedded ring class field

## Provenance

Cox, Theorem 11.1(ii), equations (11.29)–(11.31). The proof follows Xiangmiao Yin's
[formalization](https://github.com/SmwYin/XYin/blob/4a4dad60387ca9cda6ce6cf258a42a3438fc7d6e/XYin/PhD/Cox/Theorem11_1/Main.lean#L97-L216).
-/

public section

open Polynomial NumberField Filter Module UpperHalfPlane
open scoped Polynomial.Bivariate
open TauCeti.ModularForm TauCeti.GlobalNumberFields

namespace TauCeti.ClassFieldTheory

private theorem diagonal_eval {A : Type*} [CommRing A] (z : A) (P : ℤ[X][Y]) :
    aeval z (P.eval X) = aevalAeval z z P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [eval_add, hp, hq]
  | monomial k a => simp [← C_mul_X_pow_eq_monomial, eval_map, aeval_def]

/-- Prime diagonal specialization, including its Frobenius reduction. -/
private theorem prime_diagonal_frobenius (p : ℕ) [Fact p.Prime] : ∃ D : ℤ[X],
    (∀ τ : ℍ, aeval (j τ) D = (cyclicIsogenyPolynomial p j τ).eval (j τ)) ∧
    (∀ (F : Type) [Field F] [CharP F p] (z : F), aeval z D = 0 → z ^ p = z) := by
  refine ⟨(modularPolynomial p).eval X, fun τ ↦ ?_, fun F _ _ z hz ↦ ?_⟩
  · rw [diagonal_eval, aevalAeval_eq_eval₂, AlgHom.toRingHom_eq_coe, ← eval_map,
      map_aeval_j_modularPolynomial]
  · exact (aevalAeval_self_modularPolynomial_eq_zero_iff p z).mp
      ((diagonal_eval z (modularPolynomial p)).symm.trans hz)

variable {K : IntermediateField ℚ ℂ} [NumberField K] [IsTotallyComplex K]
variable (O : NumberFieldOrder K) (hK : finrank ℚ K = 2)
variable (hσ : ¬ ComplexEmbedding.IsReal K.val.toRingHom)

/-- The first inclusion of Cox 11.1(ii) for every nonzero ideal of the quadratic order. -/
theorem generatedField_jInvariant_le_ringClassField (I : O.nonzeroFractionalIdeals)
    (e : ringClassField O →ₐ[K] ℂ) :
    generatedField K (O.jInvariant hK hσ I) ≤ (e.restrictScalars ℚ).fieldRange :=
  generatedField_jInvariant_le_ringClassField_of_prime_diagonal O hK hσ I e prime_diagonal_frobenius

/-- The field of an invertible ideal class is contained in every compatible image of the
ring class field. -/
theorem generatedField_picJInvariant_le_ringClassField (c : Pic O)
    (e : ringClassField O →ₐ[K] ℂ) :
    generatedField K (IdealClassMonoid.picJInvariant hK hσ c) ≤
      (e.restrictScalars ℚ).fieldRange := by
  obtain ⟨I, rfl⟩ := O.mkPic_surjective c
  rw [IdealClassMonoid.picJInvariant_mkPic]
  exact generatedField_jInvariant_le_ringClassField O hK hσ _ e

end TauCeti.ClassFieldTheory
