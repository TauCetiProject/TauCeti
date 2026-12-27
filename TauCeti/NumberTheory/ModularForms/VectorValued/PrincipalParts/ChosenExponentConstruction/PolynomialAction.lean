/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.VectorValued.PrincipalParts.ChosenExponentConstruction.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Polynomial action on the actual weak-form carrier

A polynomial acts by pointwise multiplication by its value at the native modular invariant `j`.
The action stays on the same carrier for every integral weight and representation; it is an
algebra homomorphism into the endomorphisms of that carrier. Gannon, arXiv:1310.4458v1,
§2.1 and §3.2, uses the same normalization `J = q⁻¹ + 744 + …` and `ℂ[J]` action.
-/

noncomputable section
public section

open Function Matrix UpperHalfPlane Polynomial
open TauCeti.PrincipalPartsOfVectorValuedModularForms
open scoped MatrixGroups

namespace TauCeti.ModularForm.VectorValued

/-- Pointwise multiplication by a polynomial in the native `j`. -/
@[expose] def jPolynomialValues {d : ℕ} (P : ℂ[X]) (F : Values d) : Values d :=
  fun τ j ↦ aeval (TauCeti.ModularForm.j τ) P * F τ j

/-- Native weak forms are closed under multiplication by every polynomial in `j`. -/
theorem isVectorWeakForm_jPolynomialValues {d : ℕ} {k : ℤ}
    {ρ : Representation d} {F : Values d} (hF : IsVectorWeakForm k ρ F) (P : ℂ[X]) :
    IsVectorWeakForm k ρ (jPolynomialValues P F) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
      have hfun : jPolynomialValues (P + Q) F =
          jPolynomialValues P F + jPolynomialValues Q F := by
        funext τ j
        simp [jPolynomialValues, add_mul]
      rw [hfun]
      exact hP.add hQ
  | monomial n c =>
      have hfun : jPolynomialValues (monomial n c) F = c • jPowMulValues n F := by
        funext τ j
        simp [jPolynomialValues, aeval_monomial, jPowMulValues_apply, mul_assoc]
      rw [hfun]
      exact (isVectorWeakForm_jPowMulValues hF n).smul c

namespace ActualPrincipalFamily

variable {d : ℕ} {k : ℤ} {ρ : Representation d} (S : ActualPrincipalFamily k ρ)

/-- The endomorphism given by multiplication by `P(j)`. -/
@[expose] def polynomialEnd (P : ℂ[X]) : Module.End ℂ S.weakSpace where
  toFun F := ⟨jPolynomialValues P F.val, (S.exact_weakSpace _).mpr
    (isVectorWeakForm_jPolynomialValues ((S.exact_weakSpace _).mp F.property) P)⟩
  map_add' F G := by
    apply Subtype.ext
    funext τ j
    simp [jPolynomialValues, mul_add]
  map_smul' c F := by
    apply Subtype.ext
    funext τ j
    simp [jPolynomialValues, mul_left_comm]

/-- The polynomial endomorphism agrees with multiplication on actual function values. -/
@[simp] theorem polynomialEnd_apply (P : ℂ[X]) (F : S.weakSpace) (τ : ℍ) (j : Fin d) :
    (S.polynomialEnd P F).val τ j = aeval (TauCeti.ModularForm.j τ) P * F.val τ j := rfl

/-- The native polynomial action is compatible with composition of endomorphisms. -/
def polynomialAction : ℂ[X] →ₐ[ℂ] Module.End ℂ S.weakSpace where
  toFun := S.polynomialEnd
  map_one' := by
    ext F τ j
    simp [polynomialEnd, jPolynomialValues]
  map_mul' P Q := by
    ext F τ j
    simp [polynomialEnd, jPolynomialValues, mul_assoc]
  map_zero' := by
    ext F τ j
    simp [polynomialEnd, jPolynomialValues]
  map_add' P Q := by
    ext F τ j
    simp [polynomialEnd, jPolynomialValues, add_mul]
  commutes' c := by
    ext F τ j
    simp [polynomialEnd, jPolynomialValues, Algebra.algebraMap_eq_smul_one]

end ActualPrincipalFamily
end TauCeti.ModularForm.VectorValued
