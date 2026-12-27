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

namespace ActualPrincipalFamily

variable {d : ℕ} {k : ℤ} {ρ : Representation d} (S : ActualPrincipalFamily k ρ)

/-- Mathlib polynomial evaluation of the existing native endomorphism acts by `P(j)`.
The action is Mathlib’s algebra homomorphism on the entire actual weak-form space. -/
theorem aeval_jPowEnd_apply (P : ℂ[X]) (F : S.weakSpace) (τ : ℍ) (j : Fin d) :
    ((Polynomial.aeval (S.jPowEnd 1) P) F).val τ j =
      Polynomial.aeval (TauCeti.ModularForm.j τ) P * F.val τ j := by
  have hpow (n : ℕ) :
      ((S.jPowEnd 1 ^ n) F).val τ j = TauCeti.ModularForm.j τ ^ n * F.val τ j := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, S.jPowEnd_apply, ih]
      simp [pow_succ', mul_assoc]
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simpa only [map_add, LinearMap.add_apply, Submodule.coe_add, Pi.add_apply,
      add_mul] using congrArg₂ (· + ·) hP hQ
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, Algebra.smul_def, mul_apply_eq_comp,
      Module.algebraMap_end_apply, Submodule.coe_smul, Pi.smul_apply,
      hpow]
    rw [mul_assoc]

end ActualPrincipalFamily
end TauCeti.ModularForm.VectorValued
