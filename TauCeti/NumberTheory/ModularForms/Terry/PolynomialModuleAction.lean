/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.BijectivePrincipalPolynomialModule
public import Mathlib.Algebra.Polynomial.Module.Basic

/-!
# Polynomial action on principal-coordinate reconstruction

This module packages reconstruction from finitely supported vector polynomial
coefficients in normalized sections as a map of polynomial modules. Principal
Laurent data must first pass through the leading-cancellation reconstruction.
The polynomial action is the native action on `PolynomialModule`; on the
reconstructed function it is evaluation at multiplication by the modular invariant `j`.
-/

public noncomputable section

open Polynomial
open scoped UpperHalfPlane

namespace TauCeti.VectorValuedModularForm.PrincipalCoordinates

variable {d : ℕ} {W : Submodule ℂ (ℍ → Fin d → ℂ)}
    {B : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)} {exponents : Fin d → ℂ}

/-- Reconstruction as the parent equivalence, expressed on the native polynomial module. -/
def polynomialModuleReconstructionEquiv (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W,
      (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W) :
    PolynomialModule ℂ (Fin d → ℂ) ≃ₗ[ℂ] W :=
  (PolynomialModule.coeffLinearEquiv ℂ ℂ).trans (P.polynomialReconstructionEquiv hJ)

/-- The native equivalence applies the parent reconstruction to polynomial coefficients. -/
@[simp]
theorem polynomialModuleReconstructionEquiv_apply (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W,
      (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W) :
    ∀ q : PolynomialModule ℂ (Fin d → ℂ),
      P.polynomialModuleReconstructionEquiv hJ q =
        P.polynomialReconstruction hJ q.coeff := fun _ ↦ rfl

/-- Reconstruction of a single vector coefficient is the corresponding `j`-power section. -/
private theorem polynomialModuleReconstructionEquiv_single
    (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W,
      (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W)
    (n : ℕ) (v : Fin d → ℂ) :
    P.polynomialModuleReconstructionEquiv hJ (PolynomialModule.single ℂ n v) =
      P.jPowSection hJ n v := by
  simp only [polynomialModuleReconstructionEquiv_apply, PolynomialModule.coeff_single,
    polynomialReconstruction_single]

/-- The native shift endomorphism whose polynomial evaluation defines the source action. -/
private def polynomialModuleShift :
    PolynomialModule ℂ (Fin d → ℂ) →ₗ[ℂ] PolynomialModule ℂ (Fin d → ℂ) :=
  (PolynomialModule.coeffLinearEquiv ℂ ℂ).symm.toLinearMap.comp
    ((Finsupp.lmapDomain (Fin d → ℂ) ℂ Nat.succ).comp
      (PolynomialModule.coeffLinearEquiv ℂ ℂ).toLinearMap)

private theorem polynomialModuleShift_eq_X_smul
    (q : PolynomialModule ℂ (Fin d → ℂ)) :
    polynomialModuleShift q = (X : ℂ[X]) • q := by
  rw [PolynomialModule.smul_def, aeval_X]
  rfl

private theorem polynomialModuleReconstructionEquiv_X
    (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W,
      (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W)
    (q : PolynomialModule ℂ (Fin d → ℂ)) :
    P.polynomialModuleReconstructionEquiv hJ ((X : ℂ[X]) • q) =
      jLinearMap W hJ (P.polynomialModuleReconstructionEquiv hJ q) := by
  induction q using PolynomialModule.induction_linear with
  | zero => simp
  | add q r hq hr =>
      simpa only [smul_add, map_add] using congrArg₂ (· + ·) hq hr
  | single n v =>
      rw [← monomial_one_one_eq_X, PolynomialModule.monomial_smul_single]
      simp only [one_smul, Nat.one_add, polynomialModuleReconstructionEquiv_single]
      rw [P.jPowSection_succ]

/-- The complex-linear reconstruction map, with target action given by the original `j` map. -/
private def polynomialModuleReconstructionLinearAEval
    (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W,
      (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W) :
    PolynomialModule ℂ (Fin d → ℂ) →ₗ[ℂ]
      Module.AEval' (jLinearMap W hJ) :=
  (Module.AEval'.of (jLinearMap W hJ)).toLinearMap.comp
    (P.polynomialModuleReconstructionEquiv hJ).toLinearMap

/-- Reconstruction intertwines the native coefficient shift with multiplication by `j`. -/
private theorem polynomialModuleReconstructionLinearAEval_X
    (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W,
      (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W)
    (q : PolynomialModule ℂ (Fin d → ℂ)) :
    P.polynomialModuleReconstructionLinearAEval hJ ((X : ℂ[X]) • q) =
      (X : ℂ[X]) • P.polynomialModuleReconstructionLinearAEval hJ q := by
  simp only [polynomialModuleReconstructionLinearAEval, LinearMap.comp_apply]
  -- Expose the evaluation-module wrapper so its public `X_smul_of` equation applies.
  change Module.AEval'.of (jLinearMap W hJ)
      (P.polynomialModuleReconstructionEquiv hJ ((X : ℂ[X]) • q)) =
    (X : ℂ[X]) • Module.AEval'.of (jLinearMap W hJ)
      (P.polynomialModuleReconstructionEquiv hJ q)
  rw [Module.AEval'.X_smul_of, P.polynomialModuleReconstructionEquiv_X]

/-- Principal-coordinate reconstruction as a native polynomial-module map. -/
def polynomialModuleReconstruction (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W,
      (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W) :
    PolynomialModule ℂ (Fin d → ℂ) →ₗ[ℂ[X]]
      Module.AEval' (jLinearMap W hJ) :=
  LinearMap.ofAEval polynomialModuleShift
    (P.polynomialModuleReconstructionLinearAEval hJ) fun q ↦ by
      -- `ofAEval` presents its shift map explicitly before the public shift equation applies.
      change P.polynomialModuleReconstructionLinearAEval hJ (polynomialModuleShift q) = _
      rw [polynomialModuleShift_eq_X_smul]
      exact P.polynomialModuleReconstructionLinearAEval_X hJ q

/-- The polynomial-module map agrees with the original reconstruction after forgetting
the evaluation-module wrapper. -/
@[simp]
theorem polynomialModuleReconstruction_apply
    (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W,
      (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W)
    (q : PolynomialModule ℂ (Fin d → ℂ)) :
    (Module.AEval'.of (jLinearMap W hJ)).symm
        (P.polynomialModuleReconstruction hJ q) =
      P.polynomialModuleReconstructionEquiv hJ q := by
  rfl

/-- The reconstruction of a single vector coefficient. -/
@[simp]
theorem polynomialModuleReconstruction_single
    (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W,
      (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W)
    (n : ℕ) (v : Fin d → ℂ) :
    P.polynomialModuleReconstruction hJ (PolynomialModule.single ℂ n v) =
      Module.AEval'.of (jLinearMap W hJ) (P.jPowSection hJ n v) := by
  apply (Module.AEval'.of (jLinearMap W hJ)).symm.injective
  simp

/-- Scalar polynomial action is pointwise evaluation at the actual modular invariant. -/
theorem polynomialModuleReconstruction_smul_apply
    (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W,
      (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W)
    (p : ℂ[X]) (q : PolynomialModule ℂ (Fin d → ℂ)) (τ : ℍ) :
    ((Module.AEval'.of (jLinearMap W hJ)).symm
        (P.polynomialModuleReconstruction hJ (p • q)) : ℍ → Fin d → ℂ) τ =
      p.eval (TauCeti.ModularForm.j τ) •
        ((Module.AEval'.of (jLinearMap W hJ)).symm
          (P.polynomialModuleReconstruction hJ q) : ℍ → Fin d → ℂ) τ := by
  rw [P.polynomialModuleReconstruction_apply, P.polynomialModuleReconstruction_apply]
  induction q using PolynomialModule.induction_linear with
  | zero => simp
  | add q r hq hr =>
      simpa only [smul_add, map_add, Submodule.coe_add, Pi.add_apply, Pi.smul_apply] using
        congrArg₂ (· + ·) hq hr
  | single m v =>
      induction p using Polynomial.induction_on' with
      | add p q hp hq =>
          simpa only [add_smul, map_add, Polynomial.eval_add, Submodule.coe_add, Pi.add_apply,
            Pi.smul_apply] using congrArg₂ (· + ·) hp hq
      | monomial n c =>
          rw [PolynomialModule.monomial_smul_single]
          simp only [polynomialModuleReconstructionEquiv_single]
          rw [map_smul, Polynomial.eval_monomial]
          ext i
          -- Reduce equality of vector values to scalar multiplication in this coordinate.
          change c * ((P.jPowSection hJ (n + m) v : ℍ → Fin d → ℂ) τ i) = _
          rw [P.jPowSection_apply, P.jPowSection_apply]
          simp only [Pi.smul_apply, smul_eq_mul]
          ring

/-- A monomial acting on a single coefficient reconstructs the expected shifted power section. -/
theorem polynomialModuleReconstruction_monomial_single
    (P : PrincipalCoordinates W B exponents)
    (hJ : ∀ F : W,
      (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → Fin d → ℂ) τ) ∈ W)
    (n m : ℕ) (c : ℂ) (v : Fin d → ℂ) :
    P.polynomialModuleReconstruction hJ
        (monomial n c • PolynomialModule.single ℂ m v) =
      c • Module.AEval'.of (jLinearMap W hJ)
        (P.jPowSection hJ (n + m) v) := by
  rw [PolynomialModule.monomial_smul_single, P.polynomialModuleReconstruction_single]
  simp

end TauCeti.VectorValuedModularForm.PrincipalCoordinates
