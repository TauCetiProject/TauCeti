/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.VectorValued.PrincipalParts.ChosenExponentConstruction.Multiplier.Basic
public import TauCeti.NumberTheory.ModularForms.VectorValued.PrincipalParts.ChosenExponentConstruction.Scalar.Weak

/-!
# Initial scalar principal-part surjectivity from a regular multiplier

The initial-surjectivity construction uses the nonzero regular gauged Laurent series of an
actual weak form. Polynomials in `j` realize every finite principal part on that same carrier.
The argument is independent of high-decay injectivity and of zero-freeness on the upper half-plane.
-/

noncomputable section
public section

open Function UpperHalfPlane Polynomial
open TauCeti.PrincipalPartsOfVectorValuedModularForms
open scoped MatrixGroups

namespace TauCeti.ModularForm.VectorValued

/-- A nonzero regular scalar gauge realizes all principal parts on the actual weak carrier. -/
theorem principalMap_surjective_of_scalar_multiplier {k : ℤ} {ρ : Representation 1}
    (e : Exponent ρ) (G : (actualPrincipalFamily k ρ).weakSpace)
    (hne : UpperHalfPlane.laurentQExpansion 1 (gaugeComponent e.value G.val 0) ≠ 0)
    (hregular : 0 ≤
      (UpperHalfPlane.laurentQExpansion 1 (gaugeComponent e.value G.val 0)).orderTop) :
    Surjective ((actualPrincipalFamily k ρ).principalMap e) := by
  let S := actualPrincipalFamily k ρ
  have hg (P : ℂ[X]) :
      gaugeComponent e.value ((Polynomial.aeval (S.jPowEnd 1) P) G).val 0 =
        (fun τ ↦ aeval (TauCeti.ModularForm.j τ) P) * gaugeComponent e.value G.val 0 := by
    funext τ
    have hp : ((Polynomial.aeval (S.jPowEnd 1) P) G).val τ 0 =
        Polynomial.aeval (TauCeti.ModularForm.j τ) P * G.val τ 0 := by
      have hpow (n : ℕ) :
          ((S.jPowEnd 1 ^ n) G).val τ 0 = TauCeti.ModularForm.j τ ^ n * G.val τ 0 := by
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
    rw [gaugeComponent_apply, hp, Pi.mul_apply, gaugeComponent_apply]
    ring
  intro p
  let g := UpperHalfPlane.laurentQExpansion 1 (gaugeComponent e.value G.val 0)
  obtain ⟨P, hP⟩ := exists_polynomial_j_mul_coeff_eq g (scalarPrincipalSeries (p 0)) hne hregular
  change ∃ F : S.weakSpace, S.principalMap e F = p
  refine ⟨(Polynomial.aeval (S.jPowEnd 1) P) G, ?_⟩
  funext j
  have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
  subst j
  apply Finsupp.ext
  intro m
  rw [S.principalMap_apply, S.coeff_eq_native, gaugeCoeff_def,
    hg]
  have hmer := ((S.exact_weakSpace _).mp G.property).meromorphicAt_cuspFunction_gaugeComponent
    e.translation_eq 0
  rw [UpperHalfPlane.laurentQExpansion_mul (Polynomial.meromorphicAt_cuspFunction_aeval_j P) hmer,
    Polynomial.laurentQExpansion_aeval_j, ← TauCeti.LaurentSeries.algebraMap_eq_C_comp,
    ← Polynomial.aeval_def, mul_comm]
  exact (hP (-(m : ℤ)) (by omega)).trans (scalarPrincipalSeries_coeff (p 0) m)

end TauCeti.ModularForm.VectorValued
