/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.WeakEichlerPeriodObstruction.Laurent

import Mathlib.Analysis.Polynomial.Basic

/-!
# Polynomial periods and the weak Eichler obstruction

This file packages the right-slash period cocycle, its polynomiality, and the analytic
coboundary criterion.

Primary Roadmap: TauCetiRoadmap/ModularFormsPartII/README.md
Accepted Roadmap PR: https://github.com/TauCetiProject/TauCetiRoadmap/pull/2434
Accepted PR files packet SHA256: 07af49ecab9ff5439b071c6110b8e71961f2cce15d0c77798e01f11d82065e32
The accepted PR files packet includes the primary Roadmap path above.
-/

public noncomputable section

open Asymptotics Filter Set UpperHalfPlane ModularForm Function Matrix.SpecialLinearGroup Polynomial
open scoped Manifold MatrixGroups ModularForm Derivative Polynomial

namespace TauCeti

/-- The weight-`weight` slash defect of a prospective weak Eichler primitive. -/
def weakEichlerPeriod (weight : ℤ) (E : ℍ → ℂ) (γ : SL(2, ℤ)) : ℍ → ℂ :=
  E ∣[weight] γ - E

/-- The period defect is holomorphic whenever the primitive is holomorphic. -/
theorem weakEichlerPeriod_mdifferentiable {weight : ℤ} {E : ℍ → ℂ} (hE : MDiff E)
    (γ : SL(2, ℤ)) : MDiff (weakEichlerPeriod weight E γ) := by
  exact (hE.slash weight γ).sub hE

/-- The slash defect satisfies the right-action cocycle law before any polynomiality is used. -/
theorem weakEichlerPeriod_mul (weight : ℤ) (E : ℍ → ℂ) (γ δ : SL(2, ℤ)) :
    weakEichlerPeriod weight E (γ * δ) =
      weakEichlerPeriod weight E γ ∣[weight] δ + weakEichlerPeriod weight E δ := by
  rw [weakEichlerPeriod, weakEichlerPeriod, weakEichlerPeriod,
    SlashAction.slash_mul, SlashAction.sub_slash]
  abel

/-- Changing the base point of the concrete normalized primitive changes it by a polynomial of
degree strictly below the number of integrations. -/
theorem normalizedIteratedPrimitiveAt_sub_isPolynomialPeriod
    {f : ℍ → ℂ} (hf : MDiff f) (order : ℕ) (τ₀ τ₁ : ℍ) :
    IsPolynomialPeriod order
      (normalizedIteratedPrimitiveAt τ₁ order f -
        normalizedIteratedPrimitiveAt τ₀ order f) := by
  rw [isPolynomialPeriod_iff_iterate_normalizedDerivOfComplex_eq_zero
    ((normalizedIteratedPrimitiveAt_mdifferentiable hf order).sub
      (normalizedIteratedPrimitiveAt_mdifferentiable hf order)) τ₀]
  rw [iterate_normalizedDerivOfComplex_sub
    (normalizedIteratedPrimitiveAt_mdifferentiable hf order)
    (normalizedIteratedPrimitiveAt_mdifferentiable hf order),
    normalizedDerivOfComplex_iteratedPrimitiveAt hf,
    normalizedDerivOfComplex_iteratedPrimitiveAt hf, sub_self]

/-- Once the Bol equality has been established, polynomiality of the slash defect follows from
the holomorphic kernel theorem. -/
theorem weakEichlerPeriod_isPolynomialPeriod_of_iterate_eq
    {order : ℕ} {weight : ℤ} {E : ℍ → ℂ} (hE : MDiff E) (τ₀ : ℍ)
    (γ : SL(2, ℤ))
    (hBol : (Derivative.normalizedDerivOfComplex^[order]) (E ∣[weight] γ) =
      (Derivative.normalizedDerivOfComplex^[order]) E) :
    IsPolynomialPeriod order (weakEichlerPeriod weight E γ) := by
  rw [ModularForm.SL_slash] at hBol
  rw [isPolynomialPeriod_iff_iterate_normalizedDerivOfComplex_eq_zero
    (weakEichlerPeriod_mdifferentiable hE γ) τ₀]
  rw [weakEichlerPeriod, ModularForm.SL_slash,
    iterate_normalizedDerivOfComplex_sub (hE.slash weight γ) hE,
    hBol, sub_self]

/-- The normalized `r`-fold primitive of a native weak form of weight `1+r` has a polynomial
period of degree strictly below `r` in weight `1-r`.  The required equality of `r`-th
derivatives is the Bol identity, not an extra hypothesis. -/
theorem IsWeakForm.normalizedIteratedPrimitiveAt_period_isPolynomialPeriod
    {Γ : Subgroup SL(2, ℤ)} {r : ℕ} {f : ℍ → ℂ}
    (hf : IsWeakForm Γ (1 + (r : ℤ)) f) (τ₀ : ℍ) {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) :
    IsPolynomialPeriod r
      (weakEichlerPeriod (1 - (r : ℤ)) (normalizedIteratedPrimitiveAt τ₀ r f) γ) := by
  have hE := normalizedIteratedPrimitiveAt_mdifferentiable (τ₀ := τ₀) hf.mdifferentiable r
  apply weakEichlerPeriod_isPolynomialPeriod_of_iterate_eq hE τ₀ γ
  calc
    (Derivative.normalizedDerivOfComplex^[r])
        (normalizedIteratedPrimitiveAt τ₀ r f ∣[1 - (r : ℤ)] γ) =
        (Derivative.normalizedDerivOfComplex^[r])
          (normalizedIteratedPrimitiveAt τ₀ r f) ∣[1 + (r : ℤ)] γ :=
      iterate_normalizedDerivOfComplex_SL_slash_bol hE r γ
    _ = f ∣[1 + (r : ℤ)] γ := by
      rw [normalizedDerivOfComplex_iteratedPrimitiveAt hf.mdifferentiable]
    _ = f := hf.slash_eq γ hγ
    _ = (Derivative.normalizedDerivOfComplex^[r])
        (normalizedIteratedPrimitiveAt τ₀ r f) := by
      rw [normalizedDerivOfComplex_iteratedPrimitiveAt hf.mdifferentiable]

/-- A polynomial correction of order `r` remains a polynomial correction after the
weight-`1-r` slash action.  This is the zero right-hand side of the Bol identity. -/
theorem IsPolynomialPeriod.slash_one_sub
    {r : ℕ} {Q : ℍ → ℂ} (hQ : IsPolynomialPeriod r Q) (γ : SL(2, ℤ)) :
    IsPolynomialPeriod r (Q ∣[1 - (r : ℤ)] γ) := by
  rw [ModularForm.SL_slash]
  rw [isPolynomialPeriod_iff_iterate_normalizedDerivOfComplex_eq_zero
    (hQ.mdifferentiable.slash (1 - (r : ℤ)) γ) ⟨Complex.I, by simp⟩]
  calc
    (Derivative.normalizedDerivOfComplex^[r]) (Q ∣[1 - (r : ℤ)] γ) =
        (Derivative.normalizedDerivOfComplex^[r]) Q ∣[1 + (r : ℤ)] γ :=
      iterate_normalizedDerivOfComplex_SL_slash_bol hQ.mdifferentiable r γ
    _ = 0 := by rw [hQ.iterate_normalizedDerivOfComplex_eq_zero, SlashAction.zero_slash]

/-- At every cusp, the actual normalized primitive has the complete integrated Laurent model:
the finite polar part and the constant polynomial are retained, while the positive tail is the
normally convergent part.  The remaining ambiguity is a polynomial of degree below `r`. -/
theorem IsWeakForm.exists_eventuallyEq_normalizedIteratedPrimitiveAt_slash_splitModel
    {Γ : Subgroup SL(2, ℤ)} {r : ℕ} {f : ℍ → ℂ} [Γ.FiniteIndex]
    (hf : IsWeakForm Γ (1 + (r : ℤ)) f) (τ₀ : ℍ) (g : SL(2, ℤ)) :
    ∃ lower : ℤ, ∃ Q : ℂ[X],
      (∀ n < lower, weakEichlerCuspCoefficient Γ (1 + (r : ℤ)) f g n = 0) ∧ Q.degree < r ∧
      normalizedIteratedPrimitiveAt τ₀ r f ∣[1 - (r : ℤ)] g =ᶠ[atImInfty]
        weakEichlerLaurentPrimitiveSplitModel r Γ.strictLevel
          (weakEichlerCuspCoefficient Γ (1 + (r : ℤ)) f g) lower Q := by
  obtain ⟨lower, ha⟩ :=
    exists_forall_weakEichlerCuspCoefficient_eq_zero_of_lt Γ (1 + (r : ℤ)) f g
  have hE := normalizedIteratedPrimitiveAt_mdifferentiable (τ₀ := τ₀) hf.mdifferentiable r
  have hEslash : MDiff (normalizedIteratedPrimitiveAt τ₀ r f ∣[1 - (r : ℤ)] g) :=
    hE.slash (1 - (r : ℤ)) g
  have htop : (Derivative.normalizedDerivOfComplex^[r])
      (normalizedIteratedPrimitiveAt τ₀ r f ∣[1 - (r : ℤ)] g) =
      f ∣[1 + (r : ℤ)] g := by
    calc
      _ = (Derivative.normalizedDerivOfComplex^[r])
          (normalizedIteratedPrimitiveAt τ₀ r f) ∣[1 + (r : ℤ)] g :=
        iterate_normalizedDerivOfComplex_SL_slash_bol hE r g
      _ = f ∣[1 + (r : ℤ)] g := by
        rw [normalizedDerivOfComplex_iteratedPrimitiveAt hf.mdifferentiable]
  obtain ⟨Q, hQ, heq⟩ := hf.exists_eventuallyEq_weakEichlerLaurentPrimitiveSplitModel
    hEslash g lower ha htop
  exact ⟨lower, Q, ha, hQ, heq⟩

/-- The normalized primitive therefore has the predicted exact parabolic period at every cusp,
eventually in the cusp half-plane. -/
theorem IsWeakForm.exists_eventually_normalizedIteratedPrimitiveAt_slash_vadd_sub
    {Γ : Subgroup SL(2, ℤ)} {r : ℕ} {f : ℍ → ℂ} [Γ.FiniteIndex]
    (hf : IsWeakForm Γ (1 + (r : ℤ)) f) (τ₀ : ℍ) (g : SL(2, ℤ)) :
    ∃ _lower : ℤ, ∃ Q : ℂ[X], Q.degree < r ∧ ∀ᶠ τ : ℍ in atImInfty,
      (normalizedIteratedPrimitiveAt τ₀ r f ∣[1 - (r : ℤ)] g) ((Γ.strictLevel : ℝ) +ᵥ τ) -
          (normalizedIteratedPrimitiveAt τ₀ r f ∣[1 - (r : ℤ)] g) τ =
        weakEichlerConstantModePrimitive r
            (weakEichlerCuspCoefficient Γ (1 + (r : ℤ)) f g 0) ((Γ.strictLevel : ℝ) +ᵥ τ) -
          weakEichlerConstantModePrimitive r
            (weakEichlerCuspCoefficient Γ (1 + (r : ℤ)) f g 0) τ +
          (Q.eval (((Γ.strictLevel : ℝ) +ᵥ τ : ℍ) : ℂ) - Q.eval (τ : ℂ)) := by
  obtain ⟨lower, Q, _, hQ, heq⟩ :=
    hf.exists_eventuallyEq_normalizedIteratedPrimitiveAt_slash_splitModel τ₀ g
  obtain ⟨A, hA⟩ := (atImInfty_mem _).mp heq
  refine ⟨lower, Q, hQ, (atImInfty_mem _).mpr ⟨A, fun τ hτ ↦ ?_⟩⟩
  change (normalizedIteratedPrimitiveAt τ₀ r f ∣[1 - (r : ℤ)] g)
      ((Γ.strictLevel : ℝ) +ᵥ τ) -
        (normalizedIteratedPrimitiveAt τ₀ r f ∣[1 - (r : ℤ)] g) τ = _
  rw [hA τ hτ, hA ((Γ.strictLevel : ℝ) +ᵥ τ) (by simpa using hτ)]
  exact weakEichlerLaurentPrimitiveSplitModel_vadd_sub r Γ.strictLevel
    (weakEichlerCuspCoefficient Γ (1 + (r : ℤ)) f g) lower Q τ

/-- Compare the finite-basepoint primitive with the native Eichler integral modulo a polynomial,
reusing its native iterated-derivative theorem and not reproving its cusp transformation law. -/
theorem CuspFormClass.normalizedIteratedPrimitiveAt_sub_eichlerIntegral_isPolynomialPeriod
    {F : Type*} [FunLike F ℍ ℂ] {Γ : Subgroup (GL (Fin 2) ℝ)} {weight : ℤ}
    [CuspFormClass F Γ weight] (f : F) {width : ℝ} (hwidth : 0 < width)
    (hΓ : width ∈ Γ.strictPeriods) (order : ℕ) (τ₀ : ℍ) :
    IsPolynomialPeriod (order + 1)
      (normalizedIteratedPrimitiveAt τ₀ (order + 1) f -
        eichlerIntegral width (order + 1) f) := by
  let _ : Fact (IsCusp OnePoint.infty Γ) :=
    ⟨Γ.isCusp_of_mem_strictPeriods hwidth hΓ⟩
  have hprim : MDiff (normalizedIteratedPrimitiveAt τ₀ (order + 1) f) :=
    normalizedIteratedPrimitiveAt_mdifferentiable (ModularFormClass.holo f) (order + 1)
  have hper := SlashInvariantFormClass.periodic_comp_ofComplex f hΓ
  have hE : MDiff (eichlerIntegral width (order + 1) f) :=
    mdifferentiable_eichlerIntegral hwidth hper (ModularFormClass.holo f)
      (ModularFormClass.bdd_at_infty f) (order + 1)
  rw [isPolynomialPeriod_iff_iterate_normalizedDerivOfComplex_eq_zero (hprim.sub hE) τ₀]
  rw [iterate_normalizedDerivOfComplex_sub hprim hE,
    normalizedDerivOfComplex_iteratedPrimitiveAt (ModularFormClass.holo f),
    CuspFormClass.iterate_normalizedDerivOfComplex_eichlerIntegral f hwidth hΓ order,
    sub_self]

/-- The polynomial relating the normalized finite-basepoint primitive to the native Eichler
integral is uniquely determined. -/
theorem CuspFormClass.existsUnique_normalizedIteratedPrimitiveAt_sub_eichlerIntegral_polynomial
    {F : Type*} [FunLike F ℍ ℂ] {Γ : Subgroup (GL (Fin 2) ℝ)} {weight : ℤ}
    [CuspFormClass F Γ weight] (f : F) {width : ℝ} (hwidth : 0 < width)
    (hΓ : width ∈ Γ.strictPeriods) (order : ℕ) (τ₀ : ℍ) :
    ∃! p : ℂ[X], p.degree < order + 1 ∧ ∀ τ : ℍ,
      normalizedIteratedPrimitiveAt τ₀ (order + 1) f τ -
          eichlerIntegral width (order + 1) f τ = p.eval (τ : ℂ) :=
  (CuspFormClass.normalizedIteratedPrimitiveAt_sub_eichlerIntegral_isPolynomialPeriod
    f hwidth hΓ order τ₀).existsUnique_polynomial

/-- Adding a polynomial correction to a primitive changes its period by the corresponding right
slash coboundary. -/
theorem weakEichlerPeriod_add (weight : ℤ) (E Q : ℍ → ℂ) (γ : SL(2, ℤ)) :
    weakEichlerPeriod weight (E + Q) γ =
      weakEichlerPeriod weight E γ + weakEichlerPeriod weight Q γ := by
  rw [weakEichlerPeriod, weakEichlerPeriod, weakEichlerPeriod, SlashAction.add_slash]
  abel

/-- Vanishing of the polynomial-period obstruction means that the period cocycle is the
coboundary of a holomorphic polynomial function of degree below the integration order. -/
def WeakEichlerPeriodIsCoboundary
    (Γ : Subgroup SL(2, ℤ)) (weight : ℤ) (order : ℕ) (E : ℍ → ℂ) : Prop :=
  ∃ Q : ℍ → ℂ, IsPolynomialPeriod order Q ∧
    ∀ γ ∈ Γ, weakEichlerPeriod weight E γ = weakEichlerPeriod weight Q γ

/-- If a holomorphic invariant function has iterated normalized derivative `f`, then the period
class of the normalized primitive of `f` is a polynomial coboundary. -/
theorem weakEichlerPeriodIsCoboundary_of_eq_iterate_normalizedDerivOfComplex
    {Γ : Subgroup SL(2, ℤ)} {r : ℕ} {f g : ℍ → ℂ}
    (hg : MDiff g) (hgslash : ∀ γ ∈ Γ, g ∣[1 - (r : ℤ)] γ = g)
    (hD : (Derivative.normalizedDerivOfComplex^[r]) g = f) (τ₀ : ℍ) :
    WeakEichlerPeriodIsCoboundary Γ (1 - (r : ℤ)) r
      (normalizedIteratedPrimitiveAt τ₀ r f) := by
  let E := normalizedIteratedPrimitiveAt τ₀ r f
  have hf : MDiff f := hD ▸ iterate_normalizedDerivOfComplex_mdifferentiable hg r
  have hE : MDiff E := normalizedIteratedPrimitiveAt_mdifferentiable hf r
  refine ⟨E - g, ?_, fun γ hγ ↦ ?_⟩
  · rw [isPolynomialPeriod_iff_iterate_normalizedDerivOfComplex_eq_zero
      (hE.sub hg) τ₀]
    rw [iterate_normalizedDerivOfComplex_sub hE hg,
      normalizedDerivOfComplex_iteratedPrimitiveAt hf, hD, sub_self]
  · rw [weakEichlerPeriod, weakEichlerPeriod, SlashAction.sub_slash,
      hgslash γ hγ]
    ext τ
    simp only [Pi.sub_apply]
    ring

/-- Subtracting a polynomial coboundary recovers a Γ-invariant holomorphic preimage. -/
theorem exists_mdifferentiable_slashInvariant_of_weakEichlerPeriodIsCoboundary
    {Γ : Subgroup SL(2, ℤ)} {weight : ℤ} {r : ℕ} {f E : ℍ → ℂ} (hE : MDiff E)
    (hDE : (Derivative.normalizedDerivOfComplex^[r]) E = f)
    (hc : WeakEichlerPeriodIsCoboundary Γ weight r E) :
    ∃ g : ℍ → ℂ, MDiff g ∧ (∀ γ ∈ Γ, g ∣[weight] γ = g) ∧
      (Derivative.normalizedDerivOfComplex^[r]) g = f := by
  obtain ⟨Q, hQ, hperiod⟩ := hc
  refine ⟨E - Q, hE.sub hQ.mdifferentiable, ?_, ?_⟩
  · intro γ hγ
    rw [SlashAction.sub_slash]
    ext τ
    have h := congrFun (hperiod γ hγ) τ
    simp only [weakEichlerPeriod, Pi.sub_apply] at h ⊢; linear_combination h
  · rw [iterate_normalizedDerivOfComplex_sub hE hQ.mdifferentiable, hDE,
      hQ.iterate_normalizedDerivOfComplex_eq_zero, sub_zero]

private theorem sub_slashInvariant_of_weakEichlerPeriod_eq
    {Γ : Subgroup SL(2, ℤ)} {weight : ℤ} {E Q : ℍ → ℂ}
    (hperiod : ∀ γ ∈ Γ, weakEichlerPeriod weight E γ = weakEichlerPeriod weight Q γ) :
    ∀ γ ∈ Γ, (E - Q) ∣[weight] γ = E - Q := by
  intro γ hγ
  rw [SlashAction.sub_slash]
  ext τ
  have h := congrFun (hperiod γ hγ) τ
  simp only [weakEichlerPeriod, Pi.sub_apply] at h ⊢
  linear_combination h

private theorem eventually_vadd_eq_polynomial_remainder
    {w : ℕ} {E Q M C R : ℍ → ℂ}
    (hEeq : E =ᶠ[atImInfty] M)
    (hper : ∀ τ : ℍ, (E - Q) ((w : ℝ) +ᵥ τ) = (E - Q) τ)
    (hsplit : ∀ τ : ℍ, M ((w : ℝ) +ᵥ τ) - M τ =
      C ((w : ℝ) +ᵥ τ) - C τ + (R ((w : ℝ) +ᵥ τ) - R τ)) :
    ∀ᶠ τ : ℍ in atImInfty, (C + R - Q) ((w : ℝ) +ᵥ τ) = (C + R - Q) τ := by
  obtain ⟨A, hA⟩ := (atImInfty_mem _).mp hEeq
  apply (atImInfty_mem _).mpr
  refine ⟨A, fun τ hτ ↦ ?_⟩
  have hE0 := hA τ hτ
  have hE1 := hA ((w : ℝ) +ᵥ τ) (by simpa using hτ)
  have h := hper τ
  have hs := hsplit τ
  simp only [Pi.sub_apply, Pi.add_apply] at h ⊢
  rw [hE1, hE0] at h
  change C ((w : ℝ) +ᵥ τ) + R ((w : ℝ) +ᵥ τ) - Q ((w : ℝ) +ᵥ τ) =
    C τ + R τ - Q τ
  linear_combination h - hs

private theorem exists_eventuallyEq_corrected_slash_polar_add_tail_add_const
    {Γ : Subgroup SL(2, ℤ)} {r : ℕ} {f Q : ℍ → ℂ} [Γ.FiniteIndex]
    (hf : IsWeakForm Γ (1 + (r : ℤ)) f) (τ₀ : ℍ)
    (hQ : IsPolynomialPeriod r Q)
    (hperiod : ∀ γ ∈ Γ,
      weakEichlerPeriod (1 - (r : ℤ)) (normalizedIteratedPrimitiveAt τ₀ r f) γ =
        weakEichlerPeriod (1 - (r : ℤ)) Q γ) (g : SL(2, ℤ)) :
    ∃ lower : ℤ, ∃ c : ℂ,
      ((normalizedIteratedPrimitiveAt τ₀ r f - Q) ∣[1 - (r : ℤ)] g) =ᶠ[atImInfty]
        fun τ ↦ weakEichlerLaurentPrimitivePolarPart r Γ.strictLevel
            (weakEichlerCuspCoefficient Γ (1 + (r : ℤ)) f g) lower τ +
          weakEichlerLaurentPrimitivePosTail r Γ.strictLevel
            (weakEichlerCuspCoefficient Γ (1 + (r : ℤ)) f g) τ + c := by
  let E : ℍ → ℂ := normalizedIteratedPrimitiveAt τ₀ r f
  let G : ℍ → ℂ := E - Q
  have hGslash : ∀ γ ∈ Γ, G ∣[1 - (r : ℤ)] γ = G := by
    simpa only [G, E] using sub_slashInvariant_of_weakEichlerPeriod_eq hperiod
  obtain ⟨lower, R, _, hRdegree, hEeq⟩ :=
    hf.exists_eventuallyEq_normalizedIteratedPrimitiveAt_slash_splitModel τ₀ g
  let C : ℍ → ℂ := weakEichlerConstantModePrimitive r
    (weakEichlerCuspCoefficient Γ (1 + (r : ℤ)) f g 0)
  let Rfun : ℍ → ℂ := fun τ ↦ R.eval (τ : ℂ)
  let Qg : ℍ → ℂ := Q ∣[1 - (r : ℤ)] g
  let H : ℍ → ℂ := C + Rfun - Qg
  have hRpoly : IsPolynomialPeriod r Rfun := by
    simpa only [Rfun] using TauCeti.Polynomial.isPolynomialPeriod_eval R hRdegree
  have hHpoly : IsPolynomialPeriod (r + 1) H :=
    (weakEichlerConstantModePrimitive_isPolynomialPeriod r
      (weakEichlerCuspCoefficient Γ (1 + (r : ℤ)) f g 0)).add
        (hRpoly.mono (Nat.le_succ r)) |>.sub
          ((hQ.slash_one_sub g).mono (Nat.le_succ r))
  have hGper := UpperHalfPlane.periodic_comp_ofComplex_iff.mp
    (periodic_slash_comp_ofComplex hGslash g)
  have hHper : ∀ᶠ τ : ℍ in atImInfty,
      H ((Γ.strictLevel : ℝ) +ᵥ τ) = H τ := by
    apply eventually_vadd_eq_polynomial_remainder hEeq
    · intro τ
      have h := hGper τ
      dsimp only [G] at h
      rw [SlashAction.sub_slash] at h
      exact h
    · exact weakEichlerLaurentPrimitiveSplitModel_vadd_sub r Γ.strictLevel
        (weakEichlerCuspCoefficient Γ (1 + (r : ℤ)) f g) lower R
  obtain ⟨p, hp, _⟩ := hHpoly.existsUnique_polynomial
  obtain ⟨c, hc⟩ := exists_const_of_polynomial_eval_of_eventually_vadd_eq
    p hp.2 Γ.strictLevel_pos hHper
  refine ⟨lower, c, ?_⟩
  filter_upwards [hEeq] with τ hEτ
  have hslash : (G ∣[1 - (r : ℤ)] g) τ =
      (E ∣[1 - (r : ℤ)] g) τ - Qg τ := by
    dsimp only [G]
    rw [SlashAction.sub_slash]
    rfl
  rw [hslash, hEτ]
  have hcτ := congrFun hc τ
  change C τ + Rfun τ - Qg τ = c at hcτ
  simp only [weakEichlerLaurentPrimitiveSplitModel]
  dsimp only [C, Rfun] at hcτ
  linear_combination hcτ

private theorem exists_isBigO_of_eventuallyEq_polar_add_tail_add_const
    {Γ : Subgroup SL(2, ℤ)} {r : ℕ} {f F : ℍ → ℂ} [Γ.FiniteIndex]
    (hf : IsWeakForm Γ (1 + (r : ℤ)) f) (g : SL(2, ℤ)) (lower : ℤ) (c : ℂ)
    (hmodel : F =ᶠ[atImInfty]
      fun τ ↦ weakEichlerLaurentPrimitivePolarPart r Γ.strictLevel
          (weakEichlerCuspCoefficient Γ (1 + (r : ℤ)) f g) lower τ +
        weakEichlerLaurentPrimitivePosTail r Γ.strictLevel
          (weakEichlerCuspCoefficient Γ (1 + (r : ℤ)) f g) τ + c) :
    ∃ C : ℝ, F =O[atImInfty] fun τ ↦ Real.exp (C * τ.im) := by
  let K : ℤ := max (-lower) 0
  let C : ℝ := 2 * Real.pi * (K : ℝ) / Γ.strictLevel
  have hC : 0 ≤ C := by
    dsimp only [C, K]
    positivity
  have hpolar : weakEichlerLaurentPrimitivePolarPart r Γ.strictLevel
      (weakEichlerCuspCoefficient Γ (1 + (r : ℤ)) f g) lower =O[atImInfty]
        fun τ ↦ Real.exp (C * τ.im) := by
    refine (isBigO_exp_weakEichlerLaurentPrimitivePolarPart r
      (by exact_mod_cast Γ.strictLevel_pos)
      (weakEichlerCuspCoefficient Γ (1 + (r : ℤ)) f g) lower).congr_right fun τ ↦ ?_
    congr 1
    dsimp only [C, K]
    ring
  have hpos0 := hf.isBigO_one_weakEichlerLaurentPrimitivePosTail r g
  have hpos : weakEichlerLaurentPrimitivePosTail r Γ.strictLevel
      (weakEichlerCuspCoefficient Γ (1 + (r : ℤ)) f g) =O[atImInfty]
        fun τ ↦ Real.exp (C * τ.im) :=
    UpperHalfPlane.isBigO_exp_mul_im_of_le hC
      (hpos0.congr_right fun τ ↦ by simp)
  have hconst0 : (fun _ : ℍ ↦ c) =O[atImInfty] fun _ ↦ (1 : ℝ) :=
    Asymptotics.isBigO_const_const c one_ne_zero atImInfty
  have hconst : (fun _ : ℍ ↦ c) =O[atImInfty]
      fun τ ↦ Real.exp (C * τ.im) :=
    UpperHalfPlane.isBigO_exp_mul_im_of_le hC
      (hconst0.congr_right fun τ ↦ by simp)
  exact ⟨C, ((hpolar.add hpos).add hconst).congr' hmodel.symm
    (Filter.Eventually.of_forall fun _ ↦ rfl)⟩

private theorem isBigO_polynomial_eval_exp_strip (p : ℂ[X]) (a b : ℝ) :
    (fun τ : ℍ ↦ p.eval (τ : ℂ)) =O[atImInfty ⊓ 𝓟 {τ : ℍ | τ.re ∈ Icc a b}]
      fun τ ↦ Real.exp τ.im := by
  let l := atImInfty ⊓ 𝓟 {τ : ℍ | τ.re ∈ Icc a b}
  change (fun τ : ℍ ↦ p.eval (τ : ℂ)) =O[l] fun τ ↦ Real.exp τ.im
  have him : Tendsto (fun τ : ℍ ↦ τ.im) l atTop := tendsto_comap.mono_left inf_le_left
  have hcoe : Tendsto (fun τ : ℍ ↦ (τ : ℂ)) l (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    have habsim : Tendsto (fun τ : ℍ ↦ |(τ : ℂ).im|) l atTop := by
      convert him using 1
      funext τ
      exact abs_of_pos τ.im_pos
    exact tendsto_atTop_mono (fun τ : ℍ ↦ Complex.abs_im_le_norm (τ : ℂ)) habsim
  have hp := Polynomial.isBigO_cobounded_pow_natDegree p |>.comp_tendsto hcoe
  have hpow := (UpperHalfPlane.isBigO_coe_im_strip a b).pow p.natDegree
  have hpoly : (fun τ : ℍ ↦ p.eval (τ : ℂ)) =O[l] fun τ ↦ τ.im ^ p.natDegree := by
    exact hp.trans hpow
  have hexp := (isLittleO_pow_exp_pos_mul_atTop p.natDegree one_pos).comp_tendsto him
  exact (hpoly.trans hexp.isBigO).congr_right fun _ ↦ by
    simp only [Function.comp_apply, one_mul]

/-- On every bounded vertical strip, the raw normalized primitive has the exponential growth
predicted by its complete cusp model.  The restriction to a strip is essential: the retained
constant-mode polynomial and integration polynomial need not be bounded uniformly in the real
direction. -/
theorem IsWeakForm.exists_isBigO_normalizedIteratedPrimitiveAt_slash_strip
    {Γ : Subgroup SL(2, ℤ)} {r : ℕ} {f : ℍ → ℂ} [Γ.FiniteIndex]
    (hf : IsWeakForm Γ (1 + (r : ℤ)) f) (τ₀ : ℍ) (g : SL(2, ℤ)) (a b : ℝ) :
    ∃ C : ℝ, (normalizedIteratedPrimitiveAt τ₀ r f ∣[1 - (r : ℤ)] g)
      =O[atImInfty ⊓ 𝓟 {τ : ℍ | τ.re ∈ Icc a b}]
        fun τ ↦ Real.exp (C * τ.im) := by
  let l := atImInfty ⊓ 𝓟 {τ : ℍ | τ.re ∈ Icc a b}
  obtain ⟨lower, Q, _, _, hmodel⟩ :=
    hf.exists_eventuallyEq_normalizedIteratedPrimitiveAt_slash_splitModel τ₀ g
  let K : ℤ := max (-lower) 0
  let C₀ : ℝ := 2 * Real.pi * (K : ℝ) / Γ.strictLevel
  let C : ℝ := C₀ + 1
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀, K]; positivity
  have hC₀C : C₀ ≤ C := by simp [C]
  have hzeroC : 0 ≤ C := hC₀.trans hC₀C
  have honeC : 1 ≤ C := by simp [C, hC₀]
  have hpolar₀ := isBigO_exp_weakEichlerLaurentPrimitivePolarPart r
    (width := (Γ.strictLevel : ℝ))
    (by exact_mod_cast Γ.strictLevel_pos)
    (weakEichlerCuspCoefficient Γ (1 + (r : ℤ)) f g) lower
  have hpolar : weakEichlerLaurentPrimitivePolarPart r Γ.strictLevel
      (weakEichlerCuspCoefficient Γ (1 + (r : ℤ)) f g) lower =O[l]
        fun τ ↦ Real.exp (C * τ.im) := by
    apply UpperHalfPlane.isBigO_exp_mul_im_of_le hC₀C
    refine (hpolar₀.mono inf_le_left).congr_right fun τ ↦ ?_
    congr 1
    dsimp only [C₀, K]
    ring
  have hpos₀ := hf.isBigO_one_weakEichlerLaurentPrimitivePosTail r g
  have hpos : weakEichlerLaurentPrimitivePosTail r Γ.strictLevel
      (weakEichlerCuspCoefficient Γ (1 + (r : ℤ)) f g) =O[l]
        fun τ ↦ Real.exp (C * τ.im) := by
    apply UpperHalfPlane.isBigO_exp_mul_im_of_le hzeroC
    exact ((hpos₀.congr_right fun τ ↦ by simp).mono inf_le_left)
  have hconst₁ := isBigO_exp_strip_weakEichlerConstantModePrimitive r
    (weakEichlerCuspCoefficient Γ (1 + (r : ℤ)) f g 0) a b
  have hconst : weakEichlerConstantModePrimitive r
      (weakEichlerCuspCoefficient Γ (1 + (r : ℤ)) f g 0) =O[l]
        fun τ ↦ Real.exp (C * τ.im) := by
    apply UpperHalfPlane.isBigO_exp_mul_im_of_le honeC
    exact hconst₁.congr_right fun τ ↦ by simp
  have hQ₀ := isBigO_polynomial_eval_exp_strip Q a b
  have hQ : (fun τ : ℍ ↦ Q.eval (τ : ℂ)) =O[l]
      fun τ ↦ Real.exp (C * τ.im) := by
    apply UpperHalfPlane.isBigO_exp_mul_im_of_le honeC
    exact hQ₀.congr_right fun τ ↦ by simp
  have hsplit : weakEichlerLaurentPrimitiveSplitModel r Γ.strictLevel
      (weakEichlerCuspCoefficient Γ (1 + (r : ℤ)) f g) lower Q =O[l]
        fun τ ↦ Real.exp (C * τ.im) := by
    refine (((hconst.add hpolar).add hpos).add hQ).congr_left fun _ ↦ rfl
  exact ⟨C, hsplit.congr' (hmodel.filter_mono inf_le_left).symm
    (Filter.Eventually.of_forall fun _ ↦ rfl)⟩

/-- A vanishing polynomial-period obstruction produces an actual native weak-form primitive.
The cusp growth is derived from the retained finite polar part and bounded positive tail. -/
theorem exists_isWeakForm_iterate_normalizedDerivOfComplex_eq_of_coboundary
    {Γ : Subgroup SL(2, ℤ)} {r : ℕ} {f : ℍ → ℂ} [Γ.FiniteIndex]
    (hf : IsWeakForm Γ (1 + (r : ℤ)) f) (τ₀ : ℍ)
    (hc : WeakEichlerPeriodIsCoboundary Γ (1 - (r : ℤ)) r
      (normalizedIteratedPrimitiveAt τ₀ r f)) :
    ∃ g : ℍ → ℂ, IsWeakForm Γ (1 - (r : ℤ)) g ∧
      (Derivative.normalizedDerivOfComplex^[r]) g = f := by
  obtain ⟨Q, hQ, hperiod⟩ := hc
  let E : ℍ → ℂ := normalizedIteratedPrimitiveAt τ₀ r f
  let G : ℍ → ℂ := E - Q
  have hE : MDiff E := normalizedIteratedPrimitiveAt_mdifferentiable hf.mdifferentiable r
  have hGdiff : MDiff G := hE.sub hQ.mdifferentiable
  have hGslash : ∀ γ ∈ Γ, G ∣[1 - (r : ℤ)] γ = G := by
    simpa only [G, E] using sub_slashInvariant_of_weakEichlerPeriod_eq hperiod
  have hGD : (Derivative.normalizedDerivOfComplex^[r]) G = f := by
    dsimp only [G]
    rw [iterate_normalizedDerivOfComplex_sub hE hQ.mdifferentiable,
      normalizedDerivOfComplex_iteratedPrimitiveAt hf.mdifferentiable,
      hQ.iterate_normalizedDerivOfComplex_eq_zero, sub_zero]
  refine ⟨G, ⟨hGdiff, hGslash, fun g ↦ ?_⟩, hGD⟩
  obtain ⟨lower, c, hmodel⟩ :=
    exists_eventuallyEq_corrected_slash_polar_add_tail_add_const hf τ₀ hQ hperiod g
  exact exists_isBigO_of_eventuallyEq_polar_add_tail_add_const hf g lower c
    (by simpa only [G, E] using hmodel)

/-- The polynomial period class vanishes exactly when the original weak form is an iterated
normalized derivative of a native weak form in the complementary weight. -/
theorem weakEichlerPeriodIsCoboundary_iff_exists_isWeakForm
    {Γ : Subgroup SL(2, ℤ)} {r : ℕ} {f : ℍ → ℂ} [Γ.FiniteIndex]
    (hf : IsWeakForm Γ (1 + (r : ℤ)) f) (τ₀ : ℍ) :
    WeakEichlerPeriodIsCoboundary Γ (1 - (r : ℤ)) r
        (normalizedIteratedPrimitiveAt τ₀ r f) ↔
      ∃ g : ℍ → ℂ, IsWeakForm Γ (1 - (r : ℤ)) g ∧
        (Derivative.normalizedDerivOfComplex^[r]) g = f := by
  constructor
  · exact exists_isWeakForm_iterate_normalizedDerivOfComplex_eq_of_coboundary hf τ₀
  · rintro ⟨g, hg, hD⟩
    exact weakEichlerPeriodIsCoboundary_of_eq_iterate_normalizedDerivOfComplex
      hg.mdifferentiable hg.slash_eq hD τ₀

/-- Away from integration order one, a holomorphic slash-invariant function in the
normalized-derivative kernel vanishes.  Polynomiality and strict-level periodicity first force
the function to be constant; the existing nonzero-weight constant-form theorem then applies. -/
theorem eq_zero_of_iterate_normalizedDerivOfComplex_eq_zero
    {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {r : ℕ} (hr : r ≠ 1) {G : ℍ → ℂ}
    (hG : MDiff G) (hGslash : ∀ γ ∈ Γ, G ∣[1 - (r : ℤ)] γ = G)
    (hD : (Derivative.normalizedDerivOfComplex^[r]) G = 0) : G = 0 := by
  have hpoly : IsPolynomialPeriod r G :=
    (isPolynomialPeriod_iff_iterate_normalizedDerivOfComplex_eq_zero hG
      ⟨Complex.I, by simp⟩).2 hD
  obtain ⟨p, hp, _⟩ := hpoly.existsUnique_polynomial
  have hconst : G = fun _ ↦ G ⟨Complex.I, by simp⟩ :=
    eq_const_of_polynomial_eval_of_periodic_comp_ofComplex p hp.2 Γ.strictLevel_pos
      (by simpa using periodic_slash_comp_ofComplex hGslash 1)
  let g : SlashInvariantForm (Γ.map (mapGL ℝ)) (1 - (r : ℤ)) :=
    ⟨G, fun γ hγ ↦ by
      obtain ⟨δ, hδ, rfl⟩ := hγ
      rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash]
      exact hGslash δ hδ⟩
  have hconstForm : (g : ℍ → ℂ) = Function.const ℍ (G ⟨Complex.I, by simp⟩) := by
    change G = Function.const ℍ (G ⟨Complex.I, by simp⟩)
    simpa [Function.const_def] using hconst
  have hc : G ⟨Complex.I, by simp⟩ = 0 :=
    ModularForm.eq_zero_of_eq_const hconstForm (by omega)
  rw [hconst]
  funext _τ
  simp [hc]
end TauCeti
