/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/
module

public import Mathlib.NumberTheory.ModularForms.Derivative
public import Mathlib.NumberTheory.ModularForms.Discriminant

/-!
# Differential closure of algebras of functions on the upper half-plane

The normalized derivative is `D = (2πi)⁻¹ d/dτ`. For the period-two uniformizer
`q = exp (π i τ)`, the operator `θ_q = q d/dq` equals `2D`.
-/

public section

open UpperHalfPlane ModularForm EisensteinSeries Real Complex

namespace TauCeti

noncomputable section

/-- A function algebra is closed under the normalized derivative `D`. -/
def IsNormalizedDerivativeClosed (A : Subalgebra ℂ (ℍ → ℂ)) : Prop :=
  ∀ f, f ∈ A → Derivative.normalizedDerivOfComplex f ∈ A

/-- An algebra is closed under the normalized derivative `D` exactly when `D` preserves
membership. -/
theorem isNormalizedDerivativeClosed_iff {A : Subalgebra ℂ (ℍ → ℂ)} :
    IsNormalizedDerivativeClosed A ↔ ∀ f ∈ A, Derivative.normalizedDerivOfComplex f ∈ A :=
  Iff.rfl

/-- Applying the normalized derivative `D` to a member of a `D`-closed algebra preserves
membership. -/
theorem IsNormalizedDerivativeClosed.mem {A : Subalgebra ℂ (ℍ → ℂ)}
    (hA : IsNormalizedDerivativeClosed A)
    {f : ℍ → ℂ} (hf : f ∈ A) : Derivative.normalizedDerivOfComplex f ∈ A :=
  isNormalizedDerivativeClosed_iff.mp hA f hf

/-- The least normalized-derivative-closed function algebra containing `A`. -/
def normalizedDifferentialClosure (A : Subalgebra ℂ (ℍ → ℂ)) :
    Subalgebra ℂ (ℍ → ℂ) :=
  sInf {B | A ≤ B ∧ IsNormalizedDerivativeClosed B}

theorem le_normalizedDifferentialClosure (A : Subalgebra ℂ (ℍ → ℂ)) :
    A ≤ normalizedDifferentialClosure A := by
  intro f hf
  rw [normalizedDifferentialClosure, Algebra.mem_sInf]
  exact fun B hB ↦ hB.1 hf

theorem normalizedDifferentialClosure_minimal (A B : Subalgebra ℂ (ℍ → ℂ))
    (hAB : A ≤ B) (hB : IsNormalizedDerivativeClosed B) :
    normalizedDifferentialClosure A ≤ B :=
  sInf_le ⟨hAB, hB⟩

theorem isNormalizedDerivativeClosed_normalizedDifferentialClosure
    (A : Subalgebra ℂ (ℍ → ℂ)) :
    IsNormalizedDerivativeClosed (normalizedDifferentialClosure A) := by
  intro f hf
  rw [normalizedDifferentialClosure, Algebra.mem_sInf] at hf ⊢
  intro B hB
  exact hB.2 f (hf B hB)

/-- The operator `θ_q = q d/dq` for the period-two uniformizer `q = exp (π i τ)`. -/
def thetaQ (f : ℍ → ℂ) (z : ℍ) : ℂ :=
  (π * I)⁻¹ * deriv (f ∘ ofComplex) z

/-- The period-two operator is twice the normalized derivative: `θ_q = 2D`, where
`D = (2πi)⁻¹ d/dτ`. -/
theorem thetaQ_eq_two_smul_normalizedDerivOfComplex (f : ℍ → ℂ) :
    thetaQ f = (2 : ℂ) • Derivative.normalizedDerivOfComplex f := by
  ext z
  simp only [thetaQ, Derivative.normalizedDerivOfComplex, Pi.smul_apply, smul_eq_mul]
  field_simp [Real.pi_ne_zero, Complex.I_ne_zero]

/-- A function algebra is closed under the period-two `q`-derivative `thetaQ`. -/
def IsThetaQClosed (A : Subalgebra ℂ (ℍ → ℂ)) : Prop :=
  ∀ f, f ∈ A → thetaQ f ∈ A

/-- An algebra is `thetaQ`-closed exactly when `thetaQ` preserves membership. -/
theorem isThetaQClosed_iff {A : Subalgebra ℂ (ℍ → ℂ)} :
    IsThetaQClosed A ↔ ∀ f ∈ A, thetaQ f ∈ A :=
  Iff.rfl

/-- Applying `thetaQ` to a member of a `thetaQ`-closed algebra preserves
membership. -/
theorem IsThetaQClosed.mem {A : Subalgebra ℂ (ℍ → ℂ)} (hA : IsThetaQClosed A)
    {f : ℍ → ℂ} (hf : f ∈ A) : thetaQ f ∈ A :=
  isThetaQClosed_iff.mp hA f hf

theorem isThetaQClosed_iff_isNormalizedDerivativeClosed (A : Subalgebra ℂ (ℍ → ℂ)) :
    IsThetaQClosed A ↔ IsNormalizedDerivativeClosed A := by
  constructor
  · refine fun h ↦ isNormalizedDerivativeClosed_iff.mpr fun f hf ↦ ?_
    have h2 := A.smul_mem (h.mem hf) (2 : ℂ)⁻¹
    convert h2 using 1
    ext z
    rw [thetaQ_eq_two_smul_normalizedDerivOfComplex]
    simp
  · refine fun h ↦ isThetaQClosed_iff.mpr fun f hf ↦ ?_
    rw [thetaQ_eq_two_smul_normalizedDerivOfComplex]
    exact A.smul_mem (h.mem hf) (2 : ℂ)

theorem thetaQ_discriminant : thetaQ discriminant = (2 : ℂ) • (E2 * discriminant) := by
  rw [thetaQ_eq_two_smul_normalizedDerivOfComplex,
    ModularForm.normalizedDerivOfComplex_discriminant]

end

end TauCeti
