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

This file packages the function-algebra operations used to describe weak quasimodular forms as a
differential closure of weak modular forms. It defines closure under the normalized derivative,
constructs the least closed algebra containing a given algebra, and compares that closure with the
period-two `q`-derivative. It also recovers `E₂` from a closed algebra containing `Δ` and `Δ⁻¹`.

The normalized derivative is `D = (2πi)⁻¹ d/dτ`. For the period-two uniformizer
`q = exp (π i τ)`, the operator `θ_q = q d/dq` equals `2D`.

## Main declarations

* `IsNormalizedDerivativeClosed`: closure under the normalized derivative `D`.
* `normalizedDifferentialClosure`: the least `D`-closed algebra containing a given algebra, with
  `normalizedDifferentialClosure_minimal` as its minimality property.
* `thetaQ` and `IsThetaQClosed`: the period-two `q`-derivative and its closure predicate, equivalent
  to normalized-derivative closure by `isThetaQClosed_iff_isNormalizedDerivativeClosed`.
* `E2_mem_of_isNormalizedDerivativeClosed`: a `D`-closed algebra containing `Δ` and `Δ⁻¹`
  contains `E₂`.
-/

public section

open scoped Manifold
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

/-- Every element of an algebra belongs to its normalized differential closure. -/
theorem le_normalizedDifferentialClosure (A : Subalgebra ℂ (ℍ → ℂ)) :
    A ≤ normalizedDifferentialClosure A := by
  intro f hf
  rw [normalizedDifferentialClosure, Algebra.mem_sInf]
  exact fun B hB ↦ hB.1 hf

/-- The normalized differential closure is contained in every `D`-closed algebra containing the
original algebra. -/
theorem normalizedDifferentialClosure_minimal (A B : Subalgebra ℂ (ℍ → ℂ))
    (hAB : A ≤ B) (hB : IsNormalizedDerivativeClosed B) :
    normalizedDifferentialClosure A ≤ B :=
  sInf_le ⟨hAB, hB⟩

/-- The normalized differential closure is itself closed under the normalized derivative. -/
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

/-- In the period-two normalization, apply the complex derivative with factor `(π * I)⁻¹`. -/
theorem thetaQ_apply (f : ℍ → ℂ) (z : ℍ) :
    thetaQ f z = (π * I)⁻¹ * deriv (f ∘ ofComplex) z := (rfl)

/-- The period-two operator is twice the normalized derivative: `θ_q = 2D`, where
`D = (2πi)⁻¹ d/dτ`. -/
theorem thetaQ_eq_two_smul_normalizedDerivOfComplex (f : ℍ → ℂ) :
    thetaQ f = (2 : ℂ) • Derivative.normalizedDerivOfComplex f := by
  ext z
  simp only [thetaQ_apply, Derivative.normalizedDerivOfComplex, Pi.smul_apply, smul_eq_mul]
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

/-- Closure under the period-two operator `thetaQ` is equivalent to closure under the normalized
derivative `D`. -/
theorem isThetaQClosed_iff_isNormalizedDerivativeClosed (A : Subalgebra ℂ (ℍ → ℂ)) :
    IsThetaQClosed A ↔ IsNormalizedDerivativeClosed A := by
  constructor
  · refine fun h ↦ isNormalizedDerivativeClosed_iff.mpr fun f hf ↦ ?_
    have h2 := A.smul_mem (h.mem hf) (2 : ℂ)⁻¹
    rwa [thetaQ_eq_two_smul_normalizedDerivOfComplex, smul_smul,
      inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul] at h2
  · refine fun h ↦ isThetaQClosed_iff.mpr fun f hf ↦ ?_
    rw [thetaQ_eq_two_smul_normalizedDerivOfComplex]
    exact A.smul_mem (h.mem hf) (2 : ℂ)

/-- The period-two derivative satisfies `θ_q Δ = 2 E₂ Δ`. The factor `2` comes from the
period-two normalization; the cited source instead prints `θΔ = E₂Δ`. -/
theorem thetaQ_discriminant : thetaQ discriminant = (2 : ℂ) • (E2 * discriminant) := by
  rw [thetaQ_eq_two_smul_normalizedDerivOfComplex,
    ModularForm.normalizedDerivOfComplex_discriminant]

/-- Multiplying `f Δ ^ m` by `Δ⁻¹ ^ m` recovers `f`. -/
theorem mul_discriminant_pow_mul_inv_discriminant_pow (f : ℍ → ℂ) (m : ℕ) :
    (f * discriminant ^ m) * (discriminant⁻¹) ^ m = f := by
  ext τ
  simp [discriminant_ne_zero τ]

/-- Multiplying `E₂ Δ` by `Δ⁻¹` recovers `E₂`. -/
theorem E2_mul_discriminant_mul_inv :
    E2 * discriminant * discriminant⁻¹ = E2 := by
  simpa using mul_discriminant_pow_mul_inv_discriminant_pow E2 1

/-- A normalized-derivative-closed algebra containing `Δ` and `Δ⁻¹` contains `E₂`. -/
theorem E2_mem_of_isNormalizedDerivativeClosed
    {A : Subalgebra ℂ (ℍ → ℂ)}
    (hΔ : discriminant ∈ A) (hΔinv : discriminant⁻¹ ∈ A)
    (hclosed : IsNormalizedDerivativeClosed A) : E2 ∈ A := by
  have hproduct := A.mul_mem (hclosed.mem hΔ) hΔinv
  rw [ModularForm.normalizedDerivOfComplex_discriminant,
    E2_mul_discriminant_mul_inv] at hproduct
  exact hproduct

end

end TauCeti
