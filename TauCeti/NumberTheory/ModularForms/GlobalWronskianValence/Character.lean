/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Derivative.Wronskian
public import TauCeti.NumberTheory.Modular.Representation.Determinant
public import TauCeti.NumberTheory.ModularForms.Cusps.Basic

/-!
# Character killing and periodicity of the modular Wronskian

For a holomorphic family transforming through a representation of `SL₂(ℤ)`, the twelfth
power of the actual modular Wronskian is slash-invariant of weight
`12 * modularWronskianWeight r k`, and the Wronskian itself has period twelve.
These identities feed the weak-form and cusp-order constructions. The determinant-character
bound comes from `TauCeti.NumberTheory.Modular.Representation.Determinant`, using the
native abelianization of `SL₂(ℤ)` without a finite-image or separate character-order hypothesis.
-/

public noncomputable section

open Matrix UpperHalfPlane MonoidHom
open scoped BigOperators Manifold MatrixGroups ModularForm

namespace TauCeti.GlobalWronskianValence

/-- The twelfth power of the actual Wronskian has trivial multiplier. -/
theorem wronskian_pow_twelve_slash {r : ℕ} (k : ℤ)
    (ρ : SL(2, ℤ) →* GL (Fin r) ℂ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ)
    (γ : SL(2, ℤ)) :
    (modularWronskian k F ^ 12) ∣[12 * modularWronskianWeight r k] γ =
      modularWronskian k F ^ 12 := by
  -- The power-slash API uses a natural exponent and its integral weight multiplier.
  change (modularWronskian k F ^ (12 : ℕ)) ∣[((12 : ℕ) : ℤ) * modularWronskianWeight r k] γ = _
  rw [ModularForm.pow_slash_SL2]
  rw [modularWronskianWeight_def, modularWronskian_slash hF (fun i ↦ by
    simpa only [Finset.sum_fn, Pi.smul_def, smul_eq_mul] using hρ γ i)]
  funext τ
  simp only [Pi.pow_apply]
  rw [mul_pow, determinant_pow_twelve_eq_one ρ γ]
  simp

/-- The Wronskian of a holomorphic family covariant under a representation of `SL₂(ℤ)`
has period twelve. -/
theorem periodic_modularWronskian_comp_ofComplex {r : ℕ} (k : ℤ)
    (ρ : SL(2, ℤ) →* GL (Fin r) ℂ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ) :
    Function.Periodic (modularWronskian k F ∘ ofComplex) 12 := by
  apply (UpperHalfPlane.periodic_comp_ofComplex_iff (c := (12 : ℝ))).2
  intro τ
  have hslash := congrFun
    (modularWronskian_slash hF (γ := ModularGroup.T ^ (12 : ℤ)) (fun i ↦ by
      simpa only [Finset.sum_fn, Pi.smul_def, smul_eq_mul] using
        hρ (ModularGroup.T ^ (12 : ℤ)) i)) τ
  have hdet : Matrix.det
      (ρ (ModularGroup.T ^ (12 : ℤ)) : Matrix (Fin r) (Fin r) ℂ) = 1 := by
    rw [zpow_ofNat, map_pow, Units.val_pow_eq_pow_val, Matrix.det_pow,
      determinant_pow_twelve_eq_one]
  rw [TauCeti.ModularForm.slash_T_zpow_apply, hdet, one_mul] at hslash
  simpa using hslash

end TauCeti.GlobalWronskianValence
