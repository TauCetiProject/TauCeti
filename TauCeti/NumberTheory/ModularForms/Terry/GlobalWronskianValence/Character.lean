/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.GlobalWronskianValence.ActualJets
public import TauCeti.NumberTheory.Modular.Abelianization

/-!
# The determinant character of an actual modular representation

The determinant multiplier is obtained from the supplied representation itself.  The native
abelianization of `SL₂(ℤ)` then kills it after the twelfth power; no finite-image or separately
supplied character-order hypothesis is used.
-/

public noncomputable section

open Matrix UpperHalfPlane
open scoped BigOperators Manifold MatrixGroups ModularForm

namespace TauCeti.GlobalWronskianValence

/-- The determinant character induced by an actual finite-dimensional representation. -/
def determinantCharacter {r : ℕ} (ρ : SL(2, ℤ) →* GL (Fin r) ℂ) : SL(2, ℤ) →* ℂˣ :=
  Matrix.GeneralLinearGroup.det.comp ρ

@[simp] theorem determinantCharacter_apply {r : ℕ} (ρ : SL(2, ℤ) →* GL (Fin r) ℂ)
    (γ : SL(2, ℤ)) :
    ((determinantCharacter ρ γ : ℂˣ) : ℂ) =
      Matrix.det (ρ γ : Matrix (Fin r) (Fin r) ℂ) := by
  exact Matrix.GeneralLinearGroup.val_det_apply (ρ γ)

/-- Every value of the actual determinant character has order dividing twelve. -/
theorem determinantCharacter_pow_twelve_eq_one {r : ℕ}
    (ρ : SL(2, ℤ) →* GL (Fin r) ℂ) (γ : SL(2, ℤ)) :
    determinantCharacter ρ γ ^ 12 = 1 :=
  ModularGroup.apply_pow_twelve_eq_one (determinantCharacter ρ) γ

/-- Scalar form of character killing, ready for the twelfth power of the actual Wronskian. -/
theorem determinant_pow_twelve_eq_one {r : ℕ}
    (ρ : SL(2, ℤ) →* GL (Fin r) ℂ) (γ : SL(2, ℤ)) :
    Matrix.det (ρ γ : Matrix (Fin r) (Fin r) ℂ) ^ 12 = 1 := by
  have h := congrArg (fun u : ℂˣ => (u : ℂ))
    (determinantCharacter_pow_twelve_eq_one ρ γ)
  simpa using h

/-- The twelfth power of the actual Wronskian has trivial multiplier. -/
theorem wronskian_pow_twelve_slash {r : ℕ} (k : ℤ)
    (ρ : SL(2, ℤ) →* GL (Fin r) ℂ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ)
    (γ : SL(2, ℤ)) :
    (wronskian k F ^ 12) ∣[12 * totalWeight r k] γ = wronskian k F ^ 12 := by
  change (wronskian k F ^ (12 : ℕ)) ∣[((12 : ℕ) : ℤ) * totalWeight r k] γ = _
  rw [ModularForm.pow_slash_SL2]
  rw [wronskian_slash k ρ F hF hρ γ]
  funext τ
  simp only [Pi.pow_apply]
  rw [mul_pow, determinant_pow_twelve_eq_one ρ γ]
  simp

/-- The actual Wronskian itself has period twelve.  This uses the native determinant
character bound at `T`, rather than assuming a period for the original determinant. -/
theorem wronskian_periodic_twelve {r : ℕ} (k : ℤ)
    (ρ : SL(2, ℤ) →* GL (Fin r) ℂ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ) :
    Function.Periodic (wronskian k F ∘ ofComplex) 12 := by
  apply (UpperHalfPlane.periodic_comp_ofComplex_iff (c := (12 : ℝ))).2
  intro τ
  have hslash := congrFun
    (wronskian_slash k ρ F hF hρ (ModularGroup.T ^ (12 : ℤ))) τ
  have hdet : Matrix.det
      (ρ (ModularGroup.T ^ (12 : ℤ)) : Matrix (Fin r) (Fin r) ℂ) = 1 := by
    change ((determinantCharacter ρ (ModularGroup.T ^ (12 : ℤ)) : ℂˣ) : ℂ) = 1
    have h := congrArg (fun u : ℂˣ => (u : ℂ))
      (determinantCharacter_pow_twelve_eq_one ρ ModularGroup.T)
    simpa [map_pow] using h
  rw [ModularForm.SL_slash_apply, UpperHalfPlane.modular_T_zpow_smul] at hslash
  let g : SL(2, ℝ) := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)
    (ModularGroup.T ^ (12 : ℤ))
  have hTmap : (g : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 12; 0, 1] := by
    change ((ModularGroup.T ^ (12 : ℤ) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).map
      (Int.castRingHom ℝ) = _
    rw [ModularGroup.coe_T_zpow]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  have hdenom : denom (Matrix.SpecialLinearGroup.toGL g) (τ : ℂ) = 1 := by
    unfold denom
    change (((g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) * (τ : ℂ) +
      ((g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℂ)) = 1
    rw [hTmap]
    norm_num
  change wronskian k F ((12 : ℝ) +ᵥ τ) *
      denom (Matrix.SpecialLinearGroup.toGL g) (τ : ℂ) ^ (-totalWeight r k) =
    Matrix.det (ρ (ModularGroup.T ^ (12 : ℤ)) : Matrix (Fin r) (Fin r) ℂ) *
      wronskian k F τ at hslash
  rw [hdenom] at hslash
  rw [_root_.one_zpow, mul_one, hdet, one_mul] at hslash
  exact hslash

end TauCeti.GlobalWronskianValence
