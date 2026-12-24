/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
public import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs
public import TauCeti.NumberTheory.ModularForms.WeakForm.PrincipalPart

/-!
# Level-one weak forms

This file provides the basic level-one weak forms. On the existing generic carrier
`weakFormCarrier ⊤ k`, polynomials act through evaluation at the modular invariant `j`, giving
the natural `ℂ[j]`-module structure.
-/

public noncomputable section

open Polynomial UpperHalfPlane ModularForm ModularFormClass EisensteinSeries
open scoped MatrixGroups

namespace TauCeti.ModularForm

/-- The level-one Eisenstein series `E₄` as a weak form. -/
theorem isWeakForm_E₄ : IsWeakForm ⊤ 4 E₄ := by
  have hmap : Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ)
      (⊤ : Subgroup SL(2, ℤ)) = 𝒮ℒ := Subgroup.map_top _
  let _ : ModularFormClass (ModularForm 𝒮ℒ 4)
      (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) (⊤ : Subgroup SL(2, ℤ))) 4 :=
    hmap.symm ▸ (inferInstance : ModularFormClass (ModularForm 𝒮ℒ 4) 𝒮ℒ 4)
  exact ModularFormClass.isWeakForm (Γ := (⊤ : Subgroup SL(2, ℤ))) E₄

/-- The level-one Eisenstein series `E₆` as a weak form. -/
theorem isWeakForm_E₆ : IsWeakForm ⊤ 6 E₆ := by
  have hmap : Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ)
      (⊤ : Subgroup SL(2, ℤ)) = 𝒮ℒ := Subgroup.map_top _
  let _ : ModularFormClass (ModularForm 𝒮ℒ 6)
      (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) (⊤ : Subgroup SL(2, ℤ))) 6 :=
    hmap.symm ▸ (inferInstance : ModularFormClass (ModularForm 𝒮ℒ 6) 𝒮ℒ 6)
  exact ModularFormClass.isWeakForm (Γ := (⊤ : Subgroup SL(2, ℤ))) E₆

end TauCeti.ModularForm

namespace Polynomial

open TauCeti TauCeti.ModularForm

/-- A polynomial in `j` is a level-one weak form of weight zero. -/
theorem isWeakForm_aeval_j (P : ℂ[X]) : IsWeakForm ⊤ 0 (fun τ ↦ aeval (j τ) P) := by
  have hj : IsWeakForm ⊤ 0 j := by
    have hE4cube : IsWeakForm ⊤ 12 (fun τ : ℍ ↦ E₄ τ ^ 3) := by
      convert isWeakForm_E₄.pow 3 using 1
      norm_num
    convert hE4cube.mul (isWeakForm_discriminant_zpow (-1)) using 1
    · norm_num
    · funext τ
      rw [j_apply]
      simp [div_eq_mul_inv]
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
      convert hp.add hq using 1
      funext τ
      simp only [map_add, Pi.add_apply]
  | monomial n a =>
      convert (hj.pow n).smul a using 1
      · ring
      · ext τ
        simp

end Polynomial

namespace TauCeti.ModularForm

/-- Polynomials act on weak forms by multiplication with their evaluations at `j`. -/
instance : SMul ℂ[X] (weakFormCarrier ⊤ k) where
  smul P f := ⟨(fun τ ↦ aeval (j τ) P) * (f : ℍ → ℂ),
    (mem_weakFormCarrier_iff ⊤ k _).mpr (show IsWeakForm ⊤ k
      ((fun τ ↦ aeval (j τ) P) * (f : ℍ → ℂ)) from by
      have hf := (mem_weakFormCarrier_iff ⊤ k _).mp f.property
      convert (Polynomial.isWeakForm_aeval_j P).mul hf using 1
      ring)⟩

/-- Evaluation formula for the polynomial action on level-one weak forms. -/
@[simp] theorem smul_weakFormCarrier_apply {k : ℤ} (P : ℂ[X])
    (f : weakFormCarrier ⊤ k) (τ : ℍ) :
    ((P • f : weakFormCarrier ⊤ k) : ℍ → ℂ) τ =
      aeval (j τ) P * ((f : ℍ → ℂ) τ) := rfl

/-- The natural `ℂ[j]`-module structure on weak forms, presented as a `ℂ[X]`-module. -/
instance : Module ℂ[X] (weakFormCarrier ⊤ k) where
  one_smul f := by
    ext τ
    simp
  mul_smul P Q f := by
    ext τ
    simp [mul_assoc]
  smul_zero P := by
    ext τ
    simp
  smul_add P f g := by
    ext τ
    simp [mul_add]
  add_smul P Q f := by
    ext τ
    simp [add_mul]
  zero_smul f := by
    ext τ
    simp

end TauCeti.ModularForm
