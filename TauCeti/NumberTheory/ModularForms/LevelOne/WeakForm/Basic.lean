/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.WeaklyHolomorphic
public import TauCeti.NumberTheory.ModularForms.WeakForm.PrincipalPart

/-!
# Level-one weak forms

On the existing generic carrier `weakFormCarrier ⊤ k`, polynomials act through evaluation at
the modular invariant `j`, using `isWeakForm_j`. This gives the natural `ℂ[j]`-module
structure on level-one weak forms.
-/

public noncomputable section

open Polynomial UpperHalfPlane ModularForm ModularFormClass EisensteinSeries
open scoped MatrixGroups

namespace TauCeti.ModularForm

/-- Polynomials act on weak forms by multiplication with their evaluations at `j`. -/
instance : SMul ℂ[X] (weakFormCarrier ⊤ k) where
  smul P f := ⟨(fun τ ↦ aeval (j τ) P) * (f : ℍ → ℂ),
    (mem_weakFormCarrier_iff ⊤ k _).mpr (show IsWeakForm ⊤ k
      ((fun τ ↦ aeval (j τ) P) * (f : ℍ → ℂ)) from by
      have hf := (mem_weakFormCarrier_iff ⊤ k _).mp f.property
      rw [← aeval_pi_apply j P]
      convert (isWeakForm_j.aeval P).mul hf using 1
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

/-- Restricting the polynomial action along constant polynomials gives the complex scalar action. -/
instance : IsScalarTower ℂ ℂ[X] (weakFormCarrier ⊤ k) where
  smul_assoc c P f := by
    ext τ
    simp [Polynomial.smul_eq_C_mul, mul_assoc]

end TauCeti.ModularForm
