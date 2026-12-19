/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Semisimple.NormalizedDualComparison

/-!
# Trace-balanced fourth-dual comparisons

Normalized comparisons on a simple object and its right dual determine an isomorphism
to its fourth right dual. Its inverse balances the two double-dual traces.
This construction does not yet identify a monoidal Radford comparison.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti

universe v u w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]
  [MonoidalPreadditive C] [RigidCategory C] [IsFiniteSemisimpleCategory C]
  [Simple (𝟙_ C)] (k : Type w) [Field k] [IsAlgClosed k]
  [Linear k C] [MonoidalLinear k C]
  [∀ S : SimpleClasses C, FiniteDimensional k (S.repr ⟶ S.repr)]

local instance fourthDualSimpleEndFiniteDimensional (X : C) [Simple X] :
    FiniteDimensional k (X ⟶ X) :=
  (CategoryTheory.Linear.homCongr k (SimpleClasses.classOfReprIso X)
    (SimpleClasses.classOfReprIso X)).finiteDimensional

/-- The inverse normalized comparison on the right dual has the reciprocal trace scalar. -/
theorem normalizedDoubleDualIso_rightDual_inv_of_trace (X : C) [Simple X]
    (a : X ≅ (Xᘁ : C)ᘁ) (γ : k) (hγ : doubleDualTrace a.hom = γ • 𝟙 (𝟙_ C)) :
    (normalizedDoubleDualIso k (Xᘁ : C)).inv = γ⁻¹ • a.homᘁ := by
  have hγ0 := doubleDualTrace_scalar_ne_zero k X a γ hγ
  apply (cancel_mono (normalizedDoubleDualIso k (Xᘁ : C)).hom).1
  rw [Iso.inv_hom_id, normalizedDoubleDualIso_rightDual_hom_of_trace k X a γ hγ]
  simp [← comp_rightAdjointMate, smul_smul, hγ0]

/-- The normalized comparison followed by the inverse mate of the dual comparison. -/
@[expose] noncomputable def traceBalancedFourthDualIso (X : C) [Simple X] :
    X ≅ (((Xᘁ : C)ᘁ : C)ᘁ : C)ᘁ :=
  normalizedDoubleDualIso k X ≪≫
    doubleDualIsoOnRightDual (normalizedDoubleDualIso k (Xᘁ : C))

/-- The forward fourth-dual comparison is a composite of two normalized comparisons. -/
@[simp] theorem traceBalancedFourthDualIso_hom (X : C) [Simple X] :
    (traceBalancedFourthDualIso k X).hom =
      (normalizedDoubleDualIso k X).hom ≫ (normalizedDoubleDualIso k (Xᘁ : C)).invᘁ := rfl

/-- The inverse fourth-dual comparison is the opposite composite of their inverses. -/
@[simp] theorem traceBalancedFourthDualIso_inv (X : C) [Simple X] :
    (traceBalancedFourthDualIso k X).inv =
      (normalizedDoubleDualIso k (Xᘁ : C)).homᘁ ≫ (normalizedDoubleDualIso k X).inv := rfl

/-- The fourth-dual comparison divides the square of the normalized comparison by its trace. -/
theorem traceBalancedFourthDualIso_hom_of_trace (X : C) [Simple X] (γ : k)
    (hγ : doubleDualTrace (normalizedDoubleDualIso k X).hom = γ • 𝟙 (𝟙_ C)) :
    (traceBalancedFourthDualIso k X).hom =
      γ⁻¹ • ((normalizedDoubleDualIso k X).hom ≫ (normalizedDoubleDualIso k X).homᘁᘁ) := by
  rw [traceBalancedFourthDualIso_hom,
    normalizedDoubleDualIso_rightDual_inv_of_trace k X _ γ hγ,
    rightAdjointMate_smul, Linear.comp_smul]

/-- The inverse fourth-dual comparison multiplies the inverse square by the trace. -/
theorem traceBalancedFourthDualIso_inv_of_trace (X : C) [Simple X] (γ : k)
    (hγ : doubleDualTrace (normalizedDoubleDualIso k X).hom = γ • 𝟙 (𝟙_ C)) :
    (traceBalancedFourthDualIso k X).inv =
      γ • ((normalizedDoubleDualIso k X).invᘁᘁ ≫ (normalizedDoubleDualIso k X).inv) := by
  rw [traceBalancedFourthDualIso_inv,
    normalizedDoubleDualIso_rightDual_hom_of_trace k X _ γ hγ,
    rightAdjointMate_smul, Linear.smul_comp]

/-- Transporting the double dual of any comparison back along the fourth-dual inverse
balances its trace with the trace of its right adjoint mate. -/
theorem traceBalancedFourthDualIso_trace (X : C) [Simple X] (f : X ⟶ (Xᘁ : C)ᘁ) :
    doubleDualTrace ((fᘁᘁ ≫ (traceBalancedFourthDualIso k X).inv)ᘁ) =
      doubleDualTrace f := by
  let a := normalizedDoubleDualIso k X
  obtain ⟨γ, hγ⟩ := endomorphism_simple_eq_smul_id k (doubleDualTrace a.hom)
  obtain ⟨r, hr⟩ := endomorphism_simple_eq_smul_id k (f ≫ a.inv)
  have hf : f = r • a.hom := by
    rw [← Category.comp_id f, ← a.inv_hom_id, ← Category.assoc, ← hr,
      Linear.smul_comp, Category.id_comp]
  rw [hf, traceBalancedFourthDualIso_inv_of_trace k X γ hγ.symm]
  simp [rightAdjointMate_smul, ← Category.assoc, ← comp_rightAdjointMate,
    doubleDualTrace_rightAdjointMate_normalizedDoubleDualIso_inv, hγ.symm, a,
    smul_smul, mul_comm]

end TauCeti
