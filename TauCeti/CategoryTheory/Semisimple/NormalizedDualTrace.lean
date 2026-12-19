/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Semisimple.NormalizedDualComparison

/-!
# Normalized comparisons on dual objects

The trace of a double-dual comparison determines the normalized comparison on its right dual.
This gives an explicit dual compatibility formula for the natural normalized comparison.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti

universe v u w

/-- Taking the right adjoint mate twice preserves the double-dual trace. -/
theorem doubleDualTrace_rightAdjointMate_rightAdjointMate
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    {X : C} (b : X ⟶ (Xᘁ : C)ᘁ) :
    doubleDualTrace (bᘁᘁ) = doubleDualTrace b := by
  simpa using (doubleDualTrace_comm b (𝟙 ((Xᘁ : C)ᘁ))).symm

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]
  [MonoidalPreadditive C] [RigidCategory C] [IsFiniteSemisimpleCategory C]
  [Simple (𝟙_ C)] (k : Type w) [Field k] [IsAlgClosed k]
  [Linear k C] [MonoidalLinear k C]
  [∀ S : SimpleClasses C, FiniteDimensional k (S.repr ⟶ S.repr)]

local instance normalizedDualTraceSimpleEndFiniteDimensional (X : C) [Simple X] : FiniteDimensional k (X ⟶ X) :=
  (CategoryTheory.Linear.homCongr k (SimpleClasses.classOfReprIso X)
    (SimpleClasses.classOfReprIso X)).finiteDimensional

/-- The trace scalar of an isomorphism out of a simple object is nonzero. -/
theorem doubleDualTrace_scalar_ne_zero (X : C) [Simple X]
    (a : X ≅ (Xᘁ : C)ᘁ) (γ : k) (hγ : doubleDualTrace a.hom = γ • 𝟙 (𝟙_ C)) :
    γ ≠ 0 := by
  intro h
  have hiso := isIso_doubleDualTrace k a.hom
  rw [h, zero_smul] at hγ
  exact (isIso_iff_ne_zero _).mp hiso hγ

/-- The trace scalar of a comparison rescales its inverse mate to the normalized comparison
on the right dual. -/
theorem normalizedDoubleDualIso_rightDual_hom_of_trace (X : C) [Simple X]
    (a : X ≅ (Xᘁ : C)ᘁ) (γ : k) (hγ : doubleDualTrace a.hom = γ • 𝟙 (𝟙_ C)) :
    (normalizedDoubleDualIso k (Xᘁ : C)).hom = γ • a.invᘁ := by
  have hγ0 := doubleDualTrace_scalar_ne_zero k X a γ hγ
  let b : (Xᘁ : C) ≅ ((Xᘁ : C)ᘁ : C)ᘁ :=
    { hom := γ • a.invᘁ
      inv := γ⁻¹ • a.homᘁ
      hom_inv_id := by
        simp [← comp_rightAdjointMate, smul_smul, hγ0]
      inv_hom_id := by
        simp [← comp_rightAdjointMate, smul_smul, hγ0] }
  have hb : b = normalizedDoubleDualIso k (Xᘁ : C) := by
    apply eq_normalizedDoubleDualIso k
    change doubleDualTrace ((γ⁻¹ • a.homᘁ)ᘁ) = _
    simp [rightAdjointMate_smul, doubleDualTrace_rightAdjointMate_rightAdjointMate, hγ,
      smul_smul, hγ0]
  exact (congrArg Iso.hom hb).symm

/-- The natural normalized comparison has the same explicit formula on a simple right dual. -/
theorem normalizedDoubleDualNatIso_hom_app_rightDual_of_trace (X : C) [Simple X]
    (a : X ≅ (Xᘁ : C)ᘁ) (γ : k) (hγ : doubleDualTrace a.hom = γ • 𝟙 (𝟙_ C)) :
    (normalizedDoubleDualNatIso k (C := C)).hom.app (Xᘁ : C) = γ • a.invᘁ := by
  change ((normalizedDoubleDualNatIso k (C := C)).app (Xᘁ : C)).hom = _
  rw [normalizedDoubleDualNatIso_app_simple]
  exact normalizedDoubleDualIso_rightDual_hom_of_trace k X a γ hγ

/-- A unique nonzero trace scalar describes dual compatibility of the natural normalized
comparison on every simple object. -/
theorem normalizedDoubleDualNatIso_rightDual_trace_compatibility (X : C) [Simple X] :
    ∃! γ : k, γ ≠ 0 ∧
      doubleDualTrace ((normalizedDoubleDualNatIso k (C := C)).hom.app X) =
        γ • 𝟙 (𝟙_ C) ∧
      (normalizedDoubleDualNatIso k (C := C)).hom.app (Xᘁ : C) =
        γ • ((normalizedDoubleDualNatIso k (C := C)).inv.app X)ᘁ := by
  let a := (normalizedDoubleDualNatIso k (C := C)).app X
  obtain ⟨γ, hγ⟩ := endomorphism_simple_eq_smul_id k (doubleDualTrace a.hom)
  refine ⟨γ, ⟨doubleDualTrace_scalar_ne_zero k X a γ hγ.symm, hγ.symm,
    normalizedDoubleDualNatIso_hom_app_rightDual_of_trace k X a γ hγ.symm⟩, ?_⟩
  intro δ hδ
  exact smul_left_injective k (id_ne_zero (𝟙_ C)) (hδ.2.1.symm.trans hγ.symm)

end TauCeti
