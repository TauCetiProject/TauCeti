/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Semisimple.ScalarComparisons
public import TauCeti.CategoryTheory.Monoidal.Pivotal.SquaredNorm
public import TauCeti.CategoryTheory.Monoidal.Rigid.Linear

/-!
# Natural normalized double-dual comparison

The normalized double-dual isomorphisms on simple classes extend uniquely to a natural
isomorphism. This provides a concrete comparison without an assumed family of isomorphisms.
The extension is natural; monoidal compatibility requires a separate argument.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti

universe v u w

/-- Compatible double-dual inverse maps have the same trace on isomorphic objects. -/
theorem doubleDualTrace_rightAdjointMate_iso
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    {X Y : C} (e : X ≅ Y) (b : (Xᘁ : C)ᘁ ⟶ X) (c : (Yᘁ : C)ᘁ ⟶ Y)
    (h : e.homᘁᘁ ≫ c = b ≫ e.hom) :
    doubleDualTrace (bᘁ) = doubleDualTrace (cᘁ) := by
  have hb : b = e.homᘁᘁ ≫ c ≫ e.inv := by
    rw [← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hb]
  simp only [comp_rightAdjointMate, Category.assoc]
  rw [doubleDualTrace_comm]
  simp only [← Category.assoc, ← comp_rightAdjointMate, Iso.inv_hom_id, rightAdjointMate_id,
    Category.id_comp]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]
  [MonoidalPreadditive C] [RigidCategory C] [IsFiniteSemisimpleCategory C]
  [Simple (𝟙_ C)] (k : Type w) [Field k] [IsAlgClosed k]
  [Linear k C] [MonoidalLinear k C]
  [∀ S : SimpleClasses C, FiniteDimensional k (S.repr ⟶ S.repr)]

local instance doubleDualAdditive : (doubleRightDualFunctor C).Additive :=
  Functor.additive_of_preserves_binary_products (doubleRightDualFunctor C)

local instance simpleEndFiniteDimensional (X : C) [Simple X] : FiniteDimensional k (X ⟶ X) :=
  (CategoryTheory.Linear.homCongr k (SimpleClasses.classOfReprIso X)
    (SimpleClasses.classOfReprIso X)).finiteDimensional

/-- The normalized isomorphisms on simple classes extend to the whole category. -/
@[expose] noncomputable def normalizedDoubleDualNatIso : 𝟭 C ≅ doubleRightDualFunctor C :=
  extendSimpleClassesIso k (fun S ↦ normalizedDoubleDualIso k S.repr)

/-- On each chosen simple representative the comparison has the prescribed normalization. -/
@[simp] theorem normalizedDoubleDualNatIso_hom_app (S : SimpleClasses C) :
    (normalizedDoubleDualNatIso k (C := C)).hom.app S.repr =
      (normalizedDoubleDualIso k S.repr).hom := by
  apply extendSimpleClassesIso_hom_app

/-- Closing the mate of an inverse component at any simple object gives the identity. -/
@[simp] theorem normalizedDoubleDualNatIso_trace (X : C) [Simple X] :
    doubleDualTrace (((normalizedDoubleDualNatIso k (C := C)).inv.app X)ᘁ) =
      𝟙 (𝟙_ C) := by
  let S := SimpleClasses.classOf X
  have h : (normalizedDoubleDualNatIso k (C := C)).app S.repr =
      normalizedDoubleDualIso k S.repr := by
    apply Iso.ext
    exact normalizedDoubleDualNatIso_hom_app k S
  let e := SimpleClasses.classOfReprIso X
  have hn := (normalizedDoubleDualNatIso k (C := C)).inv.naturality e.hom
  change e.homᘁᘁ ≫ (normalizedDoubleDualNatIso k).inv.app X =
    (normalizedDoubleDualNatIso k).inv.app S.repr ≫ e.hom at hn
  rw [← doubleDualTrace_rightAdjointMate_iso e
    ((normalizedDoubleDualNatIso k).inv.app S.repr)
    ((normalizedDoubleDualNatIso k).inv.app X) hn]
  change doubleDualTrace (((normalizedDoubleDualNatIso k (C := C)).app S.repr).invᘁ) = _
  rw [h]
  exact doubleDualTrace_rightAdjointMate_normalizedDoubleDualIso_inv k S.repr

/-- The comparison at every simple object is its existing normalized double-dual isomorphism. -/
theorem normalizedDoubleDualNatIso_app_simple (X : C) [Simple X] :
    (normalizedDoubleDualNatIso k (C := C)).app X = normalizedDoubleDualIso k X :=
  eq_normalizedDoubleDualIso k (X := X) _ (normalizedDoubleDualNatIso_trace k X)

/-- The normalized traces on simple classes determine the whole natural comparison. -/
theorem eq_normalizedDoubleDualNatIso (a : 𝟭 C ≅ doubleRightDualFunctor C)
    (ha : ∀ S : SimpleClasses C, doubleDualTrace ((a.inv.app S.repr)ᘁ) = 𝟙 (𝟙_ C)) :
    a = normalizedDoubleDualNatIso k := by
  apply Iso.ext
  apply natTrans_ext_of_representatives (SimpleClasses.repr (C := C))
    SimpleClasses.classOf (fun S _ ↦ (SimpleClasses.classOfReprIso S).symm)
  intro S
  rw [normalizedDoubleDualNatIso_hom_app]
  exact congrArg Iso.hom (eq_normalizedDoubleDualIso k (X := S.repr) (a.app S.repr) (ha S))

end TauCeti

namespace TauCeti

universe v u w

/-- Taking the right adjoint mate twice preserves the double-dual trace. -/
theorem doubleDualTrace_rightAdjointMate_rightAdjointMate
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    {X : C} (b : X ⟶ (Xᘁ : C)ᘁ) :
    doubleDualTrace (bᘁᘁ) = doubleDualTrace b := by
  simpa using (doubleDualTrace_comm b (𝟙 ((Xᘁ : C)ᘁ))).symm

/-- Taking inverse mates gives the double-dual comparison on the right dual. -/
@[expose] noncomputable def doubleDualIsoOnRightDual
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    {X : C} (a : X ≅ (Xᘁ : C)ᘁ) : (Xᘁ : C) ≅ ((Xᘁ : C)ᘁ : C)ᘁ :=
  ((rightDualFunctor C).mapIso a).unmop.unop.symm

/-- The forward comparison on the right dual is the mate of the inverse comparison. -/
@[simp] theorem doubleDualIsoOnRightDual_hom
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    {X : C} (a : X ≅ (Xᘁ : C)ᘁ) : (doubleDualIsoOnRightDual a).hom = a.invᘁ := rfl

/-- The inverse comparison on the right dual is the mate of the forward comparison. -/
@[simp] theorem doubleDualIsoOnRightDual_inv
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    {X : C} (a : X ≅ (Xᘁ : C)ᘁ) : (doubleDualIsoOnRightDual a).inv = a.homᘁ := rfl

/-- The comparison induced on the right dual has the same squared norm. -/
theorem squaredNorm_doubleDualIsoOnRightDual
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    {X : C} (a : X ≅ (Xᘁ : C)ᘁ) : squaredNorm (doubleDualIsoOnRightDual a) = squaredNorm a := by
  rw [squaredNorm_def, doubleDualIsoOnRightDual_hom, doubleDualIsoOnRightDual_inv,
    doubleDualTrace_rightAdjointMate_rightAdjointMate, squaredNorm_def, scalar_comm]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]
  [MonoidalPreadditive C] [RigidCategory C] [IsFiniteSemisimpleCategory C]
  [Simple (𝟙_ C)] (k : Type w) [Field k] [IsAlgClosed k]
  [Linear k C] [MonoidalLinear k C]
  [∀ S : SimpleClasses C, FiniteDimensional k (S.repr ⟶ S.repr)]

local instance normalizedDualTraceSimpleEndFiniteDimensional (X : C) [Simple X] :
    FiniteDimensional k (X ⟶ X) :=
  (CategoryTheory.Linear.homCongr k (SimpleClasses.classOfReprIso X)
    (SimpleClasses.classOfReprIso X)).finiteDimensional

include k in
omit [IsFiniteSemisimpleCategory C] [Simple (𝟙_ C)] in
/-- Every double-dual comparison on a simple right dual has the same squared norm as
any comparison on the original simple object. -/
theorem squaredNorm_rightDual_comparison (X : C) [Simple X]
    (a : X ≅ (Xᘁ : C)ᘁ) (b : (Xᘁ : C) ≅ ((Xᘁ : C)ᘁ : C)ᘁ) :
    squaredNorm b = squaredNorm a := by
  calc
    squaredNorm b = squaredNorm (doubleDualIsoOnRightDual a) :=
      squaredNorm_congr k (bijective_algebraMap_end_of_simple k (Xᘁ : C)).2 _ _
    _ = squaredNorm a := squaredNorm_doubleDualIsoOnRightDual a

/-- Normalized comparisons on a simple object and its right dual have the same squared norm. -/
@[simp] theorem squaredNorm_normalizedDoubleDualIso_rightDual (X : C) [Simple X] :
    squaredNorm (normalizedDoubleDualIso k (Xᘁ : C)) =
      squaredNorm (normalizedDoubleDualIso k X) :=
  squaredNorm_rightDual_comparison k X _ _

/-- The natural normalized comparison has the same squared norm on simple right duals. -/
@[simp] theorem squaredNorm_normalizedDoubleDualNatIso_rightDual (X : C) [Simple X] :
    squaredNorm ((normalizedDoubleDualNatIso k (C := C)).app (Xᘁ : C)) =
      squaredNorm ((normalizedDoubleDualNatIso k (C := C)).app X) :=
  squaredNorm_rightDual_comparison k X _ _

/-- The forward traces of normalized comparisons agree on a simple object and its right dual. -/
@[simp] theorem doubleDualTrace_normalizedDoubleDualIso_rightDual (X : C) [Simple X] :
    doubleDualTrace (normalizedDoubleDualIso k (Xᘁ : C)).hom =
      doubleDualTrace (normalizedDoubleDualIso k X).hom := by
  have h := squaredNorm_normalizedDoubleDualIso_rightDual k X
  rw [squaredNorm_def, squaredNorm_def,
    doubleDualTrace_rightAdjointMate_normalizedDoubleDualIso_inv,
    doubleDualTrace_rightAdjointMate_normalizedDoubleDualIso_inv,
    Category.comp_id, Category.comp_id] at h
  exact h

/-- The forward traces of the natural normalized comparison agree on a simple object and
its right dual. -/
@[simp] theorem doubleDualTrace_normalizedDoubleDualNatIso_rightDual (X : C) [Simple X] :
    doubleDualTrace ((normalizedDoubleDualNatIso k (C := C)).hom.app (Xᘁ : C)) =
      doubleDualTrace ((normalizedDoubleDualNatIso k (C := C)).hom.app X) := by
  change doubleDualTrace (((normalizedDoubleDualNatIso k (C := C)).app (Xᘁ : C)).hom) =
    doubleDualTrace (((normalizedDoubleDualNatIso k (C := C)).app X).hom)
  rw [normalizedDoubleDualNatIso_app_simple, normalizedDoubleDualNatIso_app_simple]
  exact doubleDualTrace_normalizedDoubleDualIso_rightDual k X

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
