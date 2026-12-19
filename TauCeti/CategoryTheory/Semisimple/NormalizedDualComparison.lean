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
