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

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]
  [MonoidalPreadditive C] [RigidCategory C] [IsFiniteSemisimpleCategory C]
  [Simple (𝟙_ C)] (k : Type w) [Field k] [IsAlgClosed k]
  [Linear k C] [MonoidalLinear k C]
  [∀ S : SimpleClasses C, FiniteDimensional k (S.repr ⟶ S.repr)]

local instance doubleDualAdditive : (doubleRightDualFunctor C).Additive :=
  Functor.additive_of_preserves_binary_products (doubleRightDualFunctor C)

local instance unitEndFiniteDimensional : FiniteDimensional k (𝟙_ C ⟶ 𝟙_ C) :=
  (CategoryTheory.Linear.homCongr k (SimpleClasses.classOfReprIso (𝟙_ C))
    (SimpleClasses.classOfReprIso (𝟙_ C))).finiteDimensional

/-- The normalized isomorphisms on simple classes extend to the whole category. -/
@[expose] noncomputable def normalizedDoubleDualNatIso : 𝟭 C ≅ doubleRightDualFunctor C :=
  extendSimpleClassesIso k (fun S ↦ normalizedDoubleDualIso k S.repr)

/-- On each chosen simple representative the comparison has the prescribed normalization. -/
@[simp] theorem normalizedDoubleDualNatIso_hom_app (S : SimpleClasses C) :
    (normalizedDoubleDualNatIso k (C := C)).hom.app S.repr =
      (normalizedDoubleDualIso k S.repr).hom := by
  apply extendSimpleClassesIso_hom_app

/-- Closing the mate of an inverse simple component gives the identity of the unit. -/
@[simp] theorem normalizedDoubleDualNatIso_trace (S : SimpleClasses C) :
    doubleDualTrace (((normalizedDoubleDualNatIso k (C := C)).inv.app S.repr)ᘁ) =
      𝟙 (𝟙_ C) := by
  have h : (normalizedDoubleDualNatIso k (C := C)).app S.repr =
      normalizedDoubleDualIso k S.repr := by
    apply Iso.ext
    exact normalizedDoubleDualNatIso_hom_app k S
  change doubleDualTrace (((normalizedDoubleDualNatIso k (C := C)).app S.repr).invᘁ) = _
  rw [h]
  exact doubleDualTrace_rightAdjointMate_normalizedDoubleDualIso_inv k S.repr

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
