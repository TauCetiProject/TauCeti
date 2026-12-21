/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Restrict
public import TauCeti.CategoryTheory.Monoidal.Braided.Balanced.Basic
public import TauCeti.CategoryTheory.Monoidal.Braided.Centralizer
public import TauCeti.CategoryTheory.Monoidal.Mod.Basic
public import TauCeti.CategoryTheory.Monoidal.Mod.Free.Right

/-!
# Local right modules in a braided monoidal category

Let `A` be a monoid object in a braided monoidal category `C`. As in
`TauCeti.CategoryTheory.Monoidal.Mod.OneSided`, right `A`-modules are objects of
`Mod Cᴹᵒᵖ (mop A)`. A right module `M` with action `r : M ⊗ A ⟶ M` is *local* if the double
braiding of `M` with `A` is absorbed by the action: `(β_ M A).hom ≫ (β_ A M).hom ≫ r = r`.
Equivalently, the two left actions `A ⊗ M ⟶ M` obtained from `r` using the braiding and the
inverse braiding agree. Kirillov and Ostrik use left modules; their convention is recovered from the
left action `(β_ A M).hom ≫ r`.

## Main definitions

* `TauCeti.isLocalRightMod A`: local right `A`-modules, as a property of objects of
  `Mod Cᴹᵒᵖ (mop A)`.
* `TauCeti.freeLocalRightMod`: the free right module functor, from the centralizer of `A` to local
  modules.
* `TauCeti.localRightModForget`: the forgetful functor from local modules to the centralizer of `A`,
  when every local module centralizes `A`.
* `TauCeti.freeLocalRightModAdjunction`: these two functors are adjoint.

## Main results

* `TauCeti.isLocalRightMod_iff_isModHom_twist`: in a balanced category, if the twist of `A` is
  trivial then a right module is local if and only if its twist is a morphism of modules.
* `TauCeti.isLocalRightMod_free_iff`: if `A` is local as a module over itself, then the free right
  module on `X` is local if and only if `X` centralizes `A`. The hypothesis holds if `A` is
  commutative (`TauCeti.isLocalRightMod_regular`), or if the twist of `A` is trivial
  (`TauCeti.isLocalRightMod_regular_of_twist`).

## References

* [A. Kirillov Jr., V. Ostrik, *On a q-analogue of the McKay correspondence and the ADE
  classification of sl₂ conformal field theories*](https://arxiv.org/abs/math/0101219),
  Definition 1.8 and Theorem 1.17
-/

public section

universe v u

open CategoryTheory MonoidalCategory MonoidalOpposite MonObj BraidedCategory

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  (A : C) [MonObj A]

/-- A right `A`-module is local if its action absorbs the double braiding with `A`. -/
def isLocalRightMod : ObjectProperty (Mod Cᴹᵒᵖ (mop A)) := fun M ↦
  (β_ (unmop M.X) A).hom ≫ (β_ A (unmop M.X)).hom ≫ M.mod.smul.unmop = M.mod.smul.unmop

variable {A}

/-- Locality of a right module, in terms of its action in `C`. -/
theorem isLocalRightMod_iff {M : Mod Cᴹᵒᵖ (mop A)} : isLocalRightMod A M ↔
    (β_ (unmop M.X) A).hom ≫ (β_ A (unmop M.X)).hom ≫ M.mod.smul.unmop = M.mod.smul.unmop :=
  Iff.rfl

/-- A right module is local if and only if the left actions of `A` defined by the braiding and by
the inverse braiding agree. -/
theorem isLocalRightMod_iff_braiding_eq_braiding_inv {M : Mod Cᴹᵒᵖ (mop A)} : isLocalRightMod A M ↔
    (β_ A (unmop M.X)).hom ≫ M.mod.smul.unmop =
      (β_ (unmop M.X) A).inv ≫ M.mod.smul.unmop := by
  rw [isLocalRightMod_iff, Iso.eq_inv_comp]

instance : (isLocalRightMod A).IsClosedUnderIsomorphisms where
  of_iso {M N} e h := by
    have he : M.mod.smul.unmop ≫ e.hom.hom.unmop = e.hom.hom.unmop ▷ A ≫ N.mod.smul.unmop :=
      congrArg Quiver.Hom.unmop e.hom.isModHom.smul_hom
    have : IsIso e.hom.hom.unmop :=
      inferInstanceAs (IsIso ((Mod.forget (mop A) ⋙ unmopFunctor C).map e.hom))
    rw [isLocalRightMod_iff] at h ⊢
    rw [← cancel_epi (e.hom.hom.unmop ▷ A), braiding_comp_braiding_naturality_left_assoc, ← he,
      reassoc_of% h]

/-- The regular module is local if and only if multiplication absorbs the double braiding of `A`
with itself. -/
theorem isLocalRightMod_regular_iff : isLocalRightMod A (Mod.regular (mop A)) ↔
    (β_ A A).hom ≫ (β_ A A).hom ≫ μ[A] = μ[A] :=
  Iff.rfl

variable (A) in
/-- A commutative monoid object is local as a module over itself. -/
theorem isLocalRightMod_regular [IsCommMonObj A] : isLocalRightMod A (Mod.regular (mop A)) := by
  simp [isLocalRightMod_regular_iff]

/-- A free right module can only be local if its generators centralize `A`. -/
theorem braidedCentralizer_of_isLocalRightMod_free {X : C}
    (h : isLocalRightMod A ((mopFunctor C ⋙ freeMod (mop A)).obj X)) : braidedCentralizer A X := by
  have h' : (β_ (X ⊗ A) A).hom ≫ (β_ A (X ⊗ A)).hom ≫ (α_ X A A).hom ≫ X ◁ μ[A] =
      (α_ X A A).hom ≫ X ◁ μ[A] := by
    simpa only [isLocalRightMod_iff, ← freeMod_mop_smul_unmop] using! h
  -- Restrict the action along the generators `X ⟶ X ⊗ A`.
  have hu : ((ρ_ X).inv ≫ X ◁ η[A]) ▷ A ≫ (α_ X A A).hom ≫ X ◁ μ[A] = 𝟙 (X ⊗ A) := by
    simp [← whiskerLeft_comp]
  rw [braidedCentralizer_iff]
  calc
    _ = ((ρ_ X).inv ≫ X ◁ η[A]) ▷ A ≫ (β_ (X ⊗ A) A).hom ≫ (β_ A (X ⊗ A)).hom ≫
        (α_ X A A).hom ≫ X ◁ μ[A] := by
      rw [braiding_comp_braiding_naturality_left_assoc, hu, Category.comp_id]
    _ = 𝟙 _ := by rw [h', hu]

/-- If `A` is local as a module over itself, the free right module on `X` is local if and only if
`X` centralizes `A`. -/
theorem isLocalRightMod_free_iff (hA : isLocalRightMod A (Mod.regular (mop A))) {X : C} :
    isLocalRightMod A ((mopFunctor C ⋙ freeMod (mop A)).obj X) ↔ braidedCentralizer A X := by
  refine ⟨braidedCentralizer_of_isLocalRightMod_free, fun h ↦ ?_⟩
  rw [braidedCentralizer_iff] at h
  rw [isLocalRightMod_regular_iff] at hA
  have h' : (β_ (X ⊗ A) A).hom ≫ (β_ A (X ⊗ A)).hom ≫ (α_ X A A).hom ≫ X ◁ μ[A] =
      (α_ X A A).hom ≫ X ◁ μ[A] := by
    simp [braiding_tensor_left_hom, braiding_tensor_right_hom, ← comp_whiskerRight_assoc, h,
      ← whiskerLeft_comp, hA]
  simpa only [isLocalRightMod_iff, ← freeMod_mop_smul_unmop] using! h'

section Balanced

open BalancedCategory

variable [BalancedCategory C]

/-- A monoid object with trivial twist is local as a module over itself. -/
theorem isLocalRightMod_regular_of_twist (hA : twist.hom.app A = 𝟙 A) :
    isLocalRightMod A (Mod.regular (mop A)) := by
  have h := (twist (C := C)).hom.naturality μ[A]
  rw [isLocalRightMod_regular_iff]
  simpa [twist_tensor, hA] using h.symm

/-- If the twist of `A` is trivial, a right `A`-module is local if and only if its twist is a
morphism of modules. -/
theorem isLocalRightMod_iff_isModHom_twist (hA : twist.hom.app A = 𝟙 A) {M : Mod Cᴹᵒᵖ (mop A)} :
    isLocalRightMod A M ↔
      IsModHom (mop A) (M := M.X) (N := M.X) (twist.hom.app (unmop M.X)).mop := by
  have h : M.mod.smul.unmop ≫ twist.hom.app (unmop M.X) = twist.hom.app (unmop M.X) ▷ A ≫
      (β_ (unmop M.X) A).hom ≫ (β_ A (unmop M.X)).hom ≫ M.mod.smul.unmop := by
    have h := (twist (C := C)).hom.naturality M.mod.smul.unmop
    simpa [twist_tensor, hA] using! h
  have ht : IsModHom (mop A) (M := M.X) (N := M.X) (twist.hom.app (unmop M.X)).mop ↔
      M.mod.smul.unmop ≫ twist.hom.app (unmop M.X) =
        twist.hom.app (unmop M.X) ▷ A ≫ M.mod.smul.unmop :=
    ⟨fun h ↦ congrArg Quiver.Hom.unmop h.smul_hom, fun h ↦ ⟨Quiver.Hom.unmop_inj h⟩⟩
  rw [ht, isLocalRightMod_iff, h, cancel_epi]

end Balanced

section Adjunction

variable (hA : isLocalRightMod A (Mod.regular (mop A)))

/-- The free right module functor, from the centralizer of `A` to local right `A`-modules. -/
abbrev freeLocalRightMod :
    (braidedCentralizer A).FullSubcategory ⥤ (isLocalRightMod A).FullSubcategory :=
  (isLocalRightMod A).lift ((braidedCentralizer A).ι ⋙ mopFunctor C ⋙ freeMod (mop A))
    fun X ↦ (isLocalRightMod_free_iff hA).mpr X.property

variable (h : isLocalRightMod A ≤
  (braidedCentralizer A).inverseImage (Mod.forget (mop A) ⋙ unmopFunctor C))

/-- The forgetful functor from local right `A`-modules to the centralizer of `A`, when the object
underlying every local module centralizes `A`. This is a genuine restriction on `A`: if `A` is
commutative it is local as a module over itself, so the hypothesis forces `A` to centralize
itself. -/
abbrev localRightModForget :
    (isLocalRightMod A).FullSubcategory ⥤ (braidedCentralizer A).FullSubcategory :=
  (braidedCentralizer A).lift ((isLocalRightMod A).ι ⋙ Mod.forget (mop A) ⋙ unmopFunctor C)
    fun M ↦ h _ M.property

instance : (localRightModForget h).Faithful :=
  have : (unmopFunctor C).Faithful := (MonoidalOpposite.mopEquiv C).fullyFaithfulInverse.faithful
  have : ((isLocalRightMod A).ι ⋙ Mod.forget (mop A) ⋙ unmopFunctor C).Faithful := inferInstance
  CategoryTheory.Functor.Faithful.of_comp_iso ((braidedCentralizer A).liftCompιIso _ _)

/-- The free right module functor on the centralizer of `A` is left adjoint to the forgetful functor
from local modules. -/
noncomputable def freeLocalRightModAdjunction : freeLocalRightMod hA ⊣ localRightModForget h :=
  (freeRightModAdjunction A).restrictFullyFaithful (braidedCentralizer A).fullyFaithfulι
    (isLocalRightMod A).fullyFaithfulι (Iso.refl _) (Iso.refl _)

/-- The unit of the restricted adjunction inserts the unit of `A`. -/
@[simp]
theorem freeLocalRightModAdjunction_unit_app_hom (X : (braidedCentralizer A).FullSubcategory) :
    ((freeLocalRightModAdjunction hA h).unit.app X).hom = (ρ_ X.obj).inv ≫ X.obj ◁ η[A] := by
  have := (freeRightModAdjunction A).map_restrictFullyFaithful_unit_app
    (braidedCentralizer A).fullyFaithfulι (isLocalRightMod A).fullyFaithfulι
    (L := freeLocalRightMod hA) (R := localRightModForget h) (Iso.refl _) (Iso.refl _) X
  -- The comparison isomorphisms are identities, so the last two factors are too.
  have hid := (Category.comp_id _).trans
    ((Mod.forget (mop A) ⋙ unmopFunctor C).map_id ((freeMod (mop A)).obj (mop X.obj)))
  exact (this.trans ((congrArg (_ ≫ ·) hid).trans (Category.comp_id _))).trans
    (freeRightModAdjunction_unit_app A X.obj)

/-- The counit of the restricted adjunction is the action. -/
@[simp]
theorem freeLocalRightModAdjunction_counit_app_hom_hom_unmop
    (M : (isLocalRightMod A).FullSubcategory) :
    ((freeLocalRightModAdjunction hA h).counit.app M).hom.hom.unmop = M.obj.mod.smul.unmop := by
  have := (freeRightModAdjunction A).map_restrictFullyFaithful_counit_app
    (braidedCentralizer A).fullyFaithfulι (isLocalRightMod A).fullyFaithfulι
    (L := freeLocalRightMod hA) (R := localRightModForget h) (Iso.refl _) (Iso.refl _) M
  -- The comparison isomorphisms are identities, so the first two factors are too.
  have hid := (mopFunctor C ⋙ freeMod (mop A)).map_id (unmop M.obj.X)
  have hM := this.trans ((Category.id_comp _).trans
    ((congrArg (· ≫ _) hid).trans (Category.id_comp _)))
  exact congr(($hM).hom.unmop).trans (freeRightModAdjunction_counit_app_hom A M.obj)

end Adjunction

end TauCeti
