/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Braided.Balanced.Basic
public import TauCeti.CategoryTheory.Monoidal.Braided.Centralizer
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
* `TauCeti.freeLocalRightMod`: if `A` is local as a module over itself, the free right module
  functor from the centralizer of `A` to local modules.
* `TauCeti.freeLocalRightModHomEquiv`: morphisms from a free local module to a local module `M` are
  morphisms in `C` from the generators to the object underlying `M`.

## Main results

* `TauCeti.isLocalRightMod_iff_isModHom_twist`: in a balanced category, if the twist of `A` is
  trivial then a right module is local if and only if its twist is a morphism of modules.
* `TauCeti.isLocalRightMod_free_iff`: if `A` is local as a module over itself, then the free right
  module on `X` is local if and only if `X` centralizes `A`. The hypothesis holds if `A` is
  commutative (`TauCeti.isLocalRightMod_regular`), or if the twist of `A` is trivial
  (`TauCeti.isLocalRightMod_regular_of_twist_hom_app_eq_id`).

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
    have : IsIso e.hom.hom := (Mod.forget (mop A)).map_isIso e.hom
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

/-- Locality of a free right module, in terms of the multiplication of `A`. -/
theorem isLocalRightMod_free_iff_comp_mul {X : C} :
    isLocalRightMod A ((mopFunctor C ⋙ freeMod (mop A)).obj X) ↔
      (β_ (X ⊗ A) A).hom ≫ (β_ A (X ⊗ A)).hom ≫ (α_ X A A).hom ≫ X ◁ μ[A] =
        (α_ X A A).hom ≫ X ◁ μ[A] := by
  rw [← freeMod_mop_smul_unmop]
  exact isLocalRightMod_iff

/-- A free right module can only be local if its generators centralize `A`. -/
theorem braidedCentralizer_of_isLocalRightMod_free {X : C}
    (h : isLocalRightMod A ((mopFunctor C ⋙ freeMod (mop A)).obj X)) : braidedCentralizer A X := by
  rw [isLocalRightMod_free_iff_comp_mul] at h
  -- Restrict the action along the generators `X ⟶ X ⊗ A`.
  have hu : ((ρ_ X).inv ≫ X ◁ η[A]) ▷ A ≫ (α_ X A A).hom ≫ X ◁ μ[A] = 𝟙 (X ⊗ A) := by
    simp [← whiskerLeft_comp]
  rw [braidedCentralizer_iff]
  calc
    _ = ((ρ_ X).inv ≫ X ◁ η[A]) ▷ A ≫ (β_ (X ⊗ A) A).hom ≫ (β_ A (X ⊗ A)).hom ≫
        (α_ X A A).hom ≫ X ◁ μ[A] := by
      rw [braiding_comp_braiding_naturality_left_assoc, hu, Category.comp_id]
    _ = 𝟙 _ := by rw [h, hu]

/-- If `A` is local as a module over itself, the free right module on `X` is local if and only if
`X` centralizes `A`. -/
theorem isLocalRightMod_free_iff (hA : isLocalRightMod A (Mod.regular (mop A))) {X : C} :
    isLocalRightMod A ((mopFunctor C ⋙ freeMod (mop A)).obj X) ↔ braidedCentralizer A X := by
  refine ⟨braidedCentralizer_of_isLocalRightMod_free, fun h ↦ ?_⟩
  rw [braidedCentralizer_iff] at h
  rw [isLocalRightMod_regular_iff] at hA
  rw [isLocalRightMod_free_iff_comp_mul]
  simp [braiding_tensor_left_hom, braiding_tensor_right_hom, ← comp_whiskerRight_assoc, h,
    ← whiskerLeft_comp, hA]

section Balanced

open BalancedCategory

variable [BalancedCategory C]

/-- If the twist of `A` is trivial, acting and then twisting is twisting the module, applying the
double braiding, and then acting. -/
theorem smul_unmop_comp_twist (hA : twist.hom.app A = 𝟙 A) (M : Mod Cᴹᵒᵖ (mop A)) :
    M.mod.smul.unmop ≫ twist.hom.app (unmop M.X) = twist.hom.app (unmop M.X) ▷ A ≫
      (β_ (unmop M.X) A).hom ≫ (β_ A (unmop M.X)).hom ≫ M.mod.smul.unmop := by
  have h := (twist (C := C)).hom.naturality M.mod.smul.unmop
  simpa [twist_tensor, hA] using! h

/-- A monoid object with trivial twist is local as a module over itself. -/
theorem isLocalRightMod_regular_of_twist_hom_app_eq_id (hA : twist.hom.app A = 𝟙 A) :
    isLocalRightMod A (Mod.regular (mop A)) := by
  have h : μ[A] ≫ twist.hom.app A =
      twist.hom.app A ▷ A ≫ (β_ A A).hom ≫ (β_ A A).hom ≫ μ[A] :=
    smul_unmop_comp_twist hA (Mod.regular (mop A))
  rw [isLocalRightMod_regular_iff]
  simpa [hA] using h.symm

/-- If the twist of `A` is trivial, a right `A`-module is local if and only if its twist is a
morphism of modules. -/
theorem isLocalRightMod_iff_isModHom_twist (hA : twist.hom.app A = 𝟙 A) {M : Mod Cᴹᵒᵖ (mop A)} :
    isLocalRightMod A M ↔
      IsModHom (mop A) (M := M.X) (N := M.X) (twist.hom.app (unmop M.X)).mop := by
  have ht : IsModHom (mop A) (M := M.X) (N := M.X) (twist.hom.app (unmop M.X)).mop ↔
      M.mod.smul.unmop ≫ twist.hom.app (unmop M.X) =
        twist.hom.app (unmop M.X) ▷ A ≫ M.mod.smul.unmop :=
    ⟨fun h ↦ congrArg Quiver.Hom.unmop h.smul_hom, fun h ↦ ⟨Quiver.Hom.unmop_inj h⟩⟩
  rw [ht, isLocalRightMod_iff, smul_unmop_comp_twist hA, cancel_epi]

end Balanced

section Free

variable (hA : isLocalRightMod A (Mod.regular (mop A)))

/-- The free right module functor from the centralizer of `A` to local right `A`-modules, when `A`
is local as a module over itself, for example if `A` is commutative or has trivial twist. -/
abbrev freeLocalRightMod :
    (braidedCentralizer A).FullSubcategory ⥤ (isLocalRightMod A).FullSubcategory :=
  (isLocalRightMod A).lift ((braidedCentralizer A).ι ⋙ mopFunctor C ⋙ freeMod (mop A))
    fun X ↦ (isLocalRightMod_free_iff hA).mpr X.property

/-- The universal property of free local modules: a morphism from the free module on `X` to a local
module `M` is a morphism in `C` from `X` to the object underlying `M`. That object need not
centralize `A`, so this is not an adjunction between `freeLocalRightMod` and a forgetful functor to
the centralizer. -/
def freeLocalRightModHomEquiv (X : (braidedCentralizer A).FullSubcategory)
    (M : (isLocalRightMod A).FullSubcategory) :
    ((freeLocalRightMod hA).obj X ⟶ M) ≃ (X.obj ⟶ unmop M.obj.X) :=
  (isLocalRightMod A).fullyFaithfulι.homEquiv.trans
    ((freeRightModAdjunction A).homEquiv X.obj M.obj)

/-- The universal bijection restricts a module morphism to the generators. -/
@[simp]
theorem freeLocalRightModHomEquiv_apply {X : (braidedCentralizer A).FullSubcategory}
    {M : (isLocalRightMod A).FullSubcategory} (f : (freeLocalRightMod hA).obj X ⟶ M) :
    freeLocalRightModHomEquiv hA X M f =
      (ρ_ X.obj).inv ≫ X.obj ◁ η[A] ≫ f.hom.hom.unmop := by
  -- The bijection is that of the free right module adjunction, on underlying module morphisms.
  change (freeRightModAdjunction A).homEquiv X.obj M.obj f.hom = _
  rw [Adjunction.homEquiv_unit, freeRightModAdjunction_unit_app]
  exact Category.assoc ..

/-- The inverse of the universal bijection extends a morphism by the action. -/
@[simp]
theorem freeLocalRightModHomEquiv_symm_apply_hom_hom_unmop
    {X : (braidedCentralizer A).FullSubcategory} {M : (isLocalRightMod A).FullSubcategory}
    (f : X.obj ⟶ unmop M.obj.X) :
    ((freeLocalRightModHomEquiv hA X M).symm f).hom.hom.unmop = f ▷ A ≫ M.obj.mod.smul.unmop := by
  -- The bijection is that of the free right module adjunction, on underlying module morphisms.
  have h : ((freeLocalRightModHomEquiv hA X M).symm f).hom =
      (mopFunctor C ⋙ freeMod (mop A)).map f ≫ (freeRightModAdjunction A).counit.app M.obj :=
    (freeRightModAdjunction A).homEquiv_counit X.obj M.obj f
  rw [h, ← freeRightModAdjunction_counit_app_hom]
  -- The free functor sends `f` to `f ▷ A`.
  rfl

end Free

end TauCeti
