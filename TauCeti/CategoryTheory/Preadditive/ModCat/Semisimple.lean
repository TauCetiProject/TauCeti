/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Submodule
public import TauCeti.CategoryTheory.Preadditive.VonNeumannRegular

import Mathlib.RingTheory.SimpleModule.WedderburnArtin

/-!
# Semisimple preadditive categories

A preadditive category is semisimple when the subobjects of each representable module
form a complemented lattice. In a von Neumann regular category, evaluation at the
representing object identifies that lattice with the right ideals of its endomorphism
ring. In particular, semisimplicity is equivalent to von Neumann regularity together
with semisimplicity of the endomorphism rings.

This is the representable-module criterion in D. Simson, *On pure global dimension of
locally finitely presented Grothendieck categories*, Proposition 1.2 (applied to the
opposite category for contravariant modules).
-/

public section

universe w v u

open CategoryTheory Limits Opposite

namespace TauCeti

variable {C : Type u} [Category.{v} C] [Preadditive C]

namespace ModCat

/-- A module is semisimple when every subobject has a complement. -/
abbrev IsSemisimple (M : ModCat.{w} C) : Prop := ComplementedLattice (Subobject M)

/-- Semisimplicity can be tested on concrete submodules. -/
theorem isSemisimple_iff_complementedLattice_submodule (M : ModCat.{w} C) :
    M.IsSemisimple ↔ ComplementedLattice (Submodule M) :=
  (Submodule.orderIsoSubobject M).symm.complementedLattice_iff

variable (X : C)

private def yonedaSubmoduleToRightIdeal (S : Submodule ((yoneda C).obj X)) : Ideal (End X)ᵐᵒᵖ where
  carrier := {a | a.unop.asHom ∈ S.carrier (op X)}
  zero_mem' := zero_mem _
  add_mem' ha hb := add_mem ha hb
  smul_mem' a b hb := by
    have hmem := S.map_mem a.unop.asHom.op hb
    simp only [ObjectProperty.lift_obj_obj, preadditiveYoneda_obj_map_apply] at hmem
    -- Left multiplication in the opposite endomorphism ring is composition in this order.
    exact hmem

private def yonedaRightIdealCarrier (I : Ideal (End X)ᵐᵒᵖ) (Y : Cᵒᵖ) :
    AddSubgroup (((yoneda C).obj X).obj.obj Y) :=
  ⨅ g : X ⟶ unop Y, I.toAddSubgroup.comap
    ((Preadditive.homSelfLinearEquivEndMulOpposite X).toAddMonoidHom.comp
      (Preadditive.leftComp X g))

private theorem mem_yonedaRightIdealCarrier (I : Ideal (End X)ᵐᵒᵖ)
    {Y : Cᵒᵖ} (f : ((yoneda C).obj X).obj.obj Y) :
    f ∈ yonedaRightIdealCarrier X I Y ↔
      ∀ g : X ⟶ unop Y, MulOpposite.op (End.of (g ≫ f)) ∈ I :=
  -- The comap precomposes by `g` and identifies the composite with an opposite endomorphism.
  AddSubgroup.mem_iInf

private def yonedaSubmoduleOfRightIdeal (I : Ideal (End X)ᵐᵒᵖ) : Submodule ((yoneda C).obj X) where
  carrier := yonedaRightIdealCarrier X I
  map_mem {Y Z} f {x} hx := by
    rw [mem_yonedaRightIdealCarrier] at hx ⊢
    intro g
    have hmap : (((yoneda C).obj X).obj.map f).hom x = f.unop ≫ x :=
      preadditiveYoneda_obj_map_apply f x
    rw [hmap, ← Category.assoc g f.unop x]
    exact hx (g ≫ f.unop)

private theorem mem_yonedaSubmodule_carrier_of_forall_comp_mem [IsVonNeumannRegularCategory C]
    (S : Submodule ((yoneda C).obj X)) {Y : Cᵒᵖ} (f : unop Y ⟶ X)
    (h : ∀ g : X ⟶ unop Y, g ≫ f ∈ S.carrier (op X)) : f ∈ S.carrier Y := by
  obtain ⟨g, hg⟩ := IsVonNeumannRegularCategory.exists_comp_comp_eq_self f
  simpa only [ObjectProperty.lift_obj_obj, preadditiveYoneda_obj_map_apply, Quiver.Hom.unop_op, hg]
    using! S.map_mem f.op (h g)

/-- In a von Neumann regular category, evaluating a submodule of `Hom(-, X)` at `X` identifies
it with a right ideal of `End X`. The inverse consists of arrows whose precomposites with all
arrows out of `X` lie in the right ideal. -/
def yonedaSubmoduleOrderIsoRightIdeal [IsVonNeumannRegularCategory C] :
    Submodule ((yoneda C).obj X) ≃o Ideal (End X)ᵐᵒᵖ where
  toFun := yonedaSubmoduleToRightIdeal X
  invFun := yonedaSubmoduleOfRightIdeal X
  left_inv S := by
    ext Y f
    refine (mem_yonedaRightIdealCarrier X _ f).trans ?_
    -- The forward ideal tests the underlying endomorphism in the carrier at `X`.
    change (∀ g : X ⟶ unop Y, g ≫ f ∈ S.carrier (op X)) ↔ f ∈ S.carrier Y
    refine ⟨mem_yonedaSubmodule_carrier_of_forall_comp_mem X S f, fun hf g ↦ ?_⟩
    simpa only [ObjectProperty.lift_obj_obj, preadditiveYoneda_obj_map_apply] using!
      S.map_mem g.op hf
  right_inv I := by
    ext a
    -- The forward map tests membership at `X`, so the inverse condition ranges over `End X`.
    refine (mem_yonedaRightIdealCarrier X I (Y := op X) a.unop.asHom).trans
      ⟨fun h ↦ ?_, fun h g ↦ ?_⟩
    · have hid := h (𝟙 X)
      rw [Category.id_comp] at hid
      exact hid
    · -- Opposite multiplication reverses the product in `End X`, whose product reverses
      -- composition. Thus `op (End.of g) * a` is the endomorphism `g ≫ a.unop.asHom` in `I`.
      exact I.mul_mem_left (MulOpposite.op (End.of g)) h
  map_rel_iff' {S T} := by
    refine ⟨fun h ↦ Submodule.le_def.mpr fun Y f hf ↦ ?_,
      fun h a ha ↦ Submodule.le_def.mp h (op X) ha⟩
    apply mem_yonedaSubmodule_carrier_of_forall_comp_mem X T f
    intro g
    have hmem : g ≫ f ∈ S.carrier (op X) := by
      simpa only [ObjectProperty.lift_obj_obj, preadditiveYoneda_obj_map_apply] using!
        S.map_mem g.op hf
    -- The forward ideal tests its underlying endomorphism in the carrier at `X`.
    exact h (x := MulOpposite.op (End.of (g ≫ f))) hmem

/-- Membership under the order isomorphism is membership in the submodule at `X`. -/
@[simp]
theorem mem_yonedaSubmoduleOrderIsoRightIdeal [IsVonNeumannRegularCategory C]
    (S : Submodule ((yoneda C).obj X)) (a : (End X)ᵐᵒᵖ) :
    a ∈ yonedaSubmoduleOrderIsoRightIdeal X S ↔ a.unop.asHom ∈ S.carrier (op X) :=
  Iff.rfl

-- Rewrite membership before `ObjectProperty.lift_obj_obj` rewrites the carrier's element type.
/-- In the inverse correspondence, an arrow belongs to the submodule when each precomposite
from `X` lies in the right ideal. -/
@[simp↓]
theorem mem_yonedaSubmoduleOrderIsoRightIdeal_symm [IsVonNeumannRegularCategory C]
    (I : Ideal (End X)ᵐᵒᵖ) {Y : Cᵒᵖ} (f : ((yoneda C).obj X).obj.obj Y) :
    f ∈ ((yonedaSubmoduleOrderIsoRightIdeal X).symm I).carrier Y ↔
      ∀ g : X ⟶ unop Y, MulOpposite.op (End.of (g ≫ f)) ∈ I :=
  mem_yonedaRightIdealCarrier X I f

end ModCat

variable (C) in
/-- A preadditive category is semisimple if every representable module is semisimple. -/
def IsSemisimpleCategory : Prop := ∀ X : C, ModCat.IsSemisimple ((ModCat.yoneda C).obj X)

/-- Semisimplicity of a preadditive category is tested on its representable modules. -/
theorem isSemisimpleCategory_iff_yoneda :
    IsSemisimpleCategory C ↔ ∀ X : C, ModCat.IsSemisimple ((ModCat.yoneda C).obj X) :=
  Iff.rfl

/-- Semisimplicity of representables implies that every morphism has an inner inverse. -/
theorem IsSemisimpleCategory.isVonNeumannRegularCategory (h : IsSemisimpleCategory C) :
    IsVonNeumannRegularCategory C where
  exists_comp_comp_eq_self {X Y} f := by
    let I := ModCat.Submodule.spanSingleton (F := (ModCat.yoneda C).obj Y) (X := op X) f
    have := (ModCat.isSemisimple_iff_complementedLattice_submodule _).mp
      (isSemisimpleCategory_iff_yoneda.mp h Y)
    obtain ⟨J, hIJ⟩ := exists_isCompl I
    have hid : 𝟙 Y ∈ (I ⊔ J).carrier (op Y) := by
      rw [hIJ.sup_eq_top, ModCat.Submodule.carrier_top]
      exact AddSubgroup.mem_top _
    rw [ModCat.Submodule.carrier_sup] at hid
    obtain ⟨e, he, e', he', hsum⟩ := AddSubgroup.mem_sup.mp hid
    obtain ⟨g, hg⟩ := ModCat.Submodule.mem_spanSingleton.mp he
    have hsum' : f ≫ e + f ≫ e' = f := by
      simpa [Preadditive.comp_add] using congrArg (f ≫ ·) hsum
    -- The complementary part of the composite lies in both submodules, so it vanishes.
    have hfe : f ≫ e = f := by
      have hfe' : f ≫ e' = 0 := by
        have heq : f ≫ e' = f - f ≫ e :=
          eq_sub_of_add_eq (by simpa only [add_comm] using hsum')
        have hfI : f ∈ I.carrier (op X) :=
          ModCat.Submodule.mem_spanSingleton_self (F := (ModCat.yoneda C).obj Y) (X := op X) f
        have hfeI : f ≫ e ∈ I.carrier (op X) := by
          simpa only [ObjectProperty.lift_obj_obj, preadditiveYoneda_obj_map_apply] using!
            I.map_mem f.op he
        have he'I : f ≫ e' ∈ I.carrier (op X) := heq.symm ▸ sub_mem hfI hfeI
        have hmem : f ≫ e' ∈ (I ⊓ J).carrier (op X) := by
          rw [ModCat.Submodule.carrier_inf]
          refine ⟨he'I, ?_⟩
          simpa only [ObjectProperty.lift_obj_obj, preadditiveYoneda_obj_map_apply] using!
            J.map_mem f.op he'
        rw [hIJ.inf_eq_bot, ModCat.Submodule.carrier_bot] at hmem
        exact AddSubgroup.mem_bot.mp hmem
      simpa only [hfe', add_zero] using hsum'
    simp only [ObjectProperty.lift_obj_obj, preadditiveYoneda_obj_map_apply] at hg
    exact ⟨g.unop, by simpa only [Category.assoc, hg] using hfe⟩

/-- Simson's criterion for semisimplicity of a preadditive category. -/
theorem isSemisimpleCategory_iff_isVonNeumannRegularCategory :
    IsSemisimpleCategory C ↔ IsVonNeumannRegularCategory C ∧ ∀ X : C, IsSemisimpleRing (End X) := by
  constructor
  · intro h
    let := h.isVonNeumannRegularCategory
    refine ⟨inferInstance, fun X ↦ isSemisimpleRing_mulOpposite_iff.mp ?_⟩
    let := (ModCat.isSemisimple_iff_complementedLattice_submodule _).mp
      (isSemisimpleCategory_iff_yoneda.mp h X)
    exact (isSemisimpleModule_iff _ _).mpr
      (ModCat.yonedaSubmoduleOrderIsoRightIdeal X).complementedLattice
  · rintro ⟨hreg, hend⟩ X
    let := hreg
    let := isSemisimpleRing_mulOpposite_iff.mpr (hend X)
    exact (ModCat.isSemisimple_iff_complementedLattice_submodule _).mpr
      (ModCat.yonedaSubmoduleOrderIsoRightIdeal X).symm.complementedLattice

end TauCeti
