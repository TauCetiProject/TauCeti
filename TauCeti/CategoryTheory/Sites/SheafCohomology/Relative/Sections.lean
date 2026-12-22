/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.Relative
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Sites.Abelian
import TauCeti.CategoryTheory.Yoneda

/-!
# Relative free sheaves and sections vanishing along a morphism

Let `Φ : C ⥤ Sheaf J Ab` send an object `U` of a site to a sheaf whose morphisms to an abelian sheaf
`F` are the sections of `F` over `U`, naturally in `U` and `F`: a functor of free abelian sheaves.
`TauCeti.CategoryTheory.FreeSheafSections Φ` records such an identification. The values of the
sheaves are abelian groups of an arbitrary universe, so it exists both for the free sheaves on
representable presheaves and for those on universe-lifted representable presheaves.

For `i : U ⟶ V`, morphisms out of the relative free sheaf `coker (Φ U ⟶ Φ V)` are then the sections
over `V` whose restriction along `i` vanishes. This computes the relative cohomology
`Extⁿ(coker (Φ i), F)` of `TauCeti.RelativeExt` in degree zero, and gives a criterion for a
commutative square to induce an isomorphism of relative free sheaves.

## Main declarations

* `TauCeti.CategoryTheory.FreeSheafSections Φ`: the identification of the morphisms out of the
  sheaves `Φ U` with sections over `U`;
* `TauCeti.CategoryTheory.FreeSheafSections.relativeHomEquiv`: morphisms `coker (Φ i) ⟶ F` are the
  sections of `F` over `V` restricting to zero along `i`;
* `TauCeti.CategoryTheory.FreeSheafSections.isIso_relativeCokernelMap_iff`: the criterion, in terms
  of sections restricting to zero, for a commutative square to induce an isomorphism;
* `TauCeti.CategoryTheory.FreeSheafSections.relativeExtZeroEquiv`: `Ext⁰(coker (Φ i), F)` is the
  kernel of `F(V) ⟶ F(U)`.
-/

public section

open CategoryTheory Limits Opposite Abelian

universe w' w v u

namespace TauCeti

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- An identification of the morphisms `Φ U ⟶ F` with the sections over `U` of an abelian sheaf `F`,
natural in `U` and in `F`, for a functor `Φ` from a site to abelian sheaves. -/
structure FreeSheafSections (Φ : C ⥤ Sheaf J AddCommGrpCat.{w}) where
  /-- Morphisms `Φ U ⟶ F` are the sections of `F` over `U`. -/
  equiv (U : C) (F : Sheaf J AddCommGrpCat.{w}) : (Φ.obj U ⟶ F) ≃+ F.obj.obj (op U)
  /-- Precomposition with `Φ i` is the restriction of sections along `i`. -/
  equiv_map_comp {U V : C} (i : U ⟶ V) {F : Sheaf J AddCommGrpCat.{w}} (f : Φ.obj V ⟶ F) :
    equiv U F (Φ.map i ≫ f) = F.obj.map i.op (equiv V F f)
  /-- Composition with `g : F ⟶ G` is the application of `g` to sections. -/
  equiv_comp {U : C} {F G : Sheaf J AddCommGrpCat.{w}} (f : Φ.obj U ⟶ F) (g : F ⟶ G) :
    equiv U G (f ≫ g) = g.hom.app (op U) (equiv U F f)

namespace FreeSheafSections

attribute [simp] equiv_comp

/-- The inverse of the identification with sections is natural in the coefficient sheaf. -/
@[simp]
lemma equiv_symm_comp {Φ : C ⥤ Sheaf J AddCommGrpCat.{w}} (e : FreeSheafSections Φ) {U : C}
    {F G : Sheaf J AddCommGrpCat.{w}} (s : F.obj.obj (op U)) (g : F ⟶ G) :
    (e.equiv U F).symm s ≫ g = (e.equiv U G).symm (g.hom.app (op U) s) := by
  rw [AddEquiv.eq_symm_apply, e.equiv_comp, AddEquiv.apply_symm_apply]

noncomputable section

variable [HasSheafify J AddCommGrpCat.{w}] {Φ : C ⥤ Sheaf J AddCommGrpCat.{w}}
  (e : FreeSheafSections Φ)

/-- Morphisms from the relative free sheaf of `i : U ⟶ V` to an abelian sheaf `F` are additively
equivalent to the sections of `F` over `V` whose restriction along `i` vanishes. -/
def relativeHomEquiv {U V : C} (i : U ⟶ V) (F : Sheaf J AddCommGrpCat.{w}) :
    (relativeCokernel Φ i ⟶ F) ≃+ (F.obj.map i.op).hom.ker where
  toFun g := ⟨e.equiv V F (cokernel.π _ ≫ g), by
    -- `AddCommGrpCat.Hom.hom` unfolds to the `ConcreteCategory.hom` coercion used in
    -- `equiv_map_comp`
    rw [AddMonoidHom.mem_ker, AddCommGrpCat.Hom.hom, ← e.equiv_map_comp,
      cokernel.condition_assoc, zero_comp, map_zero]⟩
  invFun s := cokernel.desc _ ((e.equiv V F).symm s) <| by
    apply (e.equiv U F).injective
    rw [e.equiv_map_comp, AddEquiv.apply_symm_apply, map_zero]
    exact s.property
  left_inv g := by
    refine (cancel_epi (cokernel.π _)).1 ?_
    exact (cokernel.π_desc _ _ _).trans (AddEquiv.symm_apply_apply _ _)
  right_inv s := by
    apply Subtype.ext
    simp
  map_add' g h := by
    apply Subtype.ext
    simp

@[simp]
lemma coe_relativeHomEquiv_apply {U V : C} (i : U ⟶ V) (F : Sheaf J AddCommGrpCat.{w})
    (g : relativeCokernel Φ i ⟶ F) :
    (e.relativeHomEquiv i F g : F.obj.obj (op V)) = e.equiv V F (cokernel.π _ ≫ g) :=
  (rfl)

@[simp]
lemma cokernel_π_comp_relativeHomEquiv_symm_apply {U V : C} (i : U ⟶ V)
    (F : Sheaf J AddCommGrpCat.{w}) (s : (F.obj.map i.op).hom.ker) :
    cokernel.π _ ≫ (e.relativeHomEquiv i F).symm s = (e.equiv V F).symm s :=
  cokernel.π_desc _ _ _

/-- The equivalence `relativeHomEquiv` is natural in the coefficient sheaf. -/
lemma relativeHomEquiv_naturality_right {U V : C} (i : U ⟶ V) {F G : Sheaf J AddCommGrpCat.{w}}
    (g : relativeCokernel Φ i ⟶ F) (f : F ⟶ G) :
    (e.relativeHomEquiv i G (g ≫ f) : G.obj.obj (op V)) =
      f.hom.app (op V) (e.relativeHomEquiv i F g) := by
  rw [coe_relativeHomEquiv_apply, coe_relativeHomEquiv_apply, ← Category.assoc, e.equiv_comp]

section Map

variable {U' V' U V : C} (i' : U' ⟶ V') (i : U ⟶ V) (a : U' ⟶ U) (b : V' ⟶ V)
  (w : i' ≫ b = a ≫ i)

/-- Under `relativeHomEquiv`, precomposition with `TauCeti.relativeCokernelMap` is the restriction
of sections along `b`. -/
lemma coe_relativeHomEquiv_map_comp (F : Sheaf J AddCommGrpCat.{w})
    (g : relativeCokernel Φ i ⟶ F) :
    (e.relativeHomEquiv i' F (relativeCokernelMap Φ i' i a b w ≫ g) : F.obj.obj (op V')) =
      F.obj.map b.op (e.relativeHomEquiv i F g) := by
  rw [coe_relativeHomEquiv_apply, coe_relativeHomEquiv_apply,
    cokernel_π_relativeCokernelMap_assoc, e.equiv_map_comp]

include e in
/-- The map of relative free sheaves induced by a commutative square is an isomorphism if and only
if, for every abelian sheaf `F`, restriction along `b` is a bijection from the sections over `V`
vanishing along `i` to the sections over `V'` vanishing along `i'`. -/
theorem isIso_relativeCokernelMap_iff :
    IsIso (relativeCokernelMap Φ i' i a b w) ↔
      ∀ (F : Sheaf J AddCommGrpCat.{w}) (s : F.obj.obj (op V')),
        s ∈ (F.obj.map i'.op).hom.ker →
          ∃! t : F.obj.obj (op V), t ∈ (F.obj.map i.op).hom.ker ∧ F.obj.map b.op t = s :=
  isIso_iff_existsUnique_of_homEquiv _ (fun F ↦ F.obj.map b.op)
    (fun F ↦ (e.relativeHomEquiv i F).toEquiv) (fun F ↦ (e.relativeHomEquiv i' F).toEquiv)
    (e.coe_relativeHomEquiv_map_comp i' i a b w)

end Map

section Ext

variable [HasExt.{w'} (Sheaf J AddCommGrpCat.{w})] (F : Sheaf J AddCommGrpCat.{w}) {U V : C}
  (i : U ⟶ V)

/-- Degree-zero relative cohomology is the group of sections over `V` whose restriction along `i`
vanishes. -/
def relativeExtZeroEquiv : RelativeExt.{w'} Φ i F 0 ≃+ (F.obj.map i.op).hom.ker :=
  Ext.addEquiv₀.trans (e.relativeHomEquiv i F)

@[simp]
lemma coe_relativeExtZeroEquiv_apply (x : RelativeExt.{w'} Φ i F 0) :
    (e.relativeExtZeroEquiv F i x : F.obj.obj (op V)) =
      e.equiv V F (cokernel.π _ ≫ Ext.addEquiv₀ x) :=
  (rfl)

/-- The equivalence `relativeExtZeroEquiv` is natural in the coefficient sheaf. -/
lemma coe_relativeExtZeroEquiv_naturality_right {F G : Sheaf J AddCommGrpCat.{w}} (f : F ⟶ G)
    (x : RelativeExt.{w'} Φ i F 0) :
    (e.relativeExtZeroEquiv G i (x.comp (Ext.mk₀ f) (add_zero 0)) : G.obj.obj (op V)) =
      f.hom.app (op V) (e.relativeExtZeroEquiv F i x) := by
  rw [coe_relativeExtZeroEquiv_apply, coe_relativeExtZeroEquiv_apply, ext_addEquiv₀_comp_mk₀,
    ← Category.assoc, e.equiv_comp]

/-- Under `relativeExtZeroEquiv` and the identification of `Ext⁰(Φ V, F)` with sections, the map
`TauCeti.RelativeExt.toExt` is the inclusion of the sections restricting to zero. -/
lemma equiv_addEquiv₀_toExt (x : RelativeExt.{w'} Φ i F 0) :
    e.equiv V F (Ext.addEquiv₀ (RelativeExt.toExt Φ F i 0 x)) = e.relativeExtZeroEquiv F i x := by
  rw [RelativeExt.toExt_apply, ext_addEquiv₀_mk₀_comp, coe_relativeExtZeroEquiv_apply]

/-- Under `relativeExtZeroEquiv`, the map induced by a commutative square is the restriction of
sections along `b`. -/
lemma coe_relativeExtZeroEquiv_map {U' V' : C} (i' : U' ⟶ V') (a : U' ⟶ U) (b : V' ⟶ V)
    (w : i' ≫ b = a ≫ i) (x : RelativeExt.{w'} Φ i F 0) :
    (e.relativeExtZeroEquiv F i' (RelativeExt.map Φ F i i' a b w 0 x) : F.obj.obj (op V')) =
      F.obj.map b.op (e.relativeExtZeroEquiv F i x) := by
  rw [coe_relativeExtZeroEquiv_apply, coe_relativeExtZeroEquiv_apply, RelativeExt.map_apply,
    ext_addEquiv₀_mk₀_comp, cokernel_π_relativeCokernelMap_assoc, e.equiv_map_comp]

include e in
/-- If restriction of sections along `i` is surjective, then so is `Ext⁰(Φ V, F) ⟶ Ext⁰(Φ U, F)`. -/
lemma surjective_precomp_zero (hF : Function.Surjective (F.obj.map i.op)) :
    Function.Surjective ((Ext.mk₀.{w'} (Φ.map i)).precomp F (zero_add 0)) := by
  intro y
  obtain ⟨t, ht⟩ := hF (e.equiv U F (Ext.addEquiv₀ y))
  refine ⟨Ext.addEquiv₀.symm ((e.equiv V F).symm t), ?_⟩
  apply Ext.addEquiv₀.injective
  apply (e.equiv U F).injective
  refine (congrArg _ (ext_addEquiv₀_mk₀_comp _ _)).trans ?_
  rw [AddEquiv.apply_symm_apply, e.equiv_map_comp, AddEquiv.apply_symm_apply, ht]

include e in
/-- If restriction of sections along `i` is surjective and `Ext¹(Φ V, F)` vanishes, then so does the
relative cohomology `Ext¹(coker (Φ i), F)`. -/
theorem subsingleton_relativeExt_one [Mono (Φ.map i)]
    (hF : Function.Surjective (F.obj.map i.op)) (hV : Subsingleton (Ext.{w'} (Φ.obj V) F 1)) :
    Subsingleton (RelativeExt.{w'} Φ i F 1) :=
  RelativeExt.subsingleton_of_surjective Φ F i (add_zero 1) (e.surjective_precomp_zero F i hF) hV

end Ext

end

end FreeSheafSections

end CategoryTheory

end TauCeti
