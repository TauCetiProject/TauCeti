/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Subfunctor.Image
public import TauCeti.CategoryTheory.Elements.Fiber
public import TauCeti.CategoryTheory.Subfunctor.Basic

/-!
# The tautological section on a category of elements

For a set-valued functor `X : C ⥤ Type w` with projection
`π := Functor.Elements.π X : X.Elements ⥤ C`, the tautological section
`CategoryTheory.Functor.tautologicalSection X : const pt ⟶ π ⋙ X` sends the unique point over
`(c, x) : X.Elements` to `x : X.obj c`.

## Main results

* `CategoryTheory.Functor.tautologicalSection` and `tautologicalSection_app_apply`:
  the tautological section on `X.Elements` and its evaluation formula.
* `CategoryTheory.Functor.mem_preimage_tautologicalSection_iff`,
  `CategoryTheory.Functor.preimageTautologicalIsoFiber`, and
  `CategoryTheory.Functor.preimage_tautologicalSection_ι_comp`: for a subfunctor
  `U : Subfunctor X`, characterization of its preimage along `tautologicalSection X`,
  identification with `fiberFunctor X U.ι`, and the induced factorization of the preimage
  inclusion composed with `tautologicalSection X`.

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean, file
  `src/Lib/Cohomology/TorsionTheories.lean` (declaration `New.Variety.tautologicalSection`);
  Apache 2.0, Copyright 2026 Anthropic, PBC. Adapted and generalized to arbitrary categories and
  universe levels.
-/

public section

open CategoryTheory

universe w v u

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] (X : C ⥤ Type w)

/-- The tautological section `(c, x) ↦ x` of `Functor.Elements.π X ⋙ X` from the constant
one-point functor on `X.Elements`. -/
def tautologicalSection : (Functor.const X.Elements).obj PUnit.{w + 1} ⟶ Elements.π X ⋙ X where
  app a := TypeCat.ofHom fun _ ↦ a.val
  naturality _ _ f := by
    ext
    exact f.map_val.symm

/-- Evaluating `tautologicalSection X` at `(c, x)` returns `x`. -/
-- `show` normalizes the functor-composition domain/codomain to `PUnit ⟶ X.obj a.obj` for `simpNF`.
@[simp]
lemma tautologicalSection_app_apply (a : X.Elements) (p : PUnit.{w + 1}) :
    (show PUnit.{w + 1} ⟶ X.obj a.obj from (tautologicalSection X).app a) p = a.val := by
  rfl

/-- Membership in the preimage of `U : Subfunctor X` along `tautologicalSection X` at `a` holds
exactly when `a.val ∈ U.obj a.obj`. -/
lemma mem_preimage_tautologicalSection_iff (U : Subfunctor X) (a : X.Elements)
    (p : PUnit.{w + 1}) :
    p ∈ ((U.whiskerLeft (Elements.π X)).preimage (tautologicalSection X)).obj a ↔
      a.val ∈ U.obj a.obj := by
  simp

/-- Identification of the preimage of `U : Subfunctor X` along `tautologicalSection X` with the
fibre functor of `U.ι`. -/
noncomputable def preimageTautologicalIsoFiber (U : Subfunctor X) :
    ((U.whiskerLeft (Elements.π X)).preimage (tautologicalSection X)).toFunctor ≅
      fiberFunctor X U.ι :=
  NatIso.ofComponents
    (fun a ↦
      { hom := TypeCat.ofHom fun h ↦
          (fiberFunctor.objEquiv X U.ι a).symm
            ⟨⟨a.val, (mem_preimage_tautologicalSection_iff X U a h.val).mp h.property⟩, rfl⟩
        inv := TypeCat.ofHom fun y ↦
          let y' := fiberFunctor.objEquiv X U.ι a y
          ⟨PUnit.unit, (mem_preimage_tautologicalSection_iff X U a PUnit.unit).mpr
            (y'.property ▸ y'.val.property)⟩
        hom_inv_id := by ext ⟨p, hp⟩; cases p; rfl
        inv_hom_id := by
          ext y
          apply (fiberFunctor.objEquiv X U.ι a).injective
          apply Subtype.ext
          apply Subtype.ext
          simpa using (fiberFunctor.objEquiv X U.ι a y).property.symm })
    fun f ↦ by
      ext ⟨p, hp⟩
      apply (fiberFunctor.objEquiv X U.ι _).injective
      apply Subtype.ext
      apply Subtype.ext
      simp only [Subfunctor.toFunctor_obj, const_obj_obj, Subfunctor.toFunctor_map, const_obj_map,
        id_apply, TypeCat.Fun.toFun_apply, ConcreteCategory.comp_apply, TypeCat.hom_ofHom,
        TypeCat.Fun.coe_mk, Equiv.apply_symm_apply]
      rw [fiberFunctor.objEquiv_map_apply, Equiv.apply_symm_apply]
      exact f.map_val.symm

/-- Action of `(preimageTautologicalIsoFiber X U).hom.app a` read through
`fiberFunctor.objEquiv`. -/
-- `show`, `@Set.Elem`, and `@Subtype.val` normalize the functor-composition domain/codomain and
-- subfunctor/fiber subtypes for `simpNF`.
@[simp]
lemma objEquiv_preimageTautologicalIsoFiber_hom_app (U : Subfunctor X) (a : X.Elements)
    (h : @Set.Elem PUnit.{w + 1}
      (((U.whiskerLeft (Elements.π X)).preimage (tautologicalSection X)).obj a)) :
    @Subtype.val (U.obj a.obj) (fun y ↦ y.val = a.val)
      ((show (fiberFunctor X U.ι).obj a ≃ { y : U.obj a.obj // y.val = a.val } from
          fiberFunctor.objEquiv X U.ι a)
        ((show @Set.Elem PUnit.{w + 1}
            (((U.whiskerLeft (Elements.π X)).preimage (tautologicalSection X)).obj a) ⟶
          (fiberFunctor X U.ι).obj a from (preimageTautologicalIsoFiber X U).hom.app a) h)) =
      ⟨a.val, (mem_preimage_tautologicalSection_iff X U a h.val).mp h.property⟩ := by
  simp only [preimageTautologicalIsoFiber, NatIso.ofComponents_hom_app, TypeCat.hom_ofHom,
    TypeCat.Fun.coe_mk]
  exact congrArg Subtype.val ((fiberFunctor.objEquiv X U.ι a).apply_symm_apply _)

/-- The inclusion of the preimage of `U` along `tautologicalSection X`, followed by
`tautologicalSection X`, factors through `preimageTautologicalIsoFiber X U` and
`fiberFunctor.proj X U.ι`. -/
lemma preimage_tautologicalSection_ι_comp (U : Subfunctor X) :
    ((U.whiskerLeft (Elements.π X)).preimage (tautologicalSection X)).ι ≫
        tautologicalSection X =
      (preimageTautologicalIsoFiber X U).hom ≫ fiberFunctor.proj X U.ι ≫
        (Elements.π X).whiskerLeft U.ι := by
  refine NatTrans.ext (funext fun a ↦ ?_)
  ext ⟨p, hp⟩
  simp only [NatTrans.comp_app, whiskerLeft_app, ConcreteCategory.comp_apply,
    TypeCat.Fun.toFun_apply, Subfunctor.ι_app]
  rw [tautologicalSection_app_apply, fiberFunctor.proj_app_apply]
  simp only [TypeCat.hom_ofHom, TypeCat.Fun.coe_mk]
  exact (congrArg Subtype.val
    (objEquiv_preimageTautologicalIsoFiber_hom_app X U a ⟨p, hp⟩)).symm

end CategoryTheory.Functor
