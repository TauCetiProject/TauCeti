/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Elements

/-!
# Fibre functors on a category of elements

For a morphism `f : Y ⟶ X` of set-valued functors `X, Y : C ⥤ Type w`, the fibre functor
`CategoryTheory.Functor.fiberFunctor X f : X.Elements ⥤ Type w` sends `(c, x) : X.Elements` to
the fibre `{y : Y.obj c // f.app c y = x}`.

## Main results

* `CategoryTheory.Functor.fiberFunctor`: the fibre functor on `X.Elements`, together with its
  canonical object equivalence `fiberFunctor.objEquiv`, morphism formula
  `fiberFunctor.objEquiv_map_apply`, and projection `fiberFunctor.proj : fiberFunctor X f ⟶ π ⋙ Y`
  with `fiberFunctor.proj_app_apply`.
* `CategoryTheory.Functor.constPUnitIsoFiber`: natural isomorphism identifying the constant
  one-point functor on `X.Elements` with `fiberFunctor X (𝟙 X)`.
-/

public section

open CategoryTheory

universe w v u

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] (X : C ⥤ Type w)

/-- For a morphism `f : Y ⟶ X` of set-valued functors, the fibre functor on `X.Elements` sending
`(c, x)` to `{y : Y.obj c // f.app c y = x}`. -/
def fiberFunctor {Y : C ⥤ Type w} (f : Y ⟶ X) : X.Elements ⥤ Type w where
  obj a := { y : Y.obj a.obj // f.app a.obj y = a.val }
  map {a b} g := TypeCat.ofHom fun y ↦
    ⟨Y.map g.hom y.val, by
      have h := ConcreteCategory.congr_hom (f.naturality g.hom) y.val
      exact h.trans ((congrArg (X.map g.hom) y.property).trans g.map_val)⟩
  map_id a := by
    ext y
    exact ConcreteCategory.congr_hom (Y.map_id a.obj) y.val
  map_comp g₁ g₂ := by
    ext y
    exact ConcreteCategory.congr_hom (Y.map_comp g₁.hom g₂.hom) y.val

/-- Canonical equivalence identifying `(fiberFunctor X f).obj a` with the fibre subtype
`{y : Y.obj a.obj // f.app a.obj y = a.val}`. -/
noncomputable def fiberFunctor.objEquiv {Y : C ⥤ Type w} (f : Y ⟶ X) (a : X.Elements) :
    (fiberFunctor X f).obj a ≃ { y : Y.obj a.obj // f.app a.obj y = a.val } :=
  Equiv.refl _

/-- Action of `(fiberFunctor X f).map g` on fibre elements, read through `fiberFunctor.objEquiv`. -/
@[simp]
lemma fiberFunctor.objEquiv_map_apply {Y : C ⥤ Type w} (f : Y ⟶ X) {a b : X.Elements} (g : a ⟶ b)
    (y : (fiberFunctor X f).obj a) :
    (fiberFunctor.objEquiv X f b ((fiberFunctor X f).map g y)).val =
      Y.map g.hom (fiberFunctor.objEquiv X f a y).val := by
  rfl

/-- Projection from the fibre functor `fiberFunctor X f` to `Elements.π X ⋙ Y`. -/
noncomputable def fiberFunctor.proj {Y : C ⥤ Type w} (f : Y ⟶ X) :
    fiberFunctor X f ⟶ Elements.π X ⋙ Y where
  app _ := TypeCat.ofHom fun y ↦ y.val
  naturality _ _ _ := rfl

/-- Evaluating `(fiberFunctor.proj X f).app a` returns the underlying element of `Y.obj a.obj`. -/
-- `show` normalizes the codomain `(Elements.π X ⋙ Y).obj a` to `Y.obj a.obj` for `simpNF`.
@[simp]
lemma fiberFunctor.proj_app_apply {Y : C ⥤ Type w} (f : Y ⟶ X) (a : X.Elements)
    (y : (fiberFunctor X f).obj a) :
    (show (fiberFunctor X f).obj a ⟶ Y.obj a.obj from (fiberFunctor.proj X f).app a) y =
      (fiberFunctor.objEquiv X f a y).val := by
  rfl

/-- Identification of the constant one-point functor on `X.Elements` with the fibre functor of
`𝟙 X`. -/
noncomputable def constPUnitIsoFiber :
    (Functor.const X.Elements).obj PUnit.{w + 1} ≅ fiberFunctor X (𝟙 X) :=
  NatIso.ofComponents
    (fun a ↦
      { hom := TypeCat.ofHom fun _ ↦ (fiberFunctor.objEquiv X (𝟙 X) a).symm ⟨a.val, rfl⟩
        inv := TypeCat.ofHom fun _ ↦ PUnit.unit
        hom_inv_id := by ext p; cases p; rfl
        inv_hom_id := by ext ⟨y, hy⟩; exact Subtype.ext hy.symm })
    fun f ↦ by
      ext p
      exact Subtype.ext f.map_val.symm

/-- Action of `(constPUnitIsoFiber X).hom.app a` read through `fiberFunctor.objEquiv`. -/
-- `show` and `@Subtype.val` normalize the functor-composition domain/codomain and fiber subtype
-- for `simpNF`.
@[simp]
lemma objEquiv_constPUnitIsoFiber_hom_app (a : X.Elements) (p : PUnit.{w + 1}) :
    @Subtype.val (X.obj a.obj) (fun y ↦ y = a.val)
      (fiberFunctor.objEquiv X (𝟙 X) a
        ((show PUnit.{w + 1} ⟶ (fiberFunctor X (𝟙 X)).obj a from
          (constPUnitIsoFiber X).hom.app a) p)) = a.val := by
  simp only [constPUnitIsoFiber, NatIso.ofComponents_hom_app, TypeCat.hom_ofHom,
    TypeCat.Fun.coe_mk]
  exact congrArg Subtype.val ((fiberFunctor.objEquiv X (𝟙 X) a).apply_symm_apply _)

end CategoryTheory.Functor
