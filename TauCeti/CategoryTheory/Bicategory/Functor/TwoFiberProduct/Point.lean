/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.Pi
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

/-!
# The 2-fibre product over a point

Let `α : F ⟶ H` be a strong transformation between pseudofunctors `LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat`, and
let `q : terminal ⟶ H` be a point of `H`. The 2-fibre product `twoFiberProduct α q` classifies
objects `x` of `F` with an isomorphism between `α x` and the point. Its objects are triples
`(x, s, e)`, in which `s` is the unique object of the fibre of the terminal pseudofunctor; this file
provides the interface in which `s` does not appear. Vector bundles and shtukas with level structure
are examples, for a restriction `α` and the trivial object `q`.

The first projection `twoFiberProduct α q ⟶ F` is faithful on every fibre, by instance search.

## Main declarations

* `TauCeti.Stack.twoFiberProduct.overPoint.mk`,
  `TauCeti.Stack.twoFiberProduct.overPoint.structureIso`: the object given by an object `x` of `F`
  and an isomorphism of `α x` with the point, and the isomorphism of an object;
* `TauCeti.Stack.twoFiberProduct.overPoint.exists_fst_eq_iff`: a morphism of `F` comes from a
  morphism of the 2-fibre product if and only if it is compatible with these isomorphisms;
* `TauCeti.Stack.twoFiberProduct.overPoint.isoMk`: the corresponding construction of isomorphisms.
-/

public section

open CategoryTheory Bicategory Limits CategoricalPullback
open scoped Pseudofunctor.StrongTrans

universe u' v' v u

namespace TauCeti.Stack.twoFiberProduct.overPoint

variable {C : Type u} [Category.{v} C]
  {F H : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', max u' v'}} {α : F ⟶ H} {q : terminal ⟶ H}
  {X : LocallyDiscrete Cᵒᵖ}

-- The body is exposed because the statement of `structureIso_mk` compares isomorphisms whose
-- sources involve the object underlying `mk x φ`.
/-- The object of the 2-fibre product over the point `q` given by an object `x` of `F` and an
isomorphism of `α x` with the point. -/
@[expose]
def mk (x : F.obj X) (φ : (α.app X).toFunctor.obj x ≅ (q.app X).toFunctor.obj default) :
    (twoFiberProduct.{u', v'} α q).obj X :=
  ⟨x, default, φ⟩

/-- The object underlying `mk x φ` is `x`. -/
@[simp]
lemma mk_fst (x : F.obj X) (φ : (α.app X).toFunctor.obj x ≅ (q.app X).toFunctor.obj default) :
    (mk x φ).fst = x := (rfl)

/-- The isomorphism of `α x` with the point, for an object of the 2-fibre product with underlying
object `x`. -/
def structureIso (x : (twoFiberProduct.{u', v'} α q).obj X) :
    (α.app X).toFunctor.obj x.fst ≅ (q.app X).toFunctor.obj default :=
  x.iso ≪≫ (q.app X).toFunctor.mapIso (eqToIso (Unique.eq_default x.snd))

/-- The isomorphism `structureIso x` is the third component of `x`, followed by the image under `q`
of the equality of the second component of `x` with the unique object. -/
lemma structureIso_hom (x : (twoFiberProduct.{u', v'} α q).obj X) :
    (structureIso x).hom =
      x.iso.hom ≫ (q.app X).toFunctor.map (eqToHom (Unique.eq_default x.snd)) := (rfl)

/-- The inverse of `structureIso x`, as in `structureIso_hom`. -/
lemma structureIso_inv (x : (twoFiberProduct.{u', v'} α q).obj X) :
    (structureIso x).inv =
      (q.app X).toFunctor.map (eqToHom (Unique.eq_default x.snd).symm) ≫ x.iso.inv := (rfl)

/-- The isomorphism of `mk x φ` with the point is `φ`. -/
@[simp]
lemma structureIso_mk (x : F.obj X)
    (φ : (α.app X).toFunctor.obj x ≅ (q.app X).toFunctor.obj default) :
    structureIso (mk x φ) = φ :=
  -- The second component of `mk x φ` is `default`, so the `eqToHom` is an identity.
  Iso.ext ((congrArg (φ.hom ≫ ·) ((q.app X).toFunctor.map_id _)).trans (Category.comp_id _))

/-- An object of the 2-fibre product is given by its underlying object and its isomorphism with the
point. -/
@[simp]
lemma mk_structureIso (x : (twoFiberProduct.{u', v'} α q).obj X) :
    mk x.fst (structureIso x) = x := by
  obtain ⟨x, s, φ⟩ := x
  obtain rfl := Unique.eq_default s
  exact congrArg (mk x) (structureIso_mk x φ)

/-- The isomorphism with the point of the pullback of `x` along `f` is the pullback of that of `x`,
up to the naturality isomorphisms of `α` and `q`. The last factor is the image under `q` of the
equality between the pullback of the unique object and the unique object. -/
@[simp]
lemma structureIso_map_obj_hom {Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y)
    (x : (twoFiberProduct.{u', v'} α q).obj X) :
    (structureIso (((twoFiberProduct.{u', v'} α q).map f).toFunctor.obj x)).hom =
      (α.naturality f).hom.toNatTrans.app x.fst ≫
        (H.map f).toFunctor.map (structureIso x).hom ≫
          (q.naturality f).inv.toNatTrans.app default ≫
            (q.app Y).toFunctor.map (eqToHom (Unique.eq_default _)) := by
  obtain ⟨y, φ, rfl⟩ : ∃ y φ, mk y φ = x := ⟨_, _, mk_structureIso x⟩
  -- This is `mapIso_hom`, because the components of `mk y φ` are `y`, `default` and `φ` by
  -- definition, and the third component of the pullback is `mapIso` by `map_obj_iso'`.
  have h : (((twoFiberProduct.{u', v'} α q).map f).toFunctor.obj (mk y φ)).iso.hom =
      (α.naturality f).hom.toNatTrans.app y ≫ (H.map f).toFunctor.map φ.hom ≫
        (q.naturality f).inv.toNatTrans.app default :=
    mapIso_hom α q f.as (mk y φ)
  rw [structureIso_mk, structureIso_hom]
  exact (congrArg (· ≫ _) h).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))

/-- The inverse of the isomorphism with the point of the pullback of `x` along `f`, as in
`structureIso_map_obj_hom`. -/
@[simp]
lemma structureIso_map_obj_inv {Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y)
    (x : (twoFiberProduct.{u', v'} α q).obj X) :
    (structureIso (((twoFiberProduct.{u', v'} α q).map f).toFunctor.obj x)).inv =
      (q.app Y).toFunctor.map (eqToHom (Unique.eq_default _).symm) ≫
        (q.naturality f).hom.toNatTrans.app default ≫
          (H.map f).toFunctor.map (structureIso x).inv ≫
            (α.naturality f).inv.toNatTrans.app x.fst := by
  -- The right side of `structureIso_map_obj_hom` is the morphism of the following isomorphism.
  let e := (Cat.Hom.toNatIso (α.naturality f)).app x.fst ≪≫
    (H.map f).toFunctor.mapIso (structureIso x) ≪≫
      ((Cat.Hom.toNatIso (q.naturality f)).app default).symm ≪≫
        (q.app Y).toFunctor.mapIso (eqToIso (Unique.eq_default _))
  exact (congrArg Iso.inv (Iso.ext (β := e) (structureIso_map_obj_hom f x))).trans
    ((Category.assoc _ _ _).trans (Category.assoc _ _ _))

/-- Morphisms of the 2-fibre product are compatible with the isomorphisms with the point. -/
@[reassoc (attr := simp)]
lemma map_fst_comp_structureIso_hom {x y : (twoFiberProduct.{u', v'} α q).obj X} (f : x ⟶ y) :
    (α.app X).toFunctor.map f.fst ≫ (structureIso y).hom = (structureIso x).hom := by
  rw [structureIso_hom, structureIso_hom, ← Category.assoc, f.w, Category.assoc,
    ← CategoryTheory.Functor.map_comp]
  exact congrArg (fun g ↦ _ ≫ (q.app X).toFunctor.map g) (Subsingleton.elim _ _)

/-- **Morphisms of objects of the 2-fibre product over a point.** A morphism `a` between the
underlying objects comes from a morphism of the 2-fibre product if and only if it is compatible with
the isomorphisms with the point. -/
lemma exists_fst_eq_iff {x y : (twoFiberProduct.{u', v'} α q).obj X} (a : x.fst ⟶ y.fst) :
    (∃ f : x ⟶ y, f.fst = a) ↔
      (α.app X).toFunctor.map a ≫ (structureIso y).hom = (structureIso x).hom := by
  refine ⟨?_, fun h ↦ ⟨⟨a, eqToHom (Subsingleton.elim _ _), ?_⟩, rfl⟩⟩
  · rintro ⟨f, rfl⟩
    exact map_fst_comp_structureIso_hom f
  · rw [← cancel_mono ((q.app X).toFunctor.map (eqToHom (Unique.eq_default y.snd))),
      Category.assoc, Category.assoc, ← structureIso_hom, h, structureIso_hom,
      ← CategoryTheory.Functor.map_comp]
    exact congrArg (fun g ↦ _ ≫ (q.app X).toFunctor.map g) (Subsingleton.elim _ _)

/-- An isomorphism of objects of the 2-fibre product over a point, from an isomorphism `a` of the
underlying objects which is compatible with the isomorphisms with the point. -/
def isoMk {x y : (twoFiberProduct.{u', v'} α q).obj X} (a : x.fst ≅ y.fst)
    (h : (α.app X).toFunctor.map a.hom ≫ (structureIso y).hom = (structureIso x).hom) : x ≅ y :=
  CategoricalPullback.mkIso a (eqToIso (Subsingleton.elim _ _)) (by
    obtain ⟨f, hf⟩ := (exists_fst_eq_iff a.hom).mpr h
    rw [← hf]
    exact f.w.trans (congrArg (fun g ↦ _ ≫ (q.app X).toFunctor.map g) (Subsingleton.elim _ _)))

/-- The morphism underlying `isoMk a h` is `a`. -/
@[simp]
lemma isoMk_hom_fst {x y : (twoFiberProduct.{u', v'} α q).obj X} (a : x.fst ≅ y.fst)
    (h : (α.app X).toFunctor.map a.hom ≫ (structureIso y).hom = (structureIso x).hom) :
    (isoMk a h).hom.fst = a.hom := (rfl)

/-- The morphism underlying the inverse of `isoMk a h` is the inverse of `a`. -/
@[simp]
lemma isoMk_inv_fst {x y : (twoFiberProduct.{u', v'} α q).obj X} (a : x.fst ≅ y.fst)
    (h : (α.app X).toFunctor.map a.hom ≫ (structureIso y).hom = (structureIso x).hom) :
    (isoMk a h).inv.fst = a.inv := (rfl)

end TauCeti.Stack.twoFiberProduct.overPoint

end
