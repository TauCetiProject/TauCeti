/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Subfunctor.Image
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import TauCeti.CategoryTheory.Sites.Descent.Discrete
import TauCeti.CategoryTheory.Sites.Descent.StrongTrans

/-!
# The essential image of a strong transformation to a discrete pseudofunctor

Let `q : X ⟶ ofPresheaf E` be a strong transformation from a `Cat`-valued pseudofunctor `X` to
the discrete pseudofunctor of a presheaf of types `E`. Its *essential image* is the subpresheaf of
`E` whose sections over `U` are the elements underlying the objects `q x` for `x` in the fibre of
`X` over `U`; it is stable under pullback by the naturality of `q`.

The transformation `q` factors through the discrete pseudofunctor of its essential image, by a
transformation whose components are essentially surjective, and which are full or faithful
whenever those of `q` are. So when `q` is fully faithful on every fibre, `X` is equivalent to the
discrete pseudofunctor of a subpresheaf of `E`: a category fibred in groupoids which is fully
faithful over a category fibred in sets is itself fibred in sets, up to equivalence. If moreover `X`
is a stack, the essential image is a sheaf. This is how a base change of a monomorphism of stacks
along a sheaf is identified with a subsheaf of it.

The essential image is unchanged by isomorphisms of transformations and by precomposition with
essentially surjective transformations, it is the image presheaf for the transformation induced
by a morphism of presheaves, and the essential image of the first projection of the 2-fibre product
of `ofPresheafMap β` with `q` is the preimage under `β` of that of `q`. For a base change
`E ×_Y X ⟶ E` of an arbitrary transformation `f : X ⟶ Y` along `y : ofPresheaf E ⟶ Y`, it consists
of the elements which `y` sends into the essential image of the component of `f`.

## Main declarations

* `CategoryTheory.Pseudofunctor.StrongTrans.essImage`: the essential image of
  `q : X ⟶ ofPresheaf E`, a subpresheaf of `E`.
* `CategoryTheory.Pseudofunctor.StrongTrans.toEssImage`: the corestriction of `q` to the discrete
  pseudofunctor of its essential image, whose components are equivalences when those of `q` are
  fully faithful.
* `CategoryTheory.Pseudofunctor.StrongTrans.toEssImageCompι`: the corestriction followed by the
  inclusion of the essential image is isomorphic to `q`.
* `CategoryTheory.Pseudofunctor.StrongTrans.isSheaf_essImage`: the essential image of a stack under
  a transformation which is fully faithful on fibres is a sheaf.
* `CategoryTheory.Pseudofunctor.StrongTrans.essImage_ofPresheafMap`: the essential image of the
  transformation induced by a morphism of presheaves is its image.
* `CategoryTheory.Pseudofunctor.StrongTrans.essImage_twoFiberProduct_fst`: the essential image of a
  base change of `q` along a morphism of presheaves is a preimage.
* `CategoryTheory.Pseudofunctor.StrongTrans.mem_essImage_twoFiberProduct_fst_iff`: the elements of
  the essential image of a base change to a presheaf.
-/

public section

universe w' w v u

namespace CategoryTheory.Pseudofunctor.StrongTrans

open Opposite TauCeti.Stack

attribute [local instance] uliftCategory

variable {C : Type u} [Category.{v} C] {E : Cᵒᵖ ⥤ Type w}
  {X X' : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, max w w'}}

/-- The *essential image* of a strong transformation `q : X ⟶ ofPresheaf E`: the subpresheaf of
`E` whose sections over `U` are the elements underlying the objects `q x`, for `x` in the fibre of
`X` over `U`. -/
def essImage (q : X ⟶ ofPresheaf.{w'} E) : Subfunctor E where
  obj U := {e | ∃ x : X.obj (.mk U), ((q.app (.mk U)).toFunctor.obj x).down.as = e}
  map {U V} i := by
    rintro _ ⟨x, rfl⟩
    -- The naturality isomorphism of `q` at `i` is an equality in a discrete fibre.
    exact ⟨(X.map i.toLoc).toFunctor.obj x,
      ofPresheaf.eq_of_hom (X := V) ((q.naturality i.toLoc).hom.toNatTrans.app x)⟩

/-- An element of `E` lies in the essential image of `q` exactly when it underlies some `q x`. -/
lemma mem_essImage_iff (q : X ⟶ ofPresheaf.{w'} E) {U : Cᵒᵖ} (e : E.obj U) :
    e ∈ (essImage q).obj U ↔
      ∃ x : X.obj (.mk U), ofPresheaf.objEquiv U ((q.app (.mk U)).toFunctor.obj x) = e :=
  Iff.rfl

/-- The element underlying `q x` lies in the essential image of `q`. -/
@[simp]
lemma objEquiv_app_obj_mem_essImage (q : X ⟶ ofPresheaf.{w'} E) {U : Cᵒᵖ}
    (x : X.obj (.mk U)) :
    ofPresheaf.objEquiv U ((q.app (.mk U)).toFunctor.obj x) ∈ (essImage q).obj U :=
  ⟨x, rfl⟩

/-- Isomorphic strong transformations have the same essential image. -/
lemma essImage_eq_of_iso {q q' : X ⟶ ofPresheaf.{w'} E} (e : q ≅ q') :
    essImage q = essImage q' := by
  -- The components of `e` are equalities in discrete fibres.
  have h (U : Cᵒᵖ) (x : X.obj (.mk U)) :
      ofPresheaf.objEquiv U ((q.app (.mk U)).toFunctor.obj x) =
        ofPresheaf.objEquiv U ((q'.app (.mk U)).toFunctor.obj x) :=
    ofPresheaf.eq_of_hom (X := U) ((e.hom.as.app (.mk U)).toNatTrans.app x)
  ext U e
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, (h U x).symm.trans hx⟩, fun ⟨x, hx⟩ ↦ ⟨x, (h U x).trans hx⟩⟩

/-- Precomposition with a strong transformation whose components are essentially surjective does
not change the essential image. -/
@[simp]
lemma essImage_comp_of_essSurj (φ : X' ⟶ X) [∀ U, (φ.app U).toFunctor.EssSurj]
    (q : X ⟶ ofPresheaf.{w'} E) : essImage (φ ≫ q) = essImage q := by
  ext U e
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨(φ.app (.mk U)).toFunctor.obj x, hx⟩, fun ⟨x, hx⟩ ↦ ?_⟩
  -- Every object `x` is isomorphic to some `φ x'`, and `q` turns the isomorphism into an equality.
  let Φ := (φ.app (.mk U)).toFunctor
  exact ⟨Φ.objPreimage x, (ofPresheaf.eq_of_hom (X := U)
    ((q.app (.mk U)).toFunctor.map (Φ.objObjPreimageIso x).hom)).trans hx⟩

/-- The essential image of the strong transformation induced by a morphism of presheaves is the
image of that morphism. -/
@[simp]
lemma essImage_ofPresheafMap {P : Cᵒᵖ ⥤ Type w} (α : P ⟶ E) :
    essImage (ofPresheafMap.{w'} α) = Subfunctor.range α := by
  ext U e
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x.down.as, hx⟩, fun ⟨x, hx⟩ ↦ ⟨⟨⟨x⟩⟩, hx⟩⟩

/-- The *corestriction* of `q : X ⟶ ofPresheaf E` to the discrete pseudofunctor of its essential
image: it sends an object `x` to the element underlying `q x`. -/
def toEssImage (q : X ⟶ ofPresheaf.{w'} E) : X ⟶ ofPresheaf.{w'} (essImage q).toFunctor where
  app a := Functor.toCatHom
    { obj x := ⟨⟨⟨((q.app a).toFunctor.obj x).down.as, x, rfl⟩⟩⟩
      map φ := ofPresheaf.homMk (X := a.as)
        (Subtype.ext (ofPresheaf.eq_of_hom (X := a.as) ((q.app a).toFunctor.map φ)))
      map_id _ := Subsingleton.elim _ _
      map_comp _ _ := Subsingleton.elim _ _ }
  -- The two composites send `x` to the elements underlying `q (X.map f x)` and
  -- `E.map f (q x)`, which agree by the naturality of `q`; all coherence conditions hold because
  -- the fibres are discrete.
  naturality f := Cat.Hom.isoMk (NatIso.ofComponents
    (fun x ↦ ofPresheaf.isoMk
      (Subtype.ext (ofPresheaf.eq_of_hom (X := _) ((q.naturality f).hom.toNatTrans.app x))))
    (fun _ ↦ Subsingleton.elim _ _))
  naturality_naturality _ := by ext; exact Subsingleton.elim _ _
  naturality_id _ := by ext; exact Subsingleton.elim _ _
  naturality_comp _ _ := by ext; exact Subsingleton.elim _ _

/-- The corestriction sends `x` to the element underlying `q x`. -/
lemma coe_objEquiv_toEssImage_app_obj (q : X ⟶ ofPresheaf.{w'} E) {U : Cᵒᵖ}
    (x : X.obj (.mk U)) :
    (ofPresheaf.objEquiv U (((toEssImage q).app (.mk U)).toFunctor.obj x)).val =
      ofPresheaf.objEquiv U ((q.app (.mk U)).toFunctor.obj x) :=
  (rfl)

/-- The corestriction of `q` followed by the inclusion of the essential image is isomorphic
to `q`. -/
def toEssImageCompι (q : X ⟶ ofPresheaf.{w'} E) :
    toEssImage q ≫ ofPresheafMap (essImage q).ι ≅ q :=
  StrongTrans.isoMk
    (fun _ ↦ Cat.Hom.isoMk (NatIso.ofComponents (fun _ ↦ ofPresheaf.isoMk rfl)
      (fun _ ↦ Subsingleton.elim (α := (_ : ULift.{w'} (Discrete _)) ⟶ _) _ _)))
    (fun _ ↦ by ext; exact Subsingleton.elim _ _)

/-- The components of the corestriction are essentially surjective. -/
instance essSurj_toEssImage_app (q : X ⟶ ofPresheaf.{w'} E) (a : LocallyDiscrete Cᵒᵖ) :
    ((toEssImage q).app a).toFunctor.EssSurj :=
  ⟨fun ⟨⟨⟨_, x, hx⟩⟩⟩ ↦ ⟨x, ⟨ofPresheaf.isoMk (X := a.as) (Subtype.ext hx)⟩⟩⟩

/-- The components of the corestriction are faithful when those of `q` are. -/
instance faithful_toEssImage_app (q : X ⟶ ofPresheaf.{w'} E) (a : LocallyDiscrete Cᵒᵖ)
    [(q.app a).toFunctor.Faithful] : ((toEssImage q).app a).toFunctor.Faithful :=
  ⟨fun _ ↦ (q.app a).toFunctor.map_injective (Subsingleton.elim _ _)⟩

/-- The components of the corestriction are full when those of `q` are. -/
instance full_toEssImage_app (q : X ⟶ ofPresheaf.{w'} E) (a : LocallyDiscrete Cᵒᵖ)
    [(q.app a).toFunctor.Full] : ((toEssImage q).app a).toFunctor.Full :=
  ⟨fun φ ↦ ⟨(q.app a).toFunctor.preimage
    (ofPresheaf.homMk (X := a.as) (congrArg Subtype.val (ofPresheaf.eq_of_hom (X := a.as) φ))),
    Subsingleton.elim _ _⟩⟩

/-- The components of the corestriction are equivalences when those of `q` are fully
faithful. -/
instance isEquivalence_toEssImage_app (q : X ⟶ ofPresheaf.{w'} E) (a : LocallyDiscrete Cᵒᵖ)
    [(q.app a).toFunctor.Full] [(q.app a).toFunctor.Faithful] :
    ((toEssImage q).app a).toFunctor.IsEquivalence where

/-- If `X` is a stack and `q : X ⟶ ofPresheaf E` is fully faithful on fibres, then the essential
image of `q` is a sheaf. The presheaf `E` need not be one. -/
theorem isSheaf_essImage (J : GrothendieckTopology C) [X.IsStack J] (q : X ⟶ ofPresheaf.{w'} E)
    [∀ a, (q.app a).toFunctor.Full] [∀ a, (q.app a).toFunctor.Faithful] :
    Presieve.IsSheaf J (essImage q).toFunctor :=
  (isStack_ofPresheaf_iff.{w'} _ J).1
    ((isStack_iff_of_isEquivalence (toEssImage q) fun _ ↦ inferInstance).1 inferInstance)

/-- **Essential image of a base change.** For a morphism of presheaves `β : E' ⟶ E`, the essential
image of the first projection `E' ×_E X ⟶ E'` of the 2-fibre product of `ofPresheafMap β` and
`q : X ⟶ ofPresheaf E` is the preimage under `β` of the essential image of `q`. -/
@[simp]
lemma essImage_twoFiberProduct_fst {E' : Cᵒᵖ ⥤ Type w} (β : E' ⟶ E)
    (q : X ⟶ ofPresheaf.{w'} E) :
    essImage (twoFiberProduct.fst (ofPresheafMap.{w'} β) q) = (essImage q).preimage β := by
  ext U e
  refine ⟨fun ⟨z, hz⟩ ↦ ⟨z.snd, ?_⟩, fun ⟨x, hx⟩ ↦ ?_⟩
  · -- The structure isomorphism of `z` is an equality `β z.fst = q z.snd`.
    rw [← hz]
    exact (ofPresheaf.eq_of_hom (X := U) z.iso.hom).symm
  · exact ⟨⟨⟨⟨e⟩⟩, x, ofPresheaf.isoMk (X := U) hx.symm⟩, rfl⟩

/-- **Elements of the essential image of a base change.** For `y : ofPresheaf E ⟶ Y` and
`f : X ⟶ Y`, an element `e` of `E` lies in the essential image of the first projection
`E ×_Y X ⟶ E` of the 2-fibre product exactly when `y e` is isomorphic to a value of `f`. -/
lemma mem_essImage_twoFiberProduct_fst_iff
    {Y : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, max w w'}}
    (y : ofPresheaf.{w'} E ⟶ Y) (f : X ⟶ Y) {U : Cᵒᵖ} (e : E.obj U) :
    e ∈ (essImage (twoFiberProduct.fst y f)).obj U ↔
      (f.app (.mk U)).toFunctor.essImage
        ((y.app (.mk U)).toFunctor.obj ((ofPresheaf.objEquiv U).symm e)) := by
  rw [← twoFiberProduct.essImage_fst_app_iff, mem_essImage_iff]
  -- Isomorphic objects of the discrete fibre of `ofPresheaf E` are equal.
  exact exists_congr fun z ↦ ⟨fun hz ↦ ⟨eqToIso ((Equiv.eq_symm_apply _).2 hz)⟩,
    fun ⟨a⟩ ↦ (ofPresheaf.eq_of_hom (X := U) a.hom).trans (Equiv.apply_symm_apply _ e)⟩

end CategoryTheory.Pseudofunctor.StrongTrans
