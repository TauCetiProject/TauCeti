/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.AutomorphismGroup
public import TauCeti.CategoryTheory.Sites.Descent.PresheafHomMap
public import TauCeti.CategoryTheory.Sites.Descent.StrongTrans

/-!
# Functoriality and base change of automorphism group presheaves

For an object `x` of a pseudofunctor `F` over `U`, `F.automorphismPresheaf x` is the presheaf of
groups `(f : T ⟶ U) ↦ Aut (f^* x)` on `Over U`. This file compares these presheaves of groups for
different objects.

## Main declarations

* `CategoryTheory.Pseudofunctor.StrongTrans.automorphismPresheafMap η x`: the morphism of
  presheaves of groups `Aut (x) ⟶ Aut (η x)` induced by a strong transformation `η : F ⟶ G`, with
  `automorphismPresheafMap_id` and `automorphismPresheafMap_comp`.
* `CategoryTheory.Pseudofunctor.StrongTrans.isIso_automorphismPresheafMap`: it is an isomorphism
  when the components of `η` are fully faithful.
* `CategoryTheory.Pseudofunctor.automorphismPresheafIso e`: isomorphic objects have isomorphic
  presheaves of automorphism groups, by conjugation, naturally in `F`
  (`StrongTrans.automorphismPresheafIso_hom_naturality`).
* `CategoryTheory.Pseudofunctor.overMapCompAutomorphismPresheafIso x q`: for `q : V ⟶ U`, the
  presheaf of automorphisms of `q^* x` is the restriction along `q` of that of `x`, as presheaves
  of groups.
* `CategoryTheory.Pseudofunctor.StrongTrans.overMapCompAutomorphismPresheafIso_hom_naturality`:
  the morphism induced by `η` at `q^* x` is the restriction of the morphism induced at `x`.

## References

* [Stacks Project, Definition 101.5.3](https://stacks.math.columbia.edu/tag/06PP)
-/

public noncomputable section

open CategoryTheory Bicategory Opposite

namespace CategoryTheory.Pseudofunctor

open LocallyDiscreteOpToCat

universe w v v' u

variable {C : Type u} [Category.{v} C]
variable {F G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', w}} {U : C}

/-- Two local automorphisms are equal when their underlying morphisms are. -/
private lemma aut_ext {D : Type*} [Category D] {x : D} {a b : Aut x}
    (h : a.asIso.hom = b.asIso.hom) : a = b :=
  Aut.ext (Iso.ext h)

namespace StrongTrans

variable (η : F ⟶ G) (θ : G ⟶ H) (x : F.obj (.mk (op U)))

/-- **The morphism of automorphism groups induced by a strong transformation.** On `f : T ⟶ U` it
sends an automorphism of `f^* x` to its image under `η`, an automorphism of `f^* (η x)`. -/
def automorphismPresheafMap :
    F.automorphismPresheaf x ⟶
      G.automorphismPresheaf ((η.app (.mk (op U))).toFunctor.obj x) where
  app T := GrpCat.ofHom
    { toFun a := .of (asIso (η.mapPullHom a.asIso.hom))
      map_one' := aut_ext (η.mapPullHom_id T.unop.hom)
      map_mul' a b := aut_ext (η.mapPullHom_comp b.asIso.hom a.asIso.hom) }
  naturality T T' f := by
    apply GrpCat.hom_ext
    apply DFunLike.ext
    intro a
    exact aut_ext (η.mapPullHom_pullHom a.asIso.hom f.unop.left T'.unop.hom T'.unop.hom
      (Over.w f.unop) (Over.w f.unop))

/-- The image of a local automorphism is the image of its underlying morphism. -/
@[simp↓]
theorem automorphismPresheafMap_app_hom (T : (Over U)ᵒᵖ)
    (a : Aut ((F.map T.unop.hom.op.toLoc).toFunctor.obj x)) :
    (Aut.asIso ((η.automorphismPresheafMap x).app T a)).hom = η.mapPullHom a.asIso.hom :=
  (rfl)

/-- The identity induces the identity of automorphism groups. -/
@[simp]
theorem automorphismPresheafMap_id :
    (𝟙 F : F ⟶ F).automorphismPresheafMap x = 𝟙 (F.automorphismPresheaf x) := by
  apply NatTrans.ext
  funext T
  apply GrpCat.hom_ext
  apply DFunLike.ext
  intro a
  exact aut_ext (id_mapPullHom a.asIso.hom)

/-- A composite induces the composite of the morphisms of automorphism groups. -/
theorem automorphismPresheafMap_comp :
    (η ≫ θ).automorphismPresheafMap x = η.automorphismPresheafMap x ≫
      θ.automorphismPresheafMap ((η.app (.mk (op U))).toFunctor.obj x) := by
  apply NatTrans.ext
  funext T
  apply GrpCat.hom_ext
  apply DFunLike.ext
  intro a
  exact aut_ext (comp_mapPullHom η θ a.asIso.hom)

/-- The morphism of automorphism groups induced by `η` is bijective over every object over which
`η` is fully faithful. -/
theorem bijective_automorphismPresheafMap_app (T : (Over U)ᵒᵖ)
    (h : (η.app (.mk (op T.unop.left))).toFunctor.FullyFaithful) :
    Function.Bijective ((η.automorphismPresheafMap x).app T) := by
  let e := η.mapPullHomEquiv x x T.unop.hom T.unop.hom h
  have he (a) : e a = η.mapPullHom a := η.mapPullHomEquiv_apply x x _ _ h a
  refine ⟨fun a b hab ↦ aut_ext (e.injective ?_), fun b ↦ ?_⟩
  · rw [he, he]
    exact congrArg (fun c : Aut _ ↦ c.asIso.hom) hab
  · have : IsIso (e.symm b.asIso.hom) := by
      have := h.reflectsIsomorphisms
      rw [← isIso_iff_of_reflects_iso _ (η.app (.mk (op T.unop.left))).toFunctor,
        ← isIso_mapPullHom_iff, ← he, e.apply_symm_apply]
      infer_instance
    exact ⟨.of (asIso (e.symm b.asIso.hom)), aut_ext ((he _).symm.trans (e.apply_symm_apply _))⟩

/-- **Fully faithful transformations induce isomorphisms of automorphism groups.** -/
theorem isIso_automorphismPresheafMap
    (h : ∀ T : C, (η.app (.mk (op T))).toFunctor.FullyFaithful) :
    IsIso (η.automorphismPresheafMap x) := by
  have (T : (Over U)ᵒᵖ) : IsIso ((η.automorphismPresheafMap x).app T) :=
    (ConcreteCategory.isIso_iff_bijective _).2
      (η.bijective_automorphismPresheafMap_app x T (h _))
  exact NatIso.isIso_of_isIso_app _

end StrongTrans

variable (F)

section Iso

variable {x y : F.obj (.mk (op U))}

/-- **Isomorphic objects have isomorphic automorphism groups.** For `e : x ≅ y`, the isomorphism
of presheaves of groups which on `f : T ⟶ U` is conjugation by `f^* e`. -/
def automorphismPresheafIso (e : x ≅ y) : F.automorphismPresheaf x ≅ F.automorphismPresheaf y :=
  NatIso.ofComponents
    (fun T ↦ MulEquiv.toGrpIso (Aut.autMulEquivOfIso
      ((F.map T.unop.hom.op.toLoc).toFunctor.mapIso e)))
    (fun {T T'} f ↦ by
      apply GrpCat.hom_ext
      apply DFunLike.ext
      intro a
      apply aut_ext
      have h := ConcreteCategory.congr_hom
        ((F.presheafHomMap e.inv e.hom).naturality f) a.asIso.hom
      refine Eq.trans ?_ (h.trans ?_)
      · exact (F.presheafHomMap_app_apply e.inv e.hom T' _).symm
      · exact congrArg (fun p ↦ (F.presheafHom y y).map f p)
          (F.presheafHomMap_app_apply e.inv e.hom T _))

/-- The isomorphism `automorphismPresheafIso e` conjugates a local automorphism by `f^* e`. -/
@[simp↓]
theorem automorphismPresheafIso_hom_app_hom (e : x ≅ y) (T : (Over U)ᵒᵖ)
    (a : Aut ((F.map T.unop.hom.op.toLoc).toFunctor.obj x)) :
    (Aut.asIso ((F.automorphismPresheafIso e).hom.app T a)).hom =
      (F.map T.unop.hom.op.toLoc).toFunctor.map e.inv ≫ a.asIso.hom ≫
        (F.map T.unop.hom.op.toLoc).toFunctor.map e.hom :=
  (rfl)

variable {F} in
/-- **The map of automorphism groups is natural in the object.** For `e : x ≅ y`, conjugation by
`e` and by `η e` intertwine the morphisms induced by `η` at `x` and `y`. -/
theorem StrongTrans.automorphismPresheafIso_hom_naturality (η : F ⟶ G) (e : x ≅ y) :
    (F.automorphismPresheafIso e).hom ≫ η.automorphismPresheafMap y =
      η.automorphismPresheafMap x ≫
        (G.automorphismPresheafIso ((η.app (.mk (op U))).toFunctor.mapIso e)).hom := by
  apply NatTrans.ext
  funext T
  apply GrpCat.hom_ext
  apply DFunLike.ext
  intro a
  apply aut_ext
  refine (congrArg (fun p ↦ η.mapPullHom p) (F.automorphismPresheafIso_hom_app_hom e T a)).trans ?_
  rw [mapPullHom_comp, mapPullHom_comp, mapPullHom_map, mapPullHom_map]
  exact (G.automorphismPresheafIso_hom_app_hom ((η.app (.mk (op U))).toFunctor.mapIso e) T
    (.of (asIso (η.mapPullHom a.asIso.hom)))).symm

variable {F} in
/-- Whether `η` induces an isomorphism of automorphism groups at an object depends only on the
isomorphism class of the object. -/
theorem StrongTrans.isIso_automorphismPresheafMap_iff_of_iso (η : F ⟶ G) (e : x ≅ y) :
    IsIso (η.automorphismPresheafMap x) ↔ IsIso (η.automorphismPresheafMap y) := by
  rw [← isIso_comp_left_iff (F.automorphismPresheafIso e).hom (η.automorphismPresheafMap y),
    η.automorphismPresheafIso_hom_naturality e, isIso_comp_right_iff]

end Iso

variable (x : F.obj (.mk (op U))) {V : C} (q : V ⟶ U)

/-- **Base change of automorphism groups.** For `q : V ⟶ U`, the presheaf of groups of
automorphisms of `q^* x` on `Over V` is the restriction along `q` of that of `x`: over
`f : T ⟶ V`, the composition comparison `(f ≫ q)^* x ≅ f^* (q^* x)` identifies the
automorphisms. -/
def overMapCompAutomorphismPresheafIso :
    (Over.map q).op ⋙ F.automorphismPresheaf x ≅
      F.automorphismPresheaf ((F.map q.op.toLoc).toFunctor.obj x) :=
  NatIso.ofComponents
    (fun T ↦ MulEquiv.toGrpIso (Aut.autMulEquivOfIso
      ((Cat.Hom.toNatIso (F.mapComp' q.op.toLoc T.unop.hom.op.toLoc
        ((Over.map q).obj T.unop).hom.op.toLoc)).app x)))
    (fun {T T'} f ↦ by
      apply GrpCat.hom_ext
      apply DFunLike.ext
      intro a
      apply aut_ext
      have h := ConcreteCategory.congr_hom
        ((F.overMapCompPresheafHomIso x x q).hom.naturality f) a.asIso.hom
      refine Eq.trans ?_ (h.trans ?_)
      · exact (overMapCompPresheafHomIso_hom_app x x q T' _).symm
      · exact congrArg (fun p ↦ (F.presheafHom _ _).map f p)
          (overMapCompPresheafHomIso_hom_app x x q T _))

/-- The base change isomorphism conjugates a local automorphism by the composition comparison
`(f ≫ q)^* x ≅ f^* (q^* x)`. -/
theorem overMapCompAutomorphismPresheafIso_hom_app_hom (T : (Over V)ᵒᵖ)
    (a : Aut ((F.map ((Over.map q).obj T.unop).hom.op.toLoc).toFunctor.obj x)) :
    (Aut.asIso ((F.overMapCompAutomorphismPresheafIso x q).hom.app T a)).hom =
      (F.mapComp' q.op.toLoc T.unop.hom.op.toLoc
          ((Over.map q).obj T.unop).hom.op.toLoc).inv.toNatTrans.app x ≫ a.asIso.hom ≫
        (F.mapComp' q.op.toLoc T.unop.hom.op.toLoc
          ((Over.map q).obj T.unop).hom.op.toLoc).hom.toNatTrans.app x :=
  (rfl)

variable {F}

/-- **Base change of the map of automorphism groups.** Restricting along `q : V ⟶ U` the morphism
of automorphism groups induced by `η` at `x` gives the morphism induced by `η` at `q^* x`, through
the base change isomorphisms and the identification `η (q^* x) ≅ q^* (η x)`. -/
theorem StrongTrans.overMapCompAutomorphismPresheafIso_hom_naturality (η : F ⟶ G) :
    (F.overMapCompAutomorphismPresheafIso x q).hom ≫
        η.automorphismPresheafMap ((F.map q.op.toLoc).toFunctor.obj x) ≫
          (G.automorphismPresheafIso (η.naturalityObjIso q.op.toLoc x)).hom =
      Functor.whiskerLeft (Over.map q).op (η.automorphismPresheafMap x) ≫
        (G.overMapCompAutomorphismPresheafIso ((η.app (.mk (op U))).toFunctor.obj x) q).hom := by
  apply NatTrans.ext
  funext T
  apply GrpCat.hom_ext
  apply DFunLike.ext
  intro a
  apply aut_ext
  -- Over `T` both sides are composites of comparison isomorphisms with the image of `a`.
  have hF : (Aut.asIso ((η.automorphismPresheafMap ((F.map q.op.toLoc).toFunctor.obj x)).app T
      ((F.overMapCompAutomorphismPresheafIso x q).hom.app T a))).hom = η.mapPullHom
        ((F.mapComp' q.op.toLoc T.unop.hom.op.toLoc
          ((Over.map q).obj T.unop).hom.op.toLoc).inv.toNatTrans.app x ≫ a.asIso.hom ≫
            (F.mapComp' q.op.toLoc T.unop.hom.op.toLoc
              ((Over.map q).obj T.unop).hom.op.toLoc).hom.toNatTrans.app x) :=
    congrArg (fun p ↦ η.mapPullHom p) (F.overMapCompAutomorphismPresheafIso_hom_app_hom x q T a)
  rw [mapPullHom_comp, mapPullHom_comp,
    η.mapPullHom_mapComp'_hom q T.unop.hom ((Over.map q).obj T.unop).hom rfl x,
    η.mapPullHom_mapComp'_inv q T.unop.hom ((Over.map q).obj T.unop).hom rfl x,
    ← naturalityObjIso_hom, ← naturalityObjIso_inv] at hF
  refine (G.automorphismPresheafIso_hom_app_hom (η.naturalityObjIso q.op.toLoc x) T _).trans ?_
  refine Eq.trans ?_ (G.overMapCompAutomorphismPresheafIso_hom_app_hom _ q T
    (.of (asIso (η.mapPullHom a.asIso.hom)))).symm
  refine (congrArg (fun p ↦ _ ≫ p ≫ _) hF).trans ?_
  -- The images of the two naturality isomorphisms at `q` cancel.
  have aux {D : Type _} [Category D] {A B K K' : D} (e : A ≅ B) (k : B ⟶ K) (m : K ⟶ K')
      (k' : K' ⟶ B) :
      e.inv ≫ ((e.hom ≫ k) ≫ m ≫ k' ≫ e.inv) ≫ e.hom = k ≫ m ≫ k' := by simp
  exact aux ((G.map T.unop.hom.op.toLoc).toFunctor.mapIso (η.naturalityObjIso q.op.toLoc x)) _ _ _

/-- If `η` induces an isomorphism of automorphism groups at `x`, it does at every pullback
`q^* x`. -/
theorem StrongTrans.isIso_automorphismPresheafMap_pullback (η : F ⟶ G)
    [IsIso (η.automorphismPresheafMap x)] :
    IsIso (η.automorphismPresheafMap ((F.map q.op.toLoc).toFunctor.obj x)) := by
  have h : IsIso ((F.overMapCompAutomorphismPresheafIso x q).hom ≫
        η.automorphismPresheafMap ((F.map q.op.toLoc).toFunctor.obj x) ≫
          (G.automorphismPresheafIso (η.naturalityObjIso q.op.toLoc x)).hom) := by
    rw [η.overMapCompAutomorphismPresheafIso_hom_naturality]
    infer_instance
  rwa [isIso_comp_left_iff, isIso_comp_right_iff] at h

end CategoryTheory.Pseudofunctor
