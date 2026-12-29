/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Aut.Basic
public import TauCeti.CategoryTheory.Sites.Descent.AutomorphismGroup
public import TauCeti.CategoryTheory.Sites.Descent.PresheafHomMap
public import TauCeti.CategoryTheory.Sites.Descent.StrongTrans

/-!
# Functoriality and base change of automorphism group presheaves

For an object `x` of a pseudofunctor `F` over `U`, `F.automorphismPresheaf x` is the presheaf of
groups `(f : T ⟶ U) ↦ Aut (f^* x)` on `Over U`. This file compares these presheaves of groups for
different objects.

## Main declarations

* `CategoryTheory.Pseudofunctor.automorphismPresheaf_hom_ext`: morphisms into a presheaf of
  automorphism groups are determined by the underlying morphisms of their values.
* `CategoryTheory.Pseudofunctor.StrongTrans.automorphismPresheafMap η x`: the morphism of
  presheaves of groups `Aut (x) ⟶ Aut (η x)` induced by a strong transformation `η : F ⟶ G`, with
  `automorphismPresheafMap_id` and `automorphismPresheafMap_comp`.
* `CategoryTheory.Pseudofunctor.StrongTrans.isIso_automorphismPresheafMap`: it is an isomorphism
  when the components of `η` are fully faithful.
* `CategoryTheory.Pseudofunctor.automorphismPresheafIso e`: isomorphic objects have isomorphic
  presheaves of automorphism groups, by conjugation, compatibly with identities, inverses and
  composition, and naturally in `F`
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

section ext

variable {x : F.obj (.mk (op U))}

/-- Two group homomorphisms into a group of local automorphisms are equal when they agree on
underlying morphisms. -/
lemma automorphismPresheaf_obj_hom_ext {A : GrpCat.{v'}} {T : (Over U)ᵒᵖ}
    {φ ψ : A ⟶ (F.automorphismPresheaf x).obj T}
    (h : ∀ a, (Aut.asIso (φ a)).hom = (Aut.asIso (ψ a)).hom) : φ = ψ :=
  GrpCat.hom_ext (DFunLike.ext _ _ fun a ↦ Aut.ext_asIso_hom (h a))

/-- Two morphisms into a presheaf of automorphism groups are equal when they agree on underlying
morphisms. -/
lemma automorphismPresheaf_hom_ext {P : (Over U)ᵒᵖ ⥤ GrpCat.{v'}}
    {φ ψ : P ⟶ F.automorphismPresheaf x}
    (h : ∀ T a, (Aut.asIso (φ.app T a)).hom = (Aut.asIso (ψ.app T a)).hom) : φ = ψ :=
  NatTrans.ext (funext fun T ↦ automorphismPresheaf_obj_hom_ext (h T))

/-- A family of group homomorphisms into the automorphism groups of the pullbacks of `x` is natural
when its underlying morphisms are given by a morphism `ν` of presheaves of morphisms, read through
maps `ι` compatible with restriction. -/
private lemma naturality_of_presheafHom {P : (Over U)ᵒᵖ ⥤ GrpCat.{v'}}
    {Q : (Over U)ᵒᵖ ⥤ Type v'} (ι : ∀ T, P.obj T → Q.obj T)
    (hι : ∀ {T T'} (f : T ⟶ T') a, ι T' (P.map f a) = Q.map f (ι T a))
    (ν : Q ⟶ F.presheafHom x x) (φ : ∀ T, P.obj T ⟶ (F.automorphismPresheaf x).obj T)
    (hφ : ∀ T a, (Aut.asIso (φ T a)).hom = ν.app T (ι T a)) {T T' : (Over U)ᵒᵖ} (f : T ⟶ T') :
    P.map f ≫ φ T' = φ T ≫ (F.automorphismPresheaf x).map f := by
  refine automorphismPresheaf_obj_hom_ext fun a ↦ ?_
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hφ, hι,
    NatTrans.naturality_apply ν f (ι T a), ← hφ]
  exact (F.automorphismPresheaf_map_hom x f _).symm

end ext

namespace StrongTrans

variable (η : F ⟶ G) (θ : G ⟶ H) (x : F.obj (.mk (op U)))

/-- **The morphism of automorphism groups induced by a strong transformation.** On `f : T ⟶ U` it
sends an automorphism of `f^* x` to its image under `η`, an automorphism of `f^* (η x)`. -/
def automorphismPresheafMap :
    F.automorphismPresheaf x ⟶
      G.automorphismPresheaf ((η.app (.mk (op U))).toFunctor.obj x) where
  app T := GrpCat.ofHom
    { toFun a := .of (asIso (η.mapPullHom a.asIso.hom))
      map_one' := Aut.ext_asIso_hom (η.mapPullHom_id T.unop.hom)
      map_mul' a b := Aut.ext_asIso_hom (η.mapPullHom_comp b.asIso.hom a.asIso.hom) }
  naturality _ T' f := automorphismPresheaf_obj_hom_ext fun a ↦
    η.mapPullHom_pullHom a.asIso.hom f.unop.left T'.unop.hom T'.unop.hom (Over.w f.unop)
      (Over.w f.unop)

/-- The image of a local automorphism is the image of its underlying morphism. -/
@[simp↓]
theorem automorphismPresheafMap_app_hom (T : (Over U)ᵒᵖ)
    (a : Aut ((F.map T.unop.hom.op.toLoc).toFunctor.obj x)) :
    (Aut.asIso ((η.automorphismPresheafMap x).app T a)).hom = η.mapPullHom a.asIso.hom :=
  (rfl)

/-- The identity induces the identity of automorphism groups. -/
@[simp]
theorem automorphismPresheafMap_id :
    (𝟙 F : F ⟶ F).automorphismPresheafMap x = 𝟙 (F.automorphismPresheaf x) :=
  automorphismPresheaf_hom_ext fun _ a ↦ id_mapPullHom a.asIso.hom

/-- A composite induces the composite of the morphisms of automorphism groups. -/
theorem automorphismPresheafMap_comp :
    (η ≫ θ).automorphismPresheafMap x = η.automorphismPresheafMap x ≫
      θ.automorphismPresheafMap ((η.app (.mk (op U))).toFunctor.obj x) :=
  automorphismPresheaf_hom_ext fun _ a ↦ comp_mapPullHom η θ a.asIso.hom

/-- The morphism of automorphism groups induced by `η` is bijective over every object over which
`η` is fully faithful. -/
theorem bijective_automorphismPresheafMap_app (T : (Over U)ᵒᵖ)
    (h : (η.app (.mk (op T.unop.left))).toFunctor.FullyFaithful) :
    Function.Bijective ((η.automorphismPresheafMap x).app T) := by
  let e := η.mapPullHomEquiv x x T.unop.hom T.unop.hom h
  have he (a) : e a = η.mapPullHom a := η.mapPullHomEquiv_apply x x _ _ h a
  refine ⟨fun a b hab ↦ Aut.ext_asIso_hom (e.injective ?_), fun b ↦ ?_⟩
  · rw [he, he]
    exact congrArg (fun c : Aut _ ↦ c.asIso.hom) hab
  · have : IsIso (e.symm b.asIso.hom) := by
      have := h.reflectsIsomorphisms
      rw [← isIso_iff_of_reflects_iso _ (η.app (.mk (op T.unop.left))).toFunctor,
        ← isIso_mapPullHom_iff, ← he, e.apply_symm_apply]
      infer_instance
    exact ⟨.of (asIso (e.symm b.asIso.hom)),
      Aut.ext_asIso_hom ((he _).symm.trans (e.apply_symm_apply _))⟩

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
    (naturality_of_presheafHom (P := F.automorphismPresheaf x) (fun _ a ↦ a.asIso.hom)
      (F.automorphismPresheaf_map_hom x) (F.presheafHomMap e.inv e.hom)
      (fun T ↦ (Aut.autMulEquivOfIso ((F.map T.unop.hom.op.toLoc).toFunctor.mapIso e)).toGrpIso.hom)
      fun T _ ↦ (F.presheafHomMap_app_apply e.inv e.hom T _).symm)

/-- The isomorphism `automorphismPresheafIso e` conjugates a local automorphism by `f^* e`. -/
@[simp↓]
theorem automorphismPresheafIso_hom_app_hom (e : x ≅ y) (T : (Over U)ᵒᵖ)
    (a : Aut ((F.map T.unop.hom.op.toLoc).toFunctor.obj x)) :
    (Aut.asIso ((F.automorphismPresheafIso e).hom.app T a)).hom =
      (F.map T.unop.hom.op.toLoc).toFunctor.map e.inv ≫ a.asIso.hom ≫
        (F.map T.unop.hom.op.toLoc).toFunctor.map e.hom :=
  (rfl)

/-- The inverse of `automorphismPresheafIso e` conjugates a local automorphism by `f^* e⁻¹`. -/
@[simp↓]
theorem automorphismPresheafIso_inv_app_hom (e : x ≅ y) (T : (Over U)ᵒᵖ)
    (a : Aut ((F.map T.unop.hom.op.toLoc).toFunctor.obj y)) :
    (Aut.asIso ((F.automorphismPresheafIso e).inv.app T a)).hom =
      (F.map T.unop.hom.op.toLoc).toFunctor.map e.hom ≫ a.asIso.hom ≫
        (F.map T.unop.hom.op.toLoc).toFunctor.map e.inv :=
  (rfl)

/-- Conjugation by the identity is the identity. -/
@[simp]
theorem automorphismPresheafIso_refl (x : F.obj (.mk (op U))) :
    F.automorphismPresheafIso (.refl x) = .refl _ := by
  refine Iso.ext (automorphismPresheaf_hom_ext fun T a ↦ ?_)
  -- `rw` cannot match `automorphismPresheafIso_hom_app_hom`: here `a` is a section of
  -- `F.automorphismPresheaf x`, and it is an automorphism of the pullback of `x` only after
  -- unfolding that presheaf.
  refine (F.automorphismPresheafIso_hom_app_hom (.refl x) T a).trans ?_
  simp

/-- Conjugation by the inverse of `e` is the inverse of conjugation by `e`. -/
@[simp]
theorem automorphismPresheafIso_symm (e : x ≅ y) :
    F.automorphismPresheafIso e.symm = (F.automorphismPresheafIso e).symm :=
  -- Both morphisms are conjugation by the pullback of `e.inv`.
  Iso.ext (automorphismPresheaf_hom_ext fun T a ↦
    (F.automorphismPresheafIso_hom_app_hom e.symm T a).trans
      (F.automorphismPresheafIso_inv_app_hom e T a).symm)

/-- Conjugation by a composite is the composite of the conjugations. -/
theorem automorphismPresheafIso_trans {z : F.obj (.mk (op U))} (e : x ≅ y) (e' : y ≅ z) :
    F.automorphismPresheafIso (e ≪≫ e') =
      F.automorphismPresheafIso e ≪≫ F.automorphismPresheafIso e' := by
  refine Iso.ext (automorphismPresheaf_hom_ext fun T a ↦ ?_)
  rw [Iso.trans_hom, NatTrans.comp_app, ConcreteCategory.comp_apply]
  -- As in `automorphismPresheafIso_refl`, `rw` cannot match `automorphismPresheafIso_hom_app_hom`,
  -- so it is applied as a term to each of the three conjugations.
  refine (F.automorphismPresheafIso_hom_app_hom (e ≪≫ e') T a).trans
    (.trans ?_ (F.automorphismPresheafIso_hom_app_hom e' T _).symm)
  refine .trans ?_ (congrArg (fun b ↦ _ ≫ b ≫ _)
    (F.automorphismPresheafIso_hom_app_hom e T a).symm)
  simp

variable {F} in
/-- **The map of automorphism groups is natural in the object.** For `e : x ≅ y`, conjugation by
`e` and by `η e` intertwine the morphisms induced by `η` at `x` and `y`. -/
theorem StrongTrans.automorphismPresheafIso_hom_naturality (η : F ⟶ G) (e : x ≅ y) :
    (F.automorphismPresheafIso e).hom ≫ η.automorphismPresheafMap y =
      η.automorphismPresheafMap x ≫
        (G.automorphismPresheafIso ((η.app (.mk (op U))).toFunctor.mapIso e)).hom := by
  refine automorphismPresheaf_hom_ext fun T a ↦ ?_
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
    (naturality_of_presheafHom (P := (Over.map q).op ⋙ F.automorphismPresheaf x)
      (Q := (Over.map q).op ⋙ F.presheafHom x x) (fun _ a ↦ a.asIso.hom)
      (fun f a ↦ F.automorphismPresheaf_map_hom x ((Over.map q).op.map f) a)
      (F.overMapCompPresheafHomIso x x q).hom
      (fun T ↦ (Aut.autMulEquivOfIso ((Cat.Hom.toNatIso (F.mapComp' q.op.toLoc T.unop.hom.op.toLoc
        ((Over.map q).obj T.unop).hom.op.toLoc)).app x)).toGrpIso.hom)
      fun T _ ↦ (overMapCompPresheafHomIso_hom_app x x q T _).symm)

/-- The base change isomorphism conjugates a local automorphism by the composition comparison
`(f ≫ q)^* x ≅ f^* (q^* x)`. -/
@[simp↓]
theorem overMapCompAutomorphismPresheafIso_hom_app_hom (T : (Over V)ᵒᵖ)
    (a : Aut ((F.map ((Over.map q).obj T.unop).hom.op.toLoc).toFunctor.obj x)) :
    (Aut.asIso ((F.overMapCompAutomorphismPresheafIso x q).hom.app T a)).hom =
      (F.mapComp' q.op.toLoc T.unop.hom.op.toLoc
          ((Over.map q).obj T.unop).hom.op.toLoc).inv.toNatTrans.app x ≫ a.asIso.hom ≫
        (F.mapComp' q.op.toLoc T.unop.hom.op.toLoc
          ((Over.map q).obj T.unop).hom.op.toLoc).hom.toNatTrans.app x :=
  (rfl)

/-- The inverse of the base change isomorphism conjugates a local automorphism by the inverse of
the composition comparison `(f ≫ q)^* x ≅ f^* (q^* x)`. -/
@[simp↓]
theorem overMapCompAutomorphismPresheafIso_inv_app_hom (T : (Over V)ᵒᵖ)
    (a : Aut ((F.map T.unop.hom.op.toLoc).toFunctor.obj ((F.map q.op.toLoc).toFunctor.obj x))) :
    (Aut.asIso ((F.overMapCompAutomorphismPresheafIso x q).inv.app T a)).hom =
      (F.mapComp' q.op.toLoc T.unop.hom.op.toLoc
          ((Over.map q).obj T.unop).hom.op.toLoc).hom.toNatTrans.app x ≫ a.asIso.hom ≫
        (F.mapComp' q.op.toLoc T.unop.hom.op.toLoc
          ((Over.map q).obj T.unop).hom.op.toLoc).inv.toNatTrans.app x :=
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
  refine automorphismPresheaf_hom_ext fun T a ↦ ?_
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
