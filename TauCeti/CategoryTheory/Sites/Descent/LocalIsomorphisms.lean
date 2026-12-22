/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Subsheaf
public import TauCeti.CategoryTheory.Sites.Descent.LocallyFullyFaithful
public import TauCeti.CategoryTheory.Sites.LocallyBijective

/-!
# The presheaf of local isomorphisms

Let `F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat` be a pseudofunctor and `M`, `N` objects of its fibre over `U`.
The presheaf `Isom(M, N)` on `Over U`, whose sections over `f : V ⟶ U` are the isomorphisms
`f^* M ≅ f^* N`, is a subpresheaf of Mathlib's presheaf of morphisms `F.presheafHom M N`
(`Pseudofunctor.isomSubfunctor`). It is a sheaf when `F` is a prestack, as a morphism which is
locally an isomorphism is one.

A locally fully faithful strong transformation `η : F ⟶ G` into a prestack exhibits
`Isom(η M, η N)` as the sheafification of `Isom(M, N)` (`StrongTrans.sheafifyIsomIso`).

## Main declarations

* `CategoryTheory.Pseudofunctor.isomSubfunctor`: the presheaf `Isom(M, N)`, with
  `isomSubfunctorObjEquiv` for its sections and `isSheaf_isomSubfunctor` for a prestack.
* `CategoryTheory.Pseudofunctor.StrongTrans.isomMap`: the morphism `Isom(M, N) ⟶ Isom(η M, η N)`.
* `CategoryTheory.Pseudofunctor.StrongTrans.sheafifyIsomIso`: the comparison with the
  sheafification.

## References

* [Stacks Project, Lemma 02ZN](https://stacks.math.columbia.edu/tag/02ZN)
-/

public section

universe v' u' v u

open CategoryTheory Opposite Bicategory

namespace CategoryTheory.Pseudofunctor

open LocallyDiscreteOpToCat

variable {C : Type u} [Category.{v} C] (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}) {U : C}

/-- The subpresheaf `Isom(M, N)` of the presheaf of morphisms `F.presheafHom M N`, whose sections
over `f : V ⟶ U` are the isomorphisms `f^* M ⟶ f^* N`. -/
def isomSubfunctor (M N : F.obj (.mk (op U))) : Subfunctor (F.presheafHom M N) where
  obj _ := {φ | IsIso φ}
  map {T T'} g φ hφ := by
    have : IsIso φ := hφ
    exact isIso_pullHom φ g.unop.left T'.unop.hom T'.unop.hom (Over.w g.unop) (Over.w g.unop)

@[simp]
lemma mem_isomSubfunctor_obj_iff {M N : F.obj (.mk (op U))} {T : (Over U)ᵒᵖ}
    (φ : (F.map T.unop.hom.op.toLoc).toFunctor.obj M ⟶
      (F.map T.unop.hom.op.toLoc).toFunctor.obj N) :
    φ ∈ (F.isomSubfunctor M N).obj T ↔ IsIso φ := Iff.rfl

/-- The sections of `Isom(M, N)` over `f : V ⟶ U` are the isomorphisms `f^* M ≅ f^* N`. -/
noncomputable def isomSubfunctorObjEquiv (M N : F.obj (.mk (op U))) (T : (Over U)ᵒᵖ) :
    (F.isomSubfunctor M N).toFunctor.obj T ≃
      ((F.map T.unop.hom.op.toLoc).toFunctor.obj M ≅
        (F.map T.unop.hom.op.toLoc).toFunctor.obj N) where
  toFun φ := @asIso _ _ _ _ φ.val φ.property
  invFun e := ⟨e.hom, (inferInstance : IsIso e.hom)⟩
  left_inv _ := rfl
  right_inv _ := Iso.ext rfl

@[simp]
lemma isomSubfunctorObjEquiv_apply_hom (M N : F.obj (.mk (op U))) (T : (Over U)ᵒᵖ)
    (φ : (F.isomSubfunctor M N).toFunctor.obj T) :
    dsimp% (F.isomSubfunctorObjEquiv M N T φ).hom = φ.val := (rfl)

@[simp]
lemma coe_isomSubfunctorObjEquiv_symm_apply (M N : F.obj (.mk (op U))) (T : (Over U)ᵒᵖ)
    (e : (F.map T.unop.hom.op.toLoc).toFunctor.obj M ≅
      (F.map T.unop.hom.op.toLoc).toFunctor.obj N) :
    dsimp% ((F.isomSubfunctorObjEquiv M N T).symm e).val = e.hom := (rfl)

/-- Restricting a section of `Isom(M, N)` along `g : T ⟶ T'` pulls its isomorphism back along
`g`. -/
lemma isomSubfunctorObjEquiv_map_hom (M N : F.obj (.mk (op U))) {T T' : Over U} (g : T ⟶ T')
    (φ : (F.isomSubfunctor M N).toFunctor.obj (op T')) :
    (F.isomSubfunctorObjEquiv M N (op T) ((F.isomSubfunctor M N).toFunctor.map g.op φ)).hom =
      pullHom (F.isomSubfunctorObjEquiv M N (op T') φ).hom g.left T.hom T.hom (Over.w g)
        (Over.w g) :=
  -- The restriction maps of `F.presheafHom M N` are `pullHom` by definition.
  (rfl)

/-- The presheaf `Isom(M, N)` of a prestack is a sheaf. -/
lemma isSheaf_isomSubfunctor (J : GrothendieckTopology C) [F.IsPrestack J]
    (M N : F.obj (.mk (op U))) : Presheaf.IsSheaf (J.over U) (F.isomSubfunctor M N).toFunctor := by
  refine (isSheaf_iff_isSheaf_of_type _ _).2 ((Subfunctor.isSheaf_iff _
    ((isSheaf_iff_isSheaf_of_type _ _).1 (IsPrestack.isSheaf J M N))).2 fun ⟨T⟩ s hs ↦ ?_)
  refine IsPrestack.isIso_of_isIso_map ((J.mem_over_iff _).1 hs) s fun V f hf ↦ ?_
  exact (isIso_pullHom_iff s f (f ≫ T.hom) (f ≫ T.hom) rfl rfl).1 ((Sieve.overEquiv_iff _ f).1 hf)

namespace StrongTrans

variable {F} {G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}} (η : StrongTrans F G)
  (M N : F.obj (.mk (op U)))

/-- The morphism `Isom(M, N) ⟶ Isom(η M, η N)` induced by a strong transformation `η`. -/
def isomMap : (F.isomSubfunctor M N).toFunctor ⟶
    (G.isomSubfunctor ((η.app (.mk (op U))).toFunctor.obj M)
      ((η.app (.mk (op U))).toFunctor.obj N)).toFunctor :=
  Subfunctor.lift ((F.isomSubfunctor M N).ι ≫ η.presheafHomMap M N) <| by
    rintro T _ ⟨⟨φ, hφ⟩, rfl⟩
    have : IsIso φ := hφ
    have h : (η.presheafHomMap M N).app T φ ∈ (G.isomSubfunctor _ _).obj T := by
      rw [presheafHomMap_app_apply]
      exact (η.isIso_mapPullHom_iff φ).2 inferInstance
    exact h

@[reassoc (attr := simp)]
lemma isomMap_ι : η.isomMap M N ≫ (G.isomSubfunctor _ _).ι =
    (F.isomSubfunctor M N).ι ≫ η.presheafHomMap M N :=
  Subfunctor.lift_ι _ _

@[simp]
lemma coe_isomMap_app_apply (T : (Over U)ᵒᵖ) (φ : (F.isomSubfunctor M N).toFunctor.obj T) :
    dsimp% ((η.isomMap M N).app T φ).val = η.mapPullHom φ.val :=
  η.presheafHomMap_app_apply M N T φ.val

/-- The identity strong transformation induces the identity on the Isom presheaf. -/
@[simp]
lemma id_isomMap :
    (𝟙 F : F ⟶ F).isomMap M N = 𝟙 (F.isomSubfunctor M N).toFunctor := by
  ext T : 2
  refine ConcreteCategory.hom_ext _ _ fun φ ↦ Subtype.ext ?_
  rw [coe_isomMap_app_apply, id_mapPullHom]
  -- The identity natural transformation acts by the identity function on sections.
  rfl

/-- A composite of strong transformations induces the composite of the maps on Isom presheaves. -/
@[simp]
lemma comp_isomMap {H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}} (θ : G ⟶ H) :
    (η ≫ θ).isomMap M N = η.isomMap M N ≫
      θ.isomMap ((η.app (.mk (op U))).toFunctor.obj M)
        ((η.app (.mk (op U))).toFunctor.obj N) := by
  ext T : 2
  refine ConcreteCategory.hom_ext _ _ fun φ ↦ Subtype.ext ?_
  rw [NatTrans.comp_app]
  -- The component of `η ≫ θ` is definitionally the composite of the component functors.
  erw [CategoryTheory.comp_apply, coe_isomMap_app_apply,
    coe_isomMap_app_apply, coe_isomMap_app_apply, comp_mapPullHom]

variable (J : GrothendieckTopology C)

/-- A locally faithful strong transformation is locally injective on presheaves of local
isomorphisms. -/
instance isLocallyInjective_isomMap [η.IsLocallyFaithful J] :
    Presheaf.IsLocallyInjective (J.over U) (η.isomMap M N) :=
  have : Presheaf.IsLocallyInjective (J.over U)
      (η.isomMap M N ≫ (G.isomSubfunctor _ _).ι) := by
    rw [isomMap_ι]
    infer_instance
  Presheaf.isLocallyInjective_of_isLocallyInjective (J.over U) _ (G.isomSubfunctor _ _).ι

/-- A locally fully faithful strong transformation is locally surjective on presheaves of local
isomorphisms. -/
instance isLocallySurjective_isomMap [η.IsLocallyFull J] [η.IsLocallyFaithful J] :
    Presheaf.IsLocallySurjective (J.over U) (η.isomMap M N) where
  imageSieve_mem {T} s := by
    -- Lift `s` locally to a morphism `y`, which is then locally an isomorphism.
    have key ⦃T' : Over U⦄ (g : T' ⟶ T)
        (hg : Presheaf.imageSieve (η.presheafHomMap M N) (U := T) s.val g) :
        ∃ R ∈ (J.over U) T', ∀ ⦃T'' : Over U⦄ (k : T'' ⟶ T'), R k →
          Presheaf.imageSieve (η.isomMap M N) s (k ≫ g) := by
      obtain ⟨y, hy⟩ := hg
      have : IsIso ((η.app _).toFunctor.map y) := (η.isIso_mapPullHom_iff y).1 <| by
        rw [← presheafHomMap_app_apply, hy]
        exact ((G.isomSubfunctor _ _).toFunctor.map g.op s).property
      obtain ⟨R, hR, h⟩ := η.exists_covering_isIso_map J y
      refine ⟨_, J.overEquiv_symm_mem_over T' R hR, fun T'' k hk ↦
        ⟨⟨(F.presheafHom M N).map k.op y, (isIso_pullHom_iff y k.left _ _ (Over.w k) (Over.w k)).2
          (h k.left ((Sieve.overEquiv_symm_iff R k).1 hk))⟩, Subtype.ext ?_⟩⟩
      refine (NatTrans.naturality_apply (η.presheafHomMap M N) k.op y).trans ?_
      rw [hy]
      exact (Functor.map_comp_apply (G.presheafHom _ _) g.op k.op s.val).symm
    choose R hR h using key
    refine (J.over U).superset_covering ?_ ((J.over U).bind_covering
      (Presheaf.imageSieve_mem (J.over U) (η.presheafHomMap M N) (U := op T) s.val) hR)
    rintro T'' _ ⟨T', k, g, hg, hk, rfl⟩
    exact h g hg k hk

variable [G.IsPrestack J] [HasWeakSheafify (J.over U) (Type v')]

/-- The morphism from the sheafification of `Isom(M, N)` to the sheaf `Isom(η M, η N)` induced by a
locally fully faithful strong transformation `η` into a prestack is an isomorphism. -/
instance isIso_sheafifyLift_isomMap [η.IsLocallyFull J] [η.IsLocallyFaithful J] :
    IsIso (sheafifyLift (J.over U) (η.isomMap M N) (G.isSheaf_isomSubfunctor J _ _)) := by
  let φ : (presheafToSheaf (J.over U) _).obj (F.isomSubfunctor M N).toFunctor ⟶
    ⟨_, G.isSheaf_isomSubfunctor J _ _⟩ :=
      ⟨sheafifyLift (J.over U) (η.isomMap M N) (G.isSheaf_isomSubfunctor J _ _)⟩
  have : IsIso φ := by
    rw [← (J.over U).W_sheafToPresheaf_map_iff_isIso]
    refine (J.over U).W.of_precomp _ _ ((J.over U).W_toSheafify (F.isomSubfunctor M N).toFunctor) ?_
    exact (toSheafify_sheafifyLift (J.over U) (η.isomMap M N) _).symm ▸
      (J.over U).W_of_isLocallyBijective_type (η.isomMap M N)
  -- `(sheafToPresheaf _ _).map φ` is `φ.hom`, which is the `sheafifyLift` above by definition.
  exact inferInstanceAs (IsIso ((sheafToPresheaf (J.over U) _).map φ))

/-- A locally fully faithful strong transformation `η` into a prestack exhibits `Isom(η M, η N)` as
the sheafification of `Isom(M, N)`. -/
noncomputable def sheafifyIsomIso [η.IsLocallyFull J] [η.IsLocallyFaithful J] :
    sheafify (J.over U) (F.isomSubfunctor M N).toFunctor ≅
      (G.isomSubfunctor ((η.app (.mk (op U))).toFunctor.obj M)
        ((η.app (.mk (op U))).toFunctor.obj N)).toFunctor :=
  asIso (sheafifyLift (J.over U) (η.isomMap M N) (G.isSheaf_isomSubfunctor J _ _))

/-- The comparison `sheafifyIsomIso` extends the action of `η` on local isomorphisms. -/
@[reassoc (attr := simp)]
lemma toSheafify_sheafifyIsomIso_hom [η.IsLocallyFull J] [η.IsLocallyFaithful J] :
    toSheafify (J.over U) (F.isomSubfunctor M N).toFunctor ≫ (η.sheafifyIsomIso M N J).hom =
      η.isomMap M N :=
  toSheafify_sheafifyLift _ _ _

end StrongTrans

end CategoryTheory.Pseudofunctor
