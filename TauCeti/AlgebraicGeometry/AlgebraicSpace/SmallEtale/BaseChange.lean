/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.SmallEtale.Basic
public import TauCeti.CategoryTheory.MorphismProperty.Over
import TauCeti.CategoryTheory.Comma.Over

/-!
# Base change and composition on small étale sites of algebraic spaces

A morphism `f : F ⟶ G` of algebraic spaces gives the base change functor
`Spaces.AlgSpace.SmallEtale.baseChange f : SmallEtale G ⥤ SmallEtale F`, `V ↦ V ×_G F`. It preserves
finite limits and is continuous for the étale topologies (Stacks, Lemma 66.18.8 (03G2)), so it
defines the direct image of sheaves `(f_* A)(V) = A(V ×_G F)`.

If `f` is étale, composition with `f` is a functor in the other direction,
`Spaces.AlgSpace.SmallEtale.compose f hf : SmallEtale F ⥤ SmallEtale G`, `(U ⟶ F) ↦ (U ⟶ F ⟶ G)`,
left adjoint to base change. Its continuity and cocontinuity are proved in
`TauCeti/AlgebraicGeometry/AlgebraicSpace/SmallEtale/Localization.lean`. Base change is not
cocontinuous in general, even for `f` finite étale.

## Main declarations

* `TauCeti.AlgebraicGeometry.Spaces.AlgSpace.SmallEtale.baseChange`: base change along `f`, with
  `baseChangeId`, `baseChangeComp` and `baseChangeCongr`.
* `TauCeti.AlgebraicGeometry.Spaces.AlgSpace.SmallEtale.isPullback_baseChange_map`: the base change
  of a morphism is a fibre product.
* `TauCeti.AlgebraicGeometry.Spaces.AlgSpace.SmallEtale.isContinuous_baseChange`: base change is
  continuous.
* `TauCeti.AlgebraicGeometry.Spaces.AlgSpace.SmallEtale.compose`: composition with an étale
  morphism, with `composeId` and `composeComp`.
* `TauCeti.AlgebraicGeometry.Spaces.AlgSpace.SmallEtale.composeBaseChangeAdj`: composition with an
  étale morphism is left adjoint to base change along it.

## References

* [Stacks Project, Lemma 66.18.8](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Lemma 66.18.11](https://stacks.math.columbia.edu/tag/03LP)
-/

public section

open CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry.Spaces.AlgSpace.SmallEtale

universe u

variable {F G H : AlgSpace.{u}}

/-! ### Base change -/

section BaseChange

variable (f : F ⟶ G)

/-- **Base change** along a morphism `f : F ⟶ G` of algebraic spaces, from the small étale site of
`G` to that of `F`: it sends `V ⟶ G` to `V ×_G F ⟶ F`. -/
-- Exposed so that `((baseChange f).obj V).left` and `.hom` reduce in dependent types.
@[expose]
noncomputable def baseChange : SmallEtale G ⥤ SmallEtale F :=
  MorphismProperty.Over.pullback (IsEtaleSpace.inverseImage toPresheaf.{u}) ⊤ f

@[simp]
theorem baseChange_obj_left (V : SmallEtale G) :
    ((baseChange f).obj V).left = pullback V.hom f :=
  (rfl)

@[simp]
theorem baseChange_obj_hom (V : SmallEtale G) :
    ((baseChange f).obj V).hom = pullback.snd V.hom f :=
  (rfl)

/-- The base change of a morphism `φ` is `φ` on the first factor. -/
@[reassoc]
theorem baseChange_map_left_fst {V W : SmallEtale G} (φ : V ⟶ W) :
    dsimp% ((baseChange f).map φ).left ≫ pullback.fst W.hom f =
      pullback.fst V.hom f ≫ φ.left :=
  pullback.lift_fst _ _ _

/-- The base change of a morphism `φ` is a morphism over `F`. -/
@[reassoc]
theorem baseChange_map_left_snd {V W : SmallEtale G} (φ : V ⟶ W) :
    dsimp% ((baseChange f).map φ).left ≫ pullback.snd W.hom f = pullback.snd V.hom f :=
  pullback.lift_snd _ _ _

variable {f} in
/-- Two morphisms to a base change `V ×_G F` over `F` are equal if their projections to `V` are. -/
theorem baseChange_hom_ext {W : SmallEtale F} {V : SmallEtale G} {φ ψ : W ⟶ (baseChange f).obj V}
    (h : dsimp% φ.left ≫ pullback.fst V.hom f = dsimp% ψ.left ≫ pullback.fst V.hom f) : φ = ψ :=
  MorphismProperty.Over.Hom.ext <| pullback.hom_ext h <|
    (MorphismProperty.Over.w φ).trans (MorphismProperty.Over.w ψ).symm

variable {f} in
/-- The morphism `W ⟶ V ×_G F` over `F` given by a morphism `b : W ⟶ V` over `f`. -/
noncomputable def baseChangeLift {W : SmallEtale F} {V : SmallEtale G} (b : W.left ⟶ V.left)
    (hb : b ≫ V.hom = W.hom ≫ f) : W ⟶ (baseChange f).obj V :=
  MorphismProperty.Over.homMk (pullback.lift b W.hom hb) (pullback.lift_snd _ _ _)

variable {f} in
@[simp, reassoc]
theorem baseChangeLift_left_fst {W : SmallEtale F} {V : SmallEtale G} (b : W.left ⟶ V.left)
    (hb : b ≫ V.hom = W.hom ≫ f) :
    dsimp% (baseChangeLift b hb).left ≫ pullback.fst V.hom f = b :=
  pullback.lift_fst _ _ _

variable {f} in
/-- The first component of a morphism to `U ×_G F`, followed by the base change of `a : U ⟶ V`. -/
theorem comp_baseChange_map_left_fst {W : SmallEtale F} {U V : SmallEtale G}
    (c : W ⟶ (baseChange f).obj U) (a : U ⟶ V) :
    dsimp% (c ≫ (baseChange f).map a).left ≫ pullback.fst V.hom f =
      (c.left ≫ pullback.fst U.hom f) ≫ a.left :=
  (Category.assoc _ _ _).trans <|
    (congrArg (c.left ≫ ·) (baseChange_map_left_fst f a)).trans (Category.assoc _ _ _).symm

variable {f} in
/-- A commutative square formed by a morphism `a : U ⟶ V` over `G`, a morphism `b : W ⟶ V ×_G F`
over `F` and a morphism `t : W ⟶ U` identifies `t` as a morphism over `f`. -/
theorem comp_hom_eq_of_comp_left_eq {U V : SmallEtale G} {W : SmallEtale F} {a : U ⟶ V}
    {b : W ⟶ (baseChange f).obj V} {t : W.left ⟶ U.left}
    (h : dsimp% t ≫ a.left = b.left ≫ pullback.fst V.hom f) : t ≫ U.hom = W.hom ≫ f :=
  calc t ≫ U.hom = (t ≫ a.left) ≫ V.hom :=
        (congrArg (t ≫ ·) (MorphismProperty.Over.w a)).symm.trans (Category.assoc _ _ _).symm
    _ = b.left ≫ pullback.fst V.hom f ≫ V.hom :=
        (congrArg (· ≫ V.hom) h).trans (Category.assoc _ _ _)
    _ = (b.left ≫ pullback.snd V.hom f) ≫ f :=
        (congrArg (b.left ≫ ·) pullback.condition).trans (Category.assoc _ _ _).symm
    _ = W.hom ≫ f := congrArg (· ≫ f) (MorphismProperty.Over.w b)

variable {f} in
/-- In the situation of `comp_hom_eq_of_comp_left_eq`, the morphism `b : W ⟶ V ×_G F` factors
through the base change of `a : U ⟶ V`. -/
theorem baseChangeLift_comp_baseChange_map {U V : SmallEtale G} {W : SmallEtale F} {a : U ⟶ V}
    {b : W ⟶ (baseChange f).obj V} {t : W.left ⟶ U.left}
    (h : dsimp% t ≫ a.left = b.left ≫ pullback.fst V.hom f) :
    baseChangeLift t (comp_hom_eq_of_comp_left_eq h) ≫ (baseChange f).map a = b :=
  baseChange_hom_ext <| (comp_baseChange_map_left_fst _ a).trans <|
    (congrArg (· ≫ a.left) (baseChangeLift_left_fst t _)).trans h

/-- The base change of a morphism `φ : V ⟶ W` is a fibre product: `V ×_G F` is the fibre product of
`V` and `W ×_G F` over `W`. -/
theorem isPullback_baseChange_map {V W : SmallEtale G} (φ : V ⟶ W) :
    IsPullback ((baseChange f).map φ).left (pullback.fst V.hom f) (pullback.fst W.hom f) φ.left :=
  CategoryTheory.Over.isPullback_pullback_map_left f
    ((MorphismProperty.Over.forget _ ⊤ G).map φ)

/-- Base change preserves surjectivity on points. -/
theorem surjectiveOnPoints_baseChange_map {V W : SmallEtale G} {φ : V ⟶ W}
    (h : SurjectiveOnPoints φ.left.hom) : SurjectiveOnPoints ((baseChange f).map φ).left.hom :=
  MorphismProperty.of_isPullback ((isPullback_baseChange_map f φ).map toPresheaf).flip h

/-- Base change preserves finite limits (Stacks, Lemma 66.18.8 (03G2)). -/
instance preservesFiniteLimits_baseChange : PreservesFiniteLimits (baseChange f) :=
  inferInstanceAs (PreservesFiniteLimits
    (MorphismProperty.Over.pullback (IsEtaleSpace.inverseImage toPresheaf.{u}) ⊤ f))

instance representablyFlat_baseChange : RepresentablyFlat (baseChange f) :=
  flat_of_preservesFiniteLimits _

/-- Base change sends covering sieves to covering sieves. -/
theorem coverPreserving_baseChange :
    CoverPreserving (smallEtaleTopology G) (smallEtaleTopology F) (baseChange f) where
  cover_preserve {V S} hS := by
    rw [mem_smallEtaleTopology_iff] at hS ⊢
    intro p
    obtain ⟨W, φ, q, hφ, hq⟩ := hS (pointSet.map (pullback.fst V.hom f).hom p)
    obtain ⟨r, hr, -⟩ := pointSet.exists_map_eq_map_eq
      ((isPullback_baseChange_map f φ).map toPresheaf) hq.symm
    exact ⟨_, (baseChange f).map φ, r, Sieve.image_mem_functorPushforward _ _ hφ, hr⟩

/-- **Base change is continuous** for the étale topologies (Stacks, Lemma 66.18.8 (03G2)). -/
@[stacks 03G2]
instance isContinuous_baseChange :
    (baseChange f).IsContinuous (smallEtaleTopology G) (smallEtaleTopology F) :=
  Functor.isContinuous_iff_coverPreserving.2 (coverPreserving_baseChange f)

end BaseChange

/-! ### Composition with an étale morphism -/

section Compose

variable (f : F ⟶ G) (hf : IsEtaleSpace f.hom)

/-- **Composition** with an étale morphism `f : F ⟶ G`, from the small étale site of `F` to that
of `G`: it sends `U ⟶ F` to `U ⟶ F ⟶ G`. -/
-- Exposed so that `((compose f hf).obj U).left` and `.hom` reduce in dependent types.
@[expose]
def compose : SmallEtale F ⥤ SmallEtale G :=
  MorphismProperty.Over.map (P := IsEtaleSpace.inverseImage toPresheaf.{u}) ⊤ hf

@[simp]
theorem compose_obj_left (U : SmallEtale F) : ((compose f hf).obj U).left = U.left :=
  (rfl)

@[simp]
theorem compose_obj_hom (U : SmallEtale F) : ((compose f hf).obj U).hom = U.hom ≫ f :=
  (rfl)

@[simp]
theorem compose_map_left {U V : SmallEtale F} (φ : U ⟶ V) :
    ((compose f hf).map φ).left = φ.left :=
  (rfl)

instance faithful_compose : (compose f hf).Faithful where
  map_injective h := MorphismProperty.Over.Hom.ext congr($(h).left)

/-- **Composition with an étale morphism `f` is left adjoint to base change along `f`.** -/
noncomputable def composeBaseChangeAdj : compose f hf ⊣ baseChange f :=
  MorphismProperty.Over.mapPullbackAdj _ ⊤ f hf trivial

@[simp]
theorem composeBaseChangeAdj_unit_app_left (U : SmallEtale F) :
    ((composeBaseChangeAdj f hf).unit.app U).left =
      pullback.lift (𝟙 U.left) U.hom (Category.id_comp _) :=
  (rfl)

@[simp]
theorem composeBaseChangeAdj_counit_app_left (V : SmallEtale G) :
    ((composeBaseChangeAdj f hf).counit.app V).left = pullback.fst V.hom f :=
  (rfl)

variable (F) in
/-- Composition with the identity of `F` is isomorphic to the identity. -/
def composeId (h : IsEtaleSpace (𝟙 F : F ⟶ F).hom := .id F.property.exists_etaleAtlas) :
    compose (𝟙 F) h ≅ 𝟭 (SmallEtale F) :=
  MorphismProperty.Over.mapId ⊤ F

@[simp]
theorem composeId_hom_app_left (h : IsEtaleSpace (𝟙 F : F ⟶ F).hom) (U : SmallEtale F) :
    ((composeId F h).hom.app U).left = 𝟙 U.left :=
  (rfl)

@[simp]
theorem composeId_inv_app_left (h : IsEtaleSpace (𝟙 F : F ⟶ F).hom) (U : SmallEtale F) :
    ((composeId F h).inv.app U).left = 𝟙 U.left :=
  (rfl)

variable {f} {g : G ⟶ H} (hg : IsEtaleSpace g.hom)

/-- Composition with `f ≫ g` is composition with `f` followed by composition with `g`. -/
def composeComp : compose (f ≫ g) (hf.comp hg) ≅ compose f hf ⋙ compose g hg :=
  MorphismProperty.Over.mapComp (P := IsEtaleSpace.inverseImage toPresheaf.{u}) ⊤
    (f := f) hf (g := g) hg

@[simp]
theorem composeComp_hom_app_left (U : SmallEtale F) :
    ((composeComp hf hg).hom.app U).left = 𝟙 U.left :=
  (rfl)

@[simp]
theorem composeComp_inv_app_left (U : SmallEtale F) :
    ((composeComp hf hg).inv.app U).left = 𝟙 U.left :=
  (rfl)

end Compose

/-! ### Base change along identities, composites and equal morphisms -/

section Functoriality

variable (F) in
/-- Base change along the identity of `F` is isomorphic to the identity. -/
noncomputable def baseChangeId : baseChange (𝟙 F) ≅ 𝟭 (SmallEtale F) :=
  NatIso.ofComponents
    (fun V ↦
      have h : IsIso (pullback.fst V.hom (𝟙 F)) :=
        (IsPullback.of_hasPullback V.hom (𝟙 F)).isIso_fst_of_isIso
      MorphismProperty.Over.isoMk (@asIso _ _ _ _ _ h)
        (pullback.condition.trans (Category.comp_id _)))
    fun φ ↦ MorphismProperty.Over.Hom.ext (baseChange_map_left_fst (𝟙 F) φ)

@[simp]
theorem baseChangeId_hom_app_left (V : SmallEtale F) :
    ((baseChangeId F).hom.app V).left = pullback.fst V.hom (𝟙 F) :=
  (rfl)

@[simp, reassoc]
theorem baseChangeId_inv_app_left_fst (V : SmallEtale F) :
    dsimp% ((baseChangeId F).inv.app V).left ≫ pullback.fst V.hom (𝟙 F) = 𝟙 V.left :=
  congr($((baseChangeId F).inv_hom_id_app V).left)

variable (f : F ⟶ G) (g : G ⟶ H)

/-- Base change along `f ≫ g` is base change along `g` followed by base change along `f`. -/
noncomputable def baseChangeComp : baseChange (f ≫ g) ≅ baseChange g ⋙ baseChange f :=
  MorphismProperty.Over.pullbackComp f g

/-- The comparison `V ×_H F ≅ (V ×_H G) ×_G F` is compatible with the projections to `V`. -/
@[reassoc (attr := simp)]
theorem baseChangeComp_hom_app_left_fst_fst (V : SmallEtale H) :
    dsimp% ((baseChangeComp f g).hom.app V).left ≫ pullback.fst (pullback.snd V.hom g) f ≫
      pullback.fst V.hom g = pullback.fst V.hom (f ≫ g) :=
  MorphismProperty.Over.pullbackComp_left_fst_fst f g V

/-- The comparison `(V ×_H G) ×_G F ≅ V ×_H F` is compatible with the projections to `V`. -/
@[simp, reassoc]
theorem baseChangeComp_inv_app_left_fst (V : SmallEtale H) :
    dsimp% ((baseChangeComp f g).inv.app V).left ≫ pullback.fst V.hom (f ≫ g) =
      pullback.fst (pullback.snd V.hom g) f ≫ pullback.fst V.hom g := by
  rw [← baseChangeComp_hom_app_left_fst_fst f g V]
  have h : ((baseChangeComp f g).inv.app V).left ≫ ((baseChangeComp f g).hom.app V).left = 𝟙 _ :=
    congr($((baseChangeComp f g).inv_hom_id_app V).left)
  exact (reassoc_of% h) _

variable {f} {f' : F ⟶ G}

/-- Base changes along equal morphisms are isomorphic. -/
noncomputable def baseChangeCongr (h : f = f') : baseChange f ≅ baseChange f' :=
  MorphismProperty.Over.pullbackCongr h

@[simp, reassoc]
theorem baseChangeCongr_hom_app_left_fst (h : f = f') (V : SmallEtale G) :
    dsimp% ((baseChangeCongr h).hom.app V).left ≫ pullback.fst V.hom f' = pullback.fst V.hom f :=
  MorphismProperty.Over.pullbackCongr_hom_app_left_fst h V

@[simp, reassoc]
theorem baseChangeCongr_inv_app_left_fst (h : f = f') (V : SmallEtale G) :
    dsimp% ((baseChangeCongr h).inv.app V).left ≫ pullback.fst V.hom f = pullback.fst V.hom f' := by
  subst h
  exact (pullback.lift_fst _ _ _).trans (Category.comp_id _)

end Functoriality

/-- The base change of the terminal object `G` of the small étale site of `G` is the terminal object
`F` of the small étale site of `F`. -/
noncomputable def baseChangeObjIdIso (f : F ⟶ G) :
    (baseChange f).obj (.mk (𝟙 G) (.id G.property.exists_etaleAtlas)) ≅
      .mk (𝟙 F) (.id F.property.exists_etaleAtlas) :=
  have h : IsIso (pullback.snd (𝟙 G) f) :=
    (IsPullback.of_hasPullback (𝟙 G) f).isIso_snd_of_isIso
  MorphismProperty.Over.isoMk (@asIso _ _ _ _ _ h) (Category.comp_id _)

@[simp]
theorem baseChangeObjIdIso_hom_left (f : F ⟶ G) :
    (baseChangeObjIdIso f).hom.left = pullback.snd (𝟙 G) f :=
  (rfl)

end TauCeti.AlgebraicGeometry.Spaces.AlgSpace.SmallEtale
