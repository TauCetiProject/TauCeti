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
* `TauCeti.AlgebraicGeometry.Spaces.AlgSpace.SmallEtale.baseChangeFst`: the projection
  `V ×_G F ⟶ V`.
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

/-- The projection `V ×_G F ⟶ V` from the base change of `V` along `f : F ⟶ G`. It is
`pullback.fst V.hom f`, with its source written as `((baseChange f).obj V).left`, so that it
composes with morphisms to `(baseChange f).obj V`. -/
noncomputable def baseChangeFst (V : SmallEtale G) : ((baseChange f).obj V).left ⟶ V.left :=
  pullback.fst V.hom f

/-- Unfolds `baseChangeFst`. -/
theorem baseChangeFst_def (V : SmallEtale G) : baseChangeFst f V = pullback.fst V.hom f :=
  (rfl)

/-- The base change `V ×_G F` is the fibre product of `V` and `F` over `G`. -/
theorem isPullback_baseChange (V : SmallEtale G) :
    IsPullback (baseChangeFst f V) ((baseChange f).obj V).hom V.hom f :=
  .of_hasPullback V.hom f

/-- The square defining the base change `V ×_G F` commutes. -/
@[reassoc]
theorem baseChangeFst_comp_hom (V : SmallEtale G) :
    baseChangeFst f V ≫ V.hom = ((baseChange f).obj V).hom ≫ f :=
  (isPullback_baseChange f V).w

/-- The base change of a morphism `φ` is `φ` on the first factor. -/
@[reassoc (attr := simp)]
theorem baseChange_map_left_fst {V W : SmallEtale G} (φ : V ⟶ W) :
    ((baseChange f).map φ).left ≫ baseChangeFst f W = baseChangeFst f V ≫ φ.left :=
  pullback.lift_fst _ _ _

/-- The base change of a morphism `φ` is a morphism over `F`. -/
@[simp, reassoc]
theorem baseChange_map_left_snd {V W : SmallEtale G} (φ : V ⟶ W) :
    dsimp% ((baseChange f).map φ).left ≫ pullback.snd W.hom f = pullback.snd V.hom f :=
  pullback.lift_snd _ _ _

variable {f} in
/-- Two morphisms to a base change `V ×_G F` over `F` are equal if their projections to `V` are. -/
theorem baseChange_hom_ext {W : SmallEtale F} {V : SmallEtale G} {φ ψ : W ⟶ (baseChange f).obj V}
    (h : φ.left ≫ baseChangeFst f V = ψ.left ≫ baseChangeFst f V) : φ = ψ :=
  MorphismProperty.Over.Hom.ext <| (isPullback_baseChange f V).hom_ext h <| by
    rw [MorphismProperty.Over.w, MorphismProperty.Over.w]

variable {f} in
/-- The morphism `W ⟶ V ×_G F` over `F` given by a morphism `b : W ⟶ V` over `f`. -/
noncomputable def baseChangeLift {W : SmallEtale F} {V : SmallEtale G} (b : W.left ⟶ V.left)
    (hb : b ≫ V.hom = W.hom ≫ f) : W ⟶ (baseChange f).obj V :=
  MorphismProperty.Over.homMk ((isPullback_baseChange f V).lift b W.hom hb)
    ((isPullback_baseChange f V).lift_snd _ _ _)

variable {f} in
@[reassoc (attr := simp)]
theorem baseChangeLift_left_fst {W : SmallEtale F} {V : SmallEtale G} (b : W.left ⟶ V.left)
    (hb : b ≫ V.hom = W.hom ≫ f) : (baseChangeLift b hb).left ≫ baseChangeFst f V = b :=
  (isPullback_baseChange f V).lift_fst _ _ _

variable {f} in
/-- The first component of a morphism to `U ×_G F`, followed by the base change of `a : U ⟶ V`. -/
theorem comp_baseChange_map_left_fst {W : SmallEtale F} {U V : SmallEtale G}
    (c : W ⟶ (baseChange f).obj U) (a : U ⟶ V) :
    (c ≫ (baseChange f).map a).left ≫ baseChangeFst f V =
      (c.left ≫ baseChangeFst f U) ≫ a.left := by
  simp

variable {f} in
/-- A commutative square formed by a morphism `a : U ⟶ V` over `G`, a morphism `b : W ⟶ V ×_G F`
over `F` and a morphism `t : W ⟶ U` identifies `t` as a morphism over `f`. -/
theorem comp_hom_eq_of_comp_left_eq {U V : SmallEtale G} {W : SmallEtale F} {a : U ⟶ V}
    {b : W ⟶ (baseChange f).obj V} {t : W.left ⟶ U.left}
    (h : t ≫ a.left = b.left ≫ baseChangeFst f V) : t ≫ U.hom = W.hom ≫ f := by
  rw [← MorphismProperty.Over.w a, reassoc_of% h, baseChangeFst_comp_hom,
    MorphismProperty.Over.w_assoc]

variable {f} in
/-- In the situation of `comp_hom_eq_of_comp_left_eq`, the morphism `b : W ⟶ V ×_G F` factors
through the base change of `a : U ⟶ V`. -/
theorem baseChangeLift_comp_baseChange_map {U V : SmallEtale G} {W : SmallEtale F} {a : U ⟶ V}
    {b : W ⟶ (baseChange f).obj V} {t : W.left ⟶ U.left}
    (h : t ≫ a.left = b.left ≫ baseChangeFst f V) :
    baseChangeLift t (comp_hom_eq_of_comp_left_eq h) ≫ (baseChange f).map a = b :=
  baseChange_hom_ext <| by rw [comp_baseChange_map_left_fst, baseChangeLift_left_fst, h]

/-- The base change of a morphism `φ : V ⟶ W` is a fibre product: `V ×_G F` is the fibre product of
`V` and `W ×_G F` over `W`. -/
theorem isPullback_baseChange_map {V W : SmallEtale G} (φ : V ⟶ W) :
    IsPullback ((baseChange f).map φ).left (baseChangeFst f V) (baseChangeFst f W) φ.left :=
  CategoryTheory.Over.isPullback_pullback_map_left f
    ((MorphismProperty.Over.forget _ ⊤ G).map φ)

/-- Base change preserves surjectivity on points. -/
theorem surjectiveOnPoints_baseChange_map {V W : SmallEtale G} {φ : V ⟶ W}
    (h : SurjectiveOnPoints φ.left.hom) : SurjectiveOnPoints ((baseChange f).map φ).left.hom :=
  MorphismProperty.of_isPullback ((isPullback_baseChange_map f φ).map toPresheaf).flip h

variable {f} in
/-- A surjective morphism to `U ×_G F`, followed by the base change of a surjective morphism
`a : U ⟶ V`, is surjective on points. -/
theorem surjectiveOnPoints_comp_baseChange_map {W : SmallEtale F} {U V : SmallEtale G}
    {c : W ⟶ (baseChange f).obj U} {a : U ⟶ V} (hc : SurjectiveOnPoints c.left.hom)
    (ha : SurjectiveOnPoints a.left.hom) :
    SurjectiveOnPoints (c ≫ (baseChange f).map a).left.hom :=
  SurjectiveOnPoints.comp_mem _ _ hc (surjectiveOnPoints_baseChange_map f ha)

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
    obtain ⟨W, φ, q, hφ, hq⟩ := hS (pointSet.map (baseChangeFst f V).hom p)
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

/-- The unit `U ⟶ U ×_G F` is a section of the projection to `U`. -/
@[reassoc (attr := simp)]
theorem composeBaseChangeAdj_unit_app_left_fst (U : SmallEtale F) :
    ((composeBaseChangeAdj f hf).unit.app U).left ≫ baseChangeFst f ((compose f hf).obj U) =
      𝟙 U.left :=
  pullback.lift_fst _ _ _

@[simp]
theorem composeBaseChangeAdj_counit_app_left (V : SmallEtale G) :
    ((composeBaseChangeAdj f hf).counit.app V).left = baseChangeFst f V :=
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
  MorphismProperty.Over.pullbackId _ ⊤ F

@[simp]
theorem baseChangeId_hom_app_left (V : SmallEtale F) :
    ((baseChangeId F).hom.app V).left = baseChangeFst (𝟙 F) V :=
  MorphismProperty.Over.pullbackId_hom_app_left V

@[reassoc (attr := simp)]
theorem baseChangeId_inv_app_left_fst (V : SmallEtale F) :
    ((baseChangeId F).inv.app V).left ≫ baseChangeFst (𝟙 F) V = 𝟙 V.left :=
  MorphismProperty.Over.pullbackId_inv_app_left_fst V

variable (f : F ⟶ G) (g : G ⟶ H)

/-- Base change along `f ≫ g` is base change along `g` followed by base change along `f`. -/
noncomputable def baseChangeComp : baseChange (f ≫ g) ≅ baseChange g ⋙ baseChange f :=
  MorphismProperty.Over.pullbackComp f g

/-- The comparison `V ×_H F ≅ (V ×_H G) ×_G F` is compatible with the projections to `V`. -/
@[reassoc (attr := simp)]
theorem baseChangeComp_hom_app_left_fst_fst (V : SmallEtale H) :
    ((baseChangeComp f g).hom.app V).left ≫ baseChangeFst f ((baseChange g).obj V) ≫
      baseChangeFst g V = baseChangeFst (f ≫ g) V :=
  MorphismProperty.Over.pullbackComp_left_fst_fst f g V

/-- The comparison `(V ×_H G) ×_G F ≅ V ×_H F` is compatible with the projections to `V`. -/
@[reassoc (attr := simp)]
theorem baseChangeComp_inv_app_left_fst (V : SmallEtale H) :
    ((baseChangeComp f g).inv.app V).left ≫ baseChangeFst (f ≫ g) V =
      baseChangeFst f ((baseChange g).obj V) ≫ baseChangeFst g V :=
  MorphismProperty.Over.pullbackComp_inv_app_left_fst f g V

variable {f} {f' : F ⟶ G}

/-- Base changes along equal morphisms are isomorphic. -/
noncomputable def baseChangeCongr (h : f = f') : baseChange f ≅ baseChange f' :=
  MorphismProperty.Over.pullbackCongr h

@[reassoc (attr := simp)]
theorem baseChangeCongr_hom_app_left_fst (h : f = f') (V : SmallEtale G) :
    ((baseChangeCongr h).hom.app V).left ≫ baseChangeFst f' V = baseChangeFst f V :=
  MorphismProperty.Over.pullbackCongr_hom_app_left_fst h V

@[reassoc (attr := simp)]
theorem baseChangeCongr_inv_app_left_fst (h : f = f') (V : SmallEtale G) :
    ((baseChangeCongr h).inv.app V).left ≫ baseChangeFst f V = baseChangeFst f' V :=
  MorphismProperty.Over.pullbackCongr_inv_app_left_fst h V

end Functoriality

/-- The base change of the terminal object `G` of the small étale site of `G` is the terminal object
`F` of the small étale site of `F`. -/
noncomputable def baseChangeObjIdIso (f : F ⟶ G) :
    (baseChange f).obj (.mk (𝟙 G) (.id G.property.exists_etaleAtlas)) ≅
      .mk (𝟙 F) (.id F.property.exists_etaleAtlas) :=
  haveI : (IsEtaleSpace.inverseImage toPresheaf.{u}).ContainsIdentities :=
    ⟨fun F ↦ .id F.property.exists_etaleAtlas⟩
  MorphismProperty.Over.pullbackObjMkIdIso f

@[simp]
theorem baseChangeObjIdIso_hom_left (f : F ⟶ G) :
    (baseChangeObjIdIso f).hom.left = pullback.snd (𝟙 G) f :=
  haveI : (IsEtaleSpace.inverseImage toPresheaf.{u}).ContainsIdentities :=
    ⟨fun F ↦ .id F.property.exists_etaleAtlas⟩
  MorphismProperty.Over.pullbackObjMkIdIso_hom_left f

/-- The comparison `F ≅ G ×_G F` followed by the projection to `G` is `f`. -/
@[reassoc (attr := simp)]
theorem baseChangeObjIdIso_inv_left_fst (f : F ⟶ G) :
    (baseChangeObjIdIso f).inv.left ≫
      baseChangeFst f (.mk (𝟙 G) (.id G.property.exists_etaleAtlas)) = f :=
  haveI : (IsEtaleSpace.inverseImage toPresheaf.{u}).ContainsIdentities :=
    ⟨fun F ↦ .id F.property.exists_etaleAtlas⟩
  MorphismProperty.Over.pullbackObjMkIdIso_inv_left_fst f

end TauCeti.AlgebraicGeometry.Spaces.AlgSpace.SmallEtale
