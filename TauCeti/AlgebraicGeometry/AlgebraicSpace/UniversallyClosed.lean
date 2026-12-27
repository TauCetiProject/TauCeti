/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.FpqcCover
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Points.Surjective
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
import TauCeti.CategoryTheory.MorphismProperty.Limits

/-!
# Universally closed morphisms of algebraic spaces

A morphism `f : F ⟶ G` of algebraic spaces is *closed on points*, `Spaces.ClosedOnPoints`, if the
map `|F| ⟶ |G|` is closed, and *universally closed*, `Spaces.UniversallyClosedSpace`, if every base
change of `f` is closed on points (Stacks, Definition 67.9.2 (03HI)). The base changes along
morphisms `h_T ⟶ G` from schemes suffice
(`Spaces.UniversallyClosedSpace.iff_forall_pullback_snd`), because the topology of `|G|` is defined
by the morphisms from schemes to `G`. For the same reason it makes no difference whether base
changes along morphisms from algebraic spaces or from arbitrary presheaves on schemes are used in
the definition.

Being universally closed agrees with the notion for schemes and for morphisms representable by
schemes, is stable under composition and base change, and may be tested after base change along a
morphism representable by fpqc covers, in particular an étale atlas or an fppf cover. None of these
results needs `F` or `G` to be an algebraic space.

## Main declarations

* `TauCeti.AlgebraicGeometry.Spaces.ClosedOnPoints` and
  `TauCeti.AlgebraicGeometry.Spaces.UniversallyClosedSpace`: the properties.
* `TauCeti.AlgebraicGeometry.Spaces.UniversallyClosedSpace.yoneda_map_iff` and
  `TauCeti.AlgebraicGeometry.Spaces.UniversallyClosedSpace.iff_presheaf`: agreement with schemes and
  with morphisms representable by schemes.
* `TauCeti.AlgebraicGeometry.Spaces.UniversallyClosedSpace.isStableUnderBaseChange` and
  `TauCeti.AlgebraicGeometry.Spaces.UniversallyClosedSpace.isMultiplicative`: stability under base
  change and composition.
* `TauCeti.AlgebraicGeometry.Spaces.UniversallyClosedSpace.iff_pullback_snd_of_isFpqcCover`:
  locality on the target.
* `TauCeti.AlgebraicGeometry.Spaces.UniversallyClosedSpace.of_comp_surjective` and
  `TauCeti.AlgebraicGeometry.Spaces.UniversallyClosedSpace.of_comp`: cancellation.

## References

* [Stacks Project, Definition 67.9.2](https://stacks.math.columbia.edu/tag/03HI)
* [Stacks Project, Lemma 67.9.3](https://stacks.math.columbia.edu/tag/03IS)
* [Stacks Project, Lemma 67.9.4](https://stacks.math.columbia.edu/tag/03IU)
* [Stacks Project, Lemma 67.9.5](https://stacks.math.columbia.edu/tag/03IT)
* [Stacks Project, Lemma 67.40.6](https://stacks.math.columbia.edu/tag/04NX)
-/

public section

open CategoryTheory Limits MorphismProperty

namespace TauCeti.AlgebraicGeometry.Spaces

open _root_.AlgebraicGeometry

universe u

variable {F G H : SchemePresheaf.{u}}

/-- A morphism `f : F ⟶ G` of algebraic spaces is *closed on points* if the map `|F| ⟶ |G|` is
closed (Stacks, Definition 67.9.2 (03HI)). -/
@[stacks 03HI "(1)"]
def ClosedOnPoints : MorphismProperty SchemePresheaf.{u} := fun _ _ f ↦
  IsClosedMap (pointSet.map f)

namespace ClosedOnPoints

/-- Unfolds `ClosedOnPoints f` to the closedness of the map on points. -/
theorem iff_isClosedMap {f : F ⟶ G} : ClosedOnPoints f ↔ IsClosedMap (pointSet.map f) :=
  Iff.rfl

/-- Morphisms closed on points contain the identities and are stable under composition. -/
instance isMultiplicative : ClosedOnPoints.{u}.IsMultiplicative where
  id_mem F := by
    rw [iff_isClosedMap, pointSet.map_id]
    exact .id
  comp_mem f g hf hg := by
    rw [iff_isClosedMap, pointSet.map_comp]
    exact (iff_isClosedMap.1 hg).comp hf

/-- Being closed on points is invariant under isomorphism. -/
instance respectsIso : ClosedOnPoints.{u}.RespectsIso :=
  respectsIso_of_isStableUnderComposition fun _ _ f (_ : IsIso f) ↦
    pointSet.isClosedMap_map_of_isIso f

/-- A morphism of schemes is closed on points, as a morphism of presheaves, exactly when it is a
closed map. -/
@[simp]
theorem yoneda_map_iff {X Y : Scheme.{u}} {f : X ⟶ Y} :
    ClosedOnPoints (yoneda.map f) ↔ IsClosedMap f :=
  pointSet.isClosedMap_map_yoneda_map_iff

end ClosedOnPoints

/-- A morphism `f : F ⟶ G` of algebraic spaces is *universally closed* if for every morphism
`Z ⟶ G` the map `|F ×_G Z| ⟶ |Z|` is closed (Stacks, Definition 67.9.2 (03HI)). By
`UniversallyClosedSpace.iff_forall_pullback_snd` it is enough that this holds for schemes `Z`. -/
@[stacks 03HI "(2)"]
def UniversallyClosedSpace : MorphismProperty SchemePresheaf.{u} :=
  ClosedOnPoints.universally

namespace UniversallyClosedSpace

/-- Unfolds `UniversallyClosedSpace` to `MorphismProperty.universally`. -/
theorem _root_.TauCeti.AlgebraicGeometry.Spaces.universallyClosedSpace_def :
    UniversallyClosedSpace.{u} = ClosedOnPoints.universally :=
  (rfl)

/-- Universally closed morphisms are stable under base change (Stacks, Lemma 67.9.3 (03IS)). -/
@[stacks 03IS]
instance isStableUnderBaseChange : UniversallyClosedSpace.{u}.IsStableUnderBaseChange :=
  universally_isStableUnderBaseChange _

/-- Universally closed morphisms are stable under composition (Stacks, Lemma 67.9.4 (03IU)) and
contain the identities. -/
@[stacks 03IU]
instance isMultiplicative : UniversallyClosedSpace.{u}.IsMultiplicative where
  toIsStableUnderComposition := IsStableUnderComposition.universally _
  id_mem _ _ _ _ _ _ sq :=
    have := sq.isIso_fst_of_isIso
    pointSet.isClosedMap_map_of_isIso _

/-- Being universally closed is invariant under isomorphism. -/
instance respectsIso : UniversallyClosedSpace.{u}.RespectsIso :=
  universally_respectsIso _

/-- **Composites** of universally closed morphisms are universally closed. -/
theorem comp {f : F ⟶ G} {g : G ⟶ H} (hf : UniversallyClosedSpace f)
    (hg : UniversallyClosedSpace g) : UniversallyClosedSpace (f ≫ g) :=
  comp_mem _ _ _ hf hg

/-- **Base change**, for the chosen fibre product: if `f : F ⟶ H` is universally closed, so is the
second projection `F ×_H G ⟶ G` for every `g : G ⟶ H`. -/
theorem pullback_snd {f : F ⟶ H} (hf : UniversallyClosedSpace f) (g : G ⟶ H) :
    UniversallyClosedSpace (pullback.snd f g) :=
  MorphismProperty.pullback_snd f g hf

/-- A universally closed morphism is closed on points. -/
theorem closedOnPoints {f : F ⟶ G} (hf : UniversallyClosedSpace f) : ClosedOnPoints f :=
  universally_le _ _ hf

/-- If the second projection of the chosen fibre product of `f` and `g` is closed on points, then so
is that of every fibre product. -/
private theorem closedOnPoints_snd {E : SchemePresheaf.{u}} {fst : E ⟶ F} {snd : E ⟶ G}
    {f : F ⟶ H} {g : G ⟶ H} (sq : IsPullback fst snd f g)
    (h : ClosedOnPoints (pullback.snd f g)) : ClosedOnPoints snd := by
  rwa [← sq.isoPullback_hom_snd, ClosedOnPoints.cancel_left_of_respectsIso]

/-- **Universal closedness is tested on base changes to schemes** (Stacks, Lemma 67.9.5
(03IT)). -/
@[stacks 03IT "(1) and (2)"]
theorem iff_forall_pullback_snd {f : F ⟶ G} :
    UniversallyClosedSpace f ↔
      ∀ ⦃T : Scheme.{u}⦄ (t : yoneda.obj T ⟶ G), ClosedOnPoints (pullback.snd f t) := by
  refine ⟨fun h T t ↦ (h.pullback_snd t).closedOnPoints, fun h _ _ i₁ i₂ f' sq ↦
    pointSet.isClosedMap_map_of_forall_pullback_snd fun _ t ↦
      closedOnPoints_snd ((IsPullback.of_hasPullback f' t).paste_horiz sq.flip) (h _)⟩

/-- **Universal closedness is tested on base changes to affine schemes** (Stacks, Lemma 67.9.5
(03IT)). -/
@[stacks 03IT "(1) and (3)"]
theorem iff_forall_isAffine {f : F ⟶ G} :
    UniversallyClosedSpace f ↔ ∀ ⦃T : Scheme.{u}⦄ [IsAffine T] (t : yoneda.obj T ⟶ G),
      ClosedOnPoints (pullback.snd f t) := by
  refine ⟨fun h T _ t ↦ (h.pullback_snd t).closedOnPoints, fun h ↦
    iff_forall_pullback_snd.2 fun T t W hW ↦ ?_⟩
  -- Test closedness of the image on an affine cover of `T`.
  let e := pointSet.homeomorphOfScheme T
  rw [← e.isClosed_preimage, ← isOpen_compl_iff,
    T.affineCover.isOpenCover_opensRange.isOpen_iff_inter]
  intro i
  let j := T.affineCover.f i
  have sq := IsPullback.of_hasPullback (pullback.snd f t) (yoneda.map j)
  rw [Scheme.Hom.coe_opensRange, ← Set.image_preimage_eq_inter_range]
  refine j.isOpenEmbedding.isOpenMap _ ?_
  have hj : e ∘ j = pointSet.map (yoneda.map j) ∘ pointSet.homeomorphOfScheme _ :=
    funext fun x ↦ (pointSet.map_yoneda_map_homeomorphOfScheme j x).symm
  rw [Set.preimage_compl, isOpen_compl_iff, ← Set.preimage_comp, hj, Set.preimage_comp,
    Homeomorph.isClosed_preimage, pointSet.preimage_map_image_map sq]
  exact closedOnPoints_snd (sq.paste_horiz (.of_hasPullback f t)) (h _) _
    (hW.preimage (pointSet.continuous_map _))

/-- **Agreement on representable morphisms.** A morphism representable by schemes is universally
closed exactly when its base changes to schemes are universally closed. -/
theorem iff_presheaf {f : F ⟶ G} (hf : yoneda.relativelyRepresentable f) :
    UniversallyClosedSpace f ↔ MorphismProperty.presheaf @UniversallyClosed f := by
  have : RespectsIso @UniversallyClosed.{u} := universallyClosed_respectsIso
  refine ⟨fun h ↦ relative_of_snd hf fun T g ↦ ⟨fun _ _ _ _ _ sq ↦ ?_⟩, fun h ↦
    iff_forall_pullback_snd.2 fun T t ↦ ?_⟩
  · exact ClosedOnPoints.yoneda_map_iff.1
      (h _ _ _ ((sq.flip.map yoneda).paste_horiz (hf.isPullback g)).flip)
  · have : UniversallyClosed (hf.snd t) := h.property_snd t
    rw [← ClosedOnPoints.cancel_left_of_respectsIso (hf.isPullback t).isoPullback.hom,
      (hf.isPullback t).isoPullback_hom_snd, ClosedOnPoints.yoneda_map_iff]
    exact (hf.snd t).isClosedMap

/-- **Agreement with schemes.** A morphism of schemes is universally closed as a morphism of
algebraic spaces exactly when it is universally closed. -/
@[simp]
theorem yoneda_map_iff {X Y : Scheme.{u}} {f : X ⟶ Y} :
    UniversallyClosedSpace (yoneda.map f) ↔ UniversallyClosed f :=
  (iff_presheaf (.map yoneda f)).trans relative_map_iff

/-- If `p : E ⟶ F` is surjective on points and `p ≫ f` is universally closed, then so is `f`. -/
theorem of_comp_surjective {E : SchemePresheaf.{u}} {p : E ⟶ F} {f : F ⟶ G}
    (h : UniversallyClosedSpace (p ≫ f)) (hp : SurjectiveOnPoints p) :
    UniversallyClosedSpace f := fun _ _ i₁ i₂ f' sq ↦ by
  have h' := h _ _ _ ((IsPullback.of_hasPullback p i₁).paste_vert sq.flip).flip
  rw [ClosedOnPoints.iff_isClosedMap, pointSet.map_comp] at h'
  exact .of_comp_surjective
    (SurjectiveOnPoints.iff_surjective_map.1 (MorphismProperty.pullback_snd p i₁ hp))
    (pointSet.continuous_map _) h'

/-- If `f ≫ g` is universally closed and `g` is separated, then `f` is universally closed (Stacks,
Lemma 67.40.6 (04NX)). -/
@[stacks 04NX]
theorem of_comp {f : F ⟶ G} {g : G ⟶ H} (hfg : UniversallyClosedSpace (f ≫ g))
    (hg : IsSeparatedSpace g) : UniversallyClosedSpace f :=
  have hle : @IsClosedImmersion.{u} ≤ @UniversallyClosed := fun _ _ k hk ↦
    have : IsClosedImmersion k := hk
    inferInstance
  have : UniversallyClosedSpace.{u}.HasOfPostcompProperty IsSeparatedSpace :=
    hasOfPostcompProperty_iff_le_diagonal.2 fun _ _ _ hk ↦
      have hd := IsSeparatedSpace.iff_diagonal.1 hk
      (iff_presheaf hd.rep).2 (relative_monotone hle _ hd)
  UniversallyClosedSpace.of_postcomp f g hg hfg

/-- If the base change of `f : F ⟶ G` along a morphism `b : G' ⟶ G` representable by fpqc covers is
universally closed, then so is `f`. -/
theorem of_pullback_snd_of_isFpqcCover {G' : SchemePresheaf.{u}} {b : G' ⟶ G}
    (hb : MorphismProperty.presheaf @IsFpqcCover b) {f : F ⟶ G}
    (h : UniversallyClosedSpace (pullback.snd f b)) : UniversallyClosedSpace f := by
  refine iff_forall_pullback_snd.2 fun T t W hW ↦ ?_
  -- The base change `s` of `b` to `T` is a quotient map, so test closedness on its source `T'`.
  have := hb.property_snd t
  let s := hb.rep.snd t
  rw [← (pointSet.isQuotientMap_map_yoneda_map (IsFpqcCover.isQuotientMap s)).isClosed_preimage,
    pointSet.preimage_map_image_map (.of_hasPullback (pullback.snd f t) (yoneda.map s))]
  -- The base change of `f` to `T'` is also a base change of that to `G'`.
  have sq := (IsPullback.of_hasPullback (pullback.snd f t) (yoneda.map s)).paste_horiz
    (.of_hasPullback f t)
  rw [← hb.rep.w t] at sq
  exact h _ _ _ (IsPullback.of_right' sq (.of_hasPullback f b)).flip _
    (hW.preimage (pointSet.continuous_map _))

/-- **Locality on the target.** Let `b : G' ⟶ G` be representable by fpqc covers, for instance by
fppf covers (`presheaf_isFpqcCover_of_fppf`). Then `f : F ⟶ G` is universally closed exactly when
its base change along `b` is. -/
theorem iff_pullback_snd_of_isFpqcCover {G' : SchemePresheaf.{u}} {b : G' ⟶ G}
    (hb : MorphismProperty.presheaf @IsFpqcCover b) {f : F ⟶ G} :
    UniversallyClosedSpace f ↔ UniversallyClosedSpace (pullback.snd f b) :=
  ⟨fun h ↦ h.pullback_snd b, of_pullback_snd_of_isFpqcCover hb⟩

/-- **Locality on the target**, for an étale atlas. -/
theorem iff_pullback_snd_of_etaleAtlas {V : Scheme.{u}} {b : yoneda.obj V ⟶ G}
    (hb : EtaleAtlas b) {f : F ⟶ G} :
    UniversallyClosedSpace f ↔ UniversallyClosedSpace (pullback.snd f b) :=
  iff_pullback_snd_of_isFpqcCover hb.presheaf_isFpqcCover

end UniversallyClosedSpace

end TauCeti.AlgebraicGeometry.Spaces
