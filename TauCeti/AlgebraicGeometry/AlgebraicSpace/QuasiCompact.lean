/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.FpqcCover
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Points.Surjective
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Separated
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Points.Compact
import TauCeti.AlgebraicGeometry.Morphisms.QuasiCompact
import TauCeti.CategoryTheory.MorphismProperty.Limits

/-!
# Quasi-compact morphisms of algebraic spaces

A morphism `f : F ⟶ G` of algebraic spaces is *quasi-compact*, `Spaces.QuasiCompactSpace`, if for
every morphism `h_T ⟶ G` from an affine scheme the space of points `|F ×_G T|` is quasi-compact.
Then `|F ×_G Z|` is quasi-compact for every algebraic space `Z` over `G` with `|Z|` quasi-compact
(`Spaces.QuasiCompactSpace.iff_forall_compactSpace`), which is Definition 67.8.2 (03HE) of the
Stacks Project.

Being quasi-compact agrees with the notion for schemes and for morphisms representable by schemes,
is stable under composition and base change, and may be tested after base change along a morphism
representable by fpqc covers, in particular an étale atlas or an fppf cover. For a morphism from an
algebraic space `F` to an affine scheme it says that `|F|` is quasi-compact.

As for `Spaces.EtaleLocal`, the predicate is defined for all morphisms of presheaves on schemes, and
the results ask only for the parts of being an algebraic space that they use.

## Main declarations

* `TauCeti.AlgebraicGeometry.Spaces.QuasiCompactSpace`: the property.
* `TauCeti.AlgebraicGeometry.Spaces.QuasiCompactSpace.yoneda_map_iff` and
  `TauCeti.AlgebraicGeometry.Spaces.QuasiCompactSpace.iff_presheaf`: agreement with schemes and with
  morphisms representable by schemes.
* `TauCeti.AlgebraicGeometry.Spaces.QuasiCompactSpace.isStableUnderBaseChange` and
  `TauCeti.AlgebraicGeometry.Spaces.QuasiCompactSpace.comp`: stability under base change and
  composition.
* `TauCeti.AlgebraicGeometry.Spaces.QuasiCompactSpace.iff_pullback_snd_of_isFpqcCover`: locality on
  the target.
* `TauCeti.AlgebraicGeometry.Spaces.QuasiCompactSpace.of_comp_surjective` and
  `TauCeti.AlgebraicGeometry.Spaces.QuasiCompactSpace.of_comp`: cancellation.
* `TauCeti.AlgebraicGeometry.Spaces.QuasiCompactSpace.iff_compactSpace`: morphisms to an affine
  scheme.

## References

* [Stacks Project, Definition 67.8.2](https://stacks.math.columbia.edu/tag/03HE)
* [Stacks Project, Lemma 67.8.4](https://stacks.math.columbia.edu/tag/03HF)
* [Stacks Project, Lemma 67.8.5](https://stacks.math.columbia.edu/tag/03HG)
* [Stacks Project, Lemma 67.8.6](https://stacks.math.columbia.edu/tag/040W)
* [Stacks Project, Lemma 67.8.9](https://stacks.math.columbia.edu/tag/03KS)
-/

public section

open CategoryTheory Limits MorphismProperty

namespace TauCeti.AlgebraicGeometry.Spaces

open _root_.AlgebraicGeometry

universe u

variable {F G H : SchemePresheaf.{u}}

/-- A morphism `f : F ⟶ G` of algebraic spaces is *quasi-compact* if the space of points of
`F ×_G T` is quasi-compact for every morphism `h_T ⟶ G` from an affine scheme `T`. -/
def QuasiCompactSpace : MorphismProperty SchemePresheaf.{u} := fun _ G f ↦
  ∀ ⦃T : Scheme.{u}⦄ [IsAffine T] (t : yoneda.obj T ⟶ G), CompactSpace (pointSet (pullback f t))

namespace QuasiCompactSpace

/-- Unfolds `QuasiCompactSpace f` to the quasi-compactness of `|F ×_G T|` for all affine schemes `T`
over `G`. -/
theorem iff_forall_isAffine {f : F ⟶ G} :
    QuasiCompactSpace f ↔ ∀ ⦃T : Scheme.{u}⦄ [IsAffine T] (t : yoneda.obj T ⟶ G),
      CompactSpace (pointSet (pullback f t)) :=
  Iff.rfl

/-- If `p : Z' ⟶ Z` is surjective on points and `|F ×_G Z'|` is quasi-compact, then so is
`|F ×_G Z|`. -/
private theorem compactSpace_of_surjectiveOnPoints {Z Z' E : SchemePresheaf.{u}} {p : Z' ⟶ Z}
    (hp : SurjectiveOnPoints p) {f : F ⟶ G} {g : Z ⟶ G} {fst : E ⟶ F} {snd : E ⟶ Z}
    (sq : IsPullback fst snd f g) [CompactSpace (pointSet (pullback f (p ≫ g)))] :
    CompactSpace (pointSet E) := by
  have h := IsPullback.of_right' (.of_hasPullback f (p ≫ g)) sq
  exact (SurjectiveOnPoints.isStableUnderBaseChange.of_isPullback h.flip hp).compactSpace

/-- Quasi-compact morphisms are stable under base change (Stacks, Lemma 67.8.4 (03HF)). -/
@[stacks 03HF]
instance isStableUnderBaseChange : QuasiCompactSpace.{u}.IsStableUnderBaseChange where
  of_isPullback {_ _ _ _ f _ _ g'} sq hg _ _ t :=
    have := hg (t ≫ f)
    (SurjectiveOnPoints.of_isIso
      ((IsPullback.of_hasPullback g' t).paste_horiz sq).isoPullback.inv).compactSpace

/-- Being quasi-compact is invariant under isomorphism. -/
instance respectsIso : QuasiCompactSpace.{u}.RespectsIso :=
  IsStableUnderBaseChange.respectsIso

/-- **Base change**, for the chosen fibre product: if `f : F ⟶ H` is quasi-compact, so is the second
projection `F ×_H G ⟶ G` for every `g : G ⟶ H`. -/
theorem pullback_snd {f : F ⟶ H} (hf : QuasiCompactSpace f) (g : G ⟶ H) :
    QuasiCompactSpace (pullback.snd f g) :=
  MorphismProperty.pullback_snd f g hf

/-- Let `f : F ⟶ G` be quasi-compact, and let `Z` have quasi-compact space of points and an étale
atlas, for instance an algebraic space. For every fibre product `E` of `f` and a morphism `Z ⟶ G`,
the space of points `|E|` is quasi-compact. -/
theorem compactSpace_of_isPullback {f : F ⟶ G} (hf : QuasiCompactSpace f)
    {Z E : SchemePresheaf.{u}} (hZ : ∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ Z), EtaleAtlas a)
    [CompactSpace (pointSet Z)] {g : Z ⟶ G} {fst : E ⟶ F} {snd : E ⟶ Z}
    (sq : IsPullback fst snd f g) : CompactSpace (pointSet E) := by
  obtain ⟨V, _, b, hb⟩ := (compactSpace_pointSet_iff_exists_etaleAtlas hZ).1 ‹_›
  have := hf (b ≫ g)
  exact compactSpace_of_surjectiveOnPoints
    (SurjectiveOnPoints.iff_surjective_ofHom.2 hb.ofHom_surjective) sq

/-- If `f : F ⟶ G` is quasi-compact and `G` has quasi-compact space of points and an étale atlas,
for instance is an algebraic space, then the space of points `|F|` is quasi-compact. -/
theorem compactSpace {f : F ⟶ G} (hf : QuasiCompactSpace f)
    (hG : ∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ G), EtaleAtlas a) [CompactSpace (pointSet G)] :
    CompactSpace (pointSet F) :=
  hf.compactSpace_of_isPullback hG (IsPullback.id_horiz f)

/-- **The definition of the Stacks Project** (Definition 67.8.2 (03HE)): a morphism `f : F ⟶ G` is
quasi-compact exactly when `|F ×_G Z|` is quasi-compact for every morphism `Z ⟶ G` from an algebraic
space with `|Z|` quasi-compact. -/
@[stacks 03HE]
theorem iff_forall_compactSpace {f : F ⟶ G} :
    QuasiCompactSpace f ↔ ∀ ⦃Z : SchemePresheaf.{u}⦄ (_ : IsAlgebraicSpace Z)
      [CompactSpace (pointSet Z)] (g : Z ⟶ G), CompactSpace (pointSet (pullback f g)) :=
  ⟨fun hf _ hZ _ g ↦ hf.compactSpace_of_isPullback hZ.exists_etaleAtlas (.of_hasPullback f g),
    fun h T _ t ↦ h (.yoneda_obj T) t⟩

/-- **Agreement on representable morphisms.** A morphism representable by schemes is quasi-compact
exactly when its base changes to schemes are quasi-compact. -/
theorem iff_presheaf {f : F ⟶ G} (hf : yoneda.relativelyRepresentable f) :
    QuasiCompactSpace f ↔ MorphismProperty.presheaf @QuasiCompact f := by
  have : RespectsIso @QuasiCompact.{u} := IsStableUnderBaseChange.respectsIso
  refine ⟨fun h ↦ relative_of_snd hf fun T g ↦
    IsZariskiLocalAtTarget.of_openCover T.affineCover fun i ↦ ?_, fun h T _ t ↦ ?_⟩
  · -- The base change of `f` to an affine open of `T` is a scheme.
    have sq := (((IsPullback.of_hasPullback (hf.snd g) (T.affineCover.f i)).map yoneda).paste_horiz
      (hf.isPullback g))
    have := h (yoneda.map (T.affineCover.f i) ≫ g)
    have := (SurjectiveOnPoints.of_isIso sq.isoPullback.inv).compactSpace
    exact (quasiCompact_iff_compactSpace _).2 (pointSet.compactSpace_yoneda_obj_iff.1 this)
  · have : QuasiCompact (hf.snd t) := h.property_snd t
    have := QuasiCompact.compactSpace_of_compactSpace (hf.snd t)
    exact (SurjectiveOnPoints.of_isIso (hf.isPullback t).isoPullback.hom).compactSpace

/-- **Agreement with schemes.** A morphism of schemes is quasi-compact as a morphism of algebraic
spaces exactly when it is quasi-compact. -/
@[simp]
theorem yoneda_map_iff {X Y : Scheme.{u}} {f : X ⟶ Y} :
    QuasiCompactSpace (yoneda.map f) ↔ QuasiCompact f :=
  (iff_presheaf (.map yoneda f)).trans relative_map_iff

/-- The identity is quasi-compact. -/
instance containsIdentities : QuasiCompactSpace.{u}.ContainsIdentities where
  id_mem F :=
    have : RespectsIso @QuasiCompact.{u} := IsStableUnderBaseChange.respectsIso
    (iff_presheaf (.of_isIso _ _)).2 ((relative_isMultiplicative (F := yoneda) _).id_mem F)

/-- A composite `f ≫ g` of quasi-compact morphisms is quasi-compact if the base changes of the
source of `g` to affine schemes have étale atlases. -/
theorem comp_of_exists_etaleAtlas_pullback {f : F ⟶ G} {g : G ⟶ H} (hf : QuasiCompactSpace f)
    (hg : QuasiCompactSpace g)
    (hG : ∀ ⦃T : Scheme.{u}⦄ [IsAffine T] (t : yoneda.obj T ⟶ H),
      ∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ pullback g t), EtaleAtlas a) :
    QuasiCompactSpace (f ≫ g) := fun T _ t ↦ by
  -- `F ×_H T` is the fibre product of `F` and `G ×_H T` over `G`.
  have := hg t
  have := hf.compactSpace_of_isPullback (hG t) (.of_hasPullback f (pullback.fst g t))
  exact (SurjectiveOnPoints.of_isIso ((IsPullback.of_hasPullback f (pullback.fst g t)).paste_vert
    (.of_hasPullback g t)).isoPullback.hom).compactSpace

/-- **Composites** of quasi-compact morphisms are quasi-compact (Stacks, Lemma 67.8.5 (03HG)). The
intermediate presheaf `G` needs an étale atlas and `H` a representable diagonal; both hold for
algebraic spaces. -/
@[stacks 03HG]
theorem comp {f : F ⟶ G} {g : G ⟶ H} (hf : QuasiCompactSpace f) (hg : QuasiCompactSpace g)
    (hG : ∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ G), EtaleAtlas a) (hH : RepresentableDiagonal H) :
    QuasiCompactSpace (f ≫ g) :=
  hf.comp_of_exists_etaleAtlas_pullback hg fun T _ t ↦
    hH.exists_etaleAtlas_pullback hG ⟨T, 𝟙 _, .of_isIso _⟩ g t

/-- If `p : E ⟶ F` is surjective on points and `p ≫ f` is quasi-compact, then so is `f` (Stacks,
Lemma 67.8.6 (040W)). -/
@[stacks 040W "(2)"]
theorem of_comp_surjective {E : SchemePresheaf.{u}} {p : E ⟶ F} {f : F ⟶ G}
    (h : QuasiCompactSpace (p ≫ f)) (hp : SurjectiveOnPoints p) : QuasiCompactSpace f := by
  intro T _ t
  have := h t
  -- `E ×_G T ⟶ F ×_G T` is a base change of `p`.
  have sq : IsPullback (pullback.fst (p ≫ f) t) (pullback.lift (pullback.fst (p ≫ f) t ≫ p)
      (pullback.snd (p ≫ f) t) (by simp [pullback.condition])) p (pullback.fst f t) :=
    .of_bot (by simpa using IsPullback.of_hasPullback (p ≫ f) t) (by simp) (.of_hasPullback f t)
  exact (SurjectiveOnPoints.isStableUnderBaseChange.of_isPullback sq hp).compactSpace

/-- If `f ≫ g` is quasi-compact and `g` is quasi-separated, then `f` is quasi-compact, provided that
the base changes of the source of `f ≫ g` to affine schemes have étale atlases. -/
theorem of_comp_of_exists_etaleAtlas_pullback {f : F ⟶ G} {g : G ⟶ H}
    (hfg : QuasiCompactSpace (f ≫ g)) (hg : IsQuasiSeparatedSpace g)
    (hF : ∀ ⦃T : Scheme.{u}⦄ [IsAffine T] (t : yoneda.obj T ⟶ H),
      ∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ pullback (f ≫ g) t), EtaleAtlas a) :
    QuasiCompactSpace f := fun T _ t ↦ by
  -- `F ×_G T ⟶ F ×_H T` is a base change of the diagonal of `g`.
  have := hfg (t ≫ g)
  have hd := IsQuasiSeparatedSpace.iff_diagonal.1 hg
  have hk := (iff_presheaf hd.rep).2 hd
  exact (isStableUnderBaseChange.of_isPullback (pullback_map_diagonal_isPullback f t g) hk
    ).compactSpace (hF _)

/-- If `f ≫ g` is quasi-compact and `g` is quasi-separated, then `f` is quasi-compact (Stacks, Lemma
67.8.9 (03KS)). The source `F` needs an étale atlas and `H` a representable diagonal; both hold for
algebraic spaces. -/
@[stacks 03KS]
theorem of_comp {f : F ⟶ G} {g : G ⟶ H} (hfg : QuasiCompactSpace (f ≫ g))
    (hg : IsQuasiSeparatedSpace g) (hF : ∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ F), EtaleAtlas a)
    (hH : RepresentableDiagonal H) : QuasiCompactSpace f :=
  hfg.of_comp_of_exists_etaleAtlas_pullback hg fun T _ t ↦
    hH.exists_etaleAtlas_pullback hF ⟨T, 𝟙 _, .of_isIso _⟩ _ t

/-- **Quasi-compact morphisms to an affine scheme.** A morphism `F ⟶ h_S` to an affine scheme, from
a presheaf with an étale atlas, for instance an algebraic space, is quasi-compact exactly when the
space of points `|F|` is quasi-compact. -/
theorem iff_compactSpace {S : Scheme.{u}} [IsAffine S] {f : F ⟶ yoneda.obj S}
    (hF : ∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ F), EtaleAtlas a) :
    QuasiCompactSpace f ↔ CompactSpace (pointSet F) := by
  refine ⟨fun h ↦ h.compactSpace ⟨S, 𝟙 _, .of_isIso _⟩, fun h ↦ ?_⟩
  obtain ⟨V, _, b, hb⟩ := (compactSpace_pointSet_iff_exists_etaleAtlas hF).1 h
  refine of_comp_surjective (p := b) ?_
    (SurjectiveOnPoints.iff_surjective_ofHom.2 hb.ofHom_surjective)
  rw [← yoneda.map_preimage (b ≫ f), yoneda_map_iff]
  infer_instance

/-- If the base change of `f : F ⟶ G` along a morphism `b : G' ⟶ G` representable by fpqc covers is
quasi-compact, then so is `f`. -/
theorem of_pullback_snd_of_isFpqcCover {G' : SchemePresheaf.{u}} {b : G' ⟶ G}
    (hb : MorphismProperty.presheaf @IsFpqcCover b) {f : F ⟶ G}
    (h : QuasiCompactSpace (pullback.snd f b)) : QuasiCompactSpace f := by
  intro T _ t
  -- A quasi-compact open `V` of the scheme `G' ×_G T` surjects onto `T`.
  have := hb.property_snd t
  obtain ⟨V, _, _, _⟩ := IsFpqcCover.exists_opens_quasiCompact (hb.rep.snd t)
  have : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace (V.ι ≫ hb.rep.snd t)
  have hV : (yoneda.map V.ι ≫ hb.rep.fst t) ≫ b = yoneda.map (V.ι ≫ hb.rep.snd t) ≫ t := by
    simp [hb.rep.w t]
  have := h.compactSpace_of_isPullback ⟨V, 𝟙 _, .of_isIso _⟩
    (.of_hasPullback _ (yoneda.map V.ι ≫ hb.rep.fst t))
  have sq := (IsPullback.of_hasPullback (pullback.snd f b)
    (yoneda.map V.ι ≫ hb.rep.fst t)).paste_horiz (IsPullback.of_hasPullback f b)
  rw [hV] at sq
  have := (SurjectiveOnPoints.of_isIso sq.isoPullback.hom).compactSpace
  exact compactSpace_of_surjectiveOnPoints (SurjectiveOnPoints.yoneda_map_iff.2 ‹_›)
    (.of_hasPullback f t)

/-- **Locality on the target.** Let `b : G' ⟶ G` be representable by fpqc covers, for instance by
fppf covers (`presheaf_isFpqcCover_of_fppf`). Then `f : F ⟶ G` is quasi-compact exactly when its
base change along `b` is. -/
theorem iff_pullback_snd_of_isFpqcCover {G' : SchemePresheaf.{u}} {b : G' ⟶ G}
    (hb : MorphismProperty.presheaf @IsFpqcCover b) {f : F ⟶ G} :
    QuasiCompactSpace f ↔ QuasiCompactSpace (pullback.snd f b) :=
  ⟨fun h ↦ h.pullback_snd b, of_pullback_snd_of_isFpqcCover hb⟩

/-- **Locality on the target**, for an étale atlas. -/
theorem iff_pullback_snd_of_etaleAtlas {V : Scheme.{u}} {b : yoneda.obj V ⟶ G}
    (hb : EtaleAtlas b) {f : F ⟶ G} :
    QuasiCompactSpace f ↔ QuasiCompactSpace (pullback.snd f b) :=
  iff_pullback_snd_of_isFpqcCover hb.presheaf_isFpqcCover

end QuasiCompactSpace

namespace AlgSpace

/-- Quasi-compact morphisms of algebraic spaces are stable under composition and contain the
identities. -/
instance quasiCompactSpace_isMultiplicative :
    (QuasiCompactSpace.inverseImage toPresheaf.{u}).IsMultiplicative where
  id_mem F := QuasiCompactSpace.containsIdentities.id_mem F.obj
  comp_mem {_ G H} _ _ hf hg :=
    QuasiCompactSpace.comp hf hg G.property.exists_etaleAtlas H.property.representableDiagonal

/-- Quasi-compact morphisms of algebraic spaces are stable under base change. -/
instance quasiCompactSpace_isStableUnderBaseChange :
    (QuasiCompactSpace.inverseImage toPresheaf.{u}).IsStableUnderBaseChange where
  of_isPullback sq hf :=
    QuasiCompactSpace.isStableUnderBaseChange.of_isPullback (sq.map toPresheaf) hf

end AlgSpace

end TauCeti.AlgebraicGeometry.Spaces
