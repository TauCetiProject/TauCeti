/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Points.Compact
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Points.SchemeLocus
public import Mathlib.Topology.Spectral.Prespectral

/-!
# Zariski covers of an algebraic space by opens with an affine étale cover

Every algebraic space `F` is covered by open subspaces that have an étale atlas by an affine scheme;
if `F` lies over a scheme `S`, then each of them may be chosen to map into an affine open of `S`
(Stacks, Lemma 66.6.2 (03FY)). In fact these open subspaces form a basis: every point has
arbitrarily small such neighbourhoods. As an open subspace has an affine étale atlas exactly when
its space of points is quasi-compact, the quasi-compact open subsets of `|F|` form a basis of its
topology.

With the largest open subscheme of `F` this reduces the question whether `F` is a scheme to the case
where `F` has an affine étale atlas and the base is affine.

## Main results

* `TauCeti.AlgebraicGeometry.Spaces.exists_etaleAtlas_opensSubfunctor`: a morphism `h_U ⟶ F`
  representable by étale morphisms is an étale atlas of the open subspace of its image.
* `TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.isCompact_iff_exists_isAffine`: an open subset of
  `|F|` is quasi-compact if and only if its open subspace has an affine étale atlas.
* `TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.exists_mem_le_isAffine`: every point of `F` has
  arbitrarily small open neighbourhoods with an affine étale atlas that map into an affine open of
  the base.
* `TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.exists_iSup_eq_top_isAffine`: the resulting Zariski
  cover.
* `TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.prespectralSpace_pointSet`: the quasi-compact open
  subsets of `|F|` form a basis.
* `TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.isRepresentable_iff_forall_isAffine`: an
  algebraic space over `S` is a scheme if and only if its open subspaces with an affine étale atlas
  that map into an affine open of `S` are schemes.

## References

* [Stacks Project, Lemma 66.6.2](https://stacks.math.columbia.edu/tag/03FY)
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace

namespace TauCeti.AlgebraicGeometry.Spaces

open _root_.AlgebraicGeometry

universe u

variable {F : SchemePresheaf.{u}}

/-- A morphism `a : h_U ⟶ F` representable by étale morphisms factors through an étale atlas of the
open subspace of `F` whose set of points is the image of `a`. -/
theorem exists_etaleAtlas_opensSubfunctor {U : Scheme.{u}} {a : yoneda.obj U ⟶ F}
    (ha : MorphismProperty.presheaf @Etale a) {W : Opens (pointSet F)}
    (hW : (W : Set (pointSet F)) = Set.range (pointSet.ofHom a)) :
    ∃ b : yoneda.obj U ⟶ (opensSubfunctor W).toFunctor,
      b ≫ (opensSubfunctor W).ι = a ∧ EtaleAtlas b := by
  have hr : Set.range (pointSet.map a) = Set.range (pointSet.ofHom a) := by
    rw [← pointSet.map_comp_homeomorphOfScheme, EquivLike.range_comp]
  obtain ⟨b, hb⟩ := (exists_comp_eq_iff_range_map_subset
    (presheaf_isOpenImmersion_opensSubfunctor_ι W) (f := a)).2 (by simp [hr, hW])
  -- Mathlib's `relative_isStableUnderBaseChange` is a lemma rather than an instance.
  have : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange _
  have he : MorphismProperty.presheaf @Etale b :=
    MorphismProperty.IsStableUnderBaseChange.hasOfPostcompProperty_monomorphisms.of_postcomp b
      (opensSubfunctor W).ι (MorphismProperty.monomorphisms.infer_property _) (hb ▸ ha)
  refine ⟨b, hb, he, (pointSet.map_surjective_iff he.rep).1 fun p ↦ ?_⟩
  have hp : pointSet.map (opensSubfunctor W).ι p ∈ Set.range (pointSet.map a) := by
    rw [hr, ← hW, ← range_map_opensSubfunctor_ι]
    exact ⟨p, rfl⟩
  obtain ⟨q, hq⟩ := hp
  exact ⟨q, pointSet.map_injective (opensSubfunctor W).ι (by rw [pointSet.map_map, hb, hq])⟩

/-- Let `a : h_U ⟶ F` be representable by étale morphisms. An open subscheme `V` of `U` is an étale
atlas of the open subspace of `F` whose set of points is the image of `V`. -/
theorem exists_etaleAtlas_opensSubfunctor_of_eq_image {U : Scheme.{u}} {a : yoneda.obj U ⟶ F}
    (ha : MorphismProperty.presheaf @Etale a) (V : U.Opens) {W : Opens (pointSet F)}
    (hW : (W : Set (pointSet F)) = pointSet.ofHom a '' V) :
    ∃ b : yoneda.obj V.toScheme ⟶ (opensSubfunctor W).toFunctor,
      b ≫ (opensSubfunctor W).ι = yoneda.map V.ι ≫ a ∧ EtaleAtlas b := by
  have h : pointSet.ofHom (yoneda.map V.ι ≫ a) = pointSet.ofHom a ∘ V.ι :=
    funext (pointSet.ofHom_yoneda_map_comp V.ι a)
  have : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  refine exists_etaleAtlas_opensSubfunctor
    ((MorphismProperty.relative_isStableUnderComposition (F := yoneda) (P := @Etale.{u})).comp_mem
      _ _ (MorphismProperty.relative_map inferInstance) ha) ?_
  rw [h, Set.range_comp, Scheme.Opens.range_ι, hW]

namespace EtaleAtlas

variable {U : Scheme.{u}} {a : yoneda.obj U ⟶ F}

/-- If `F` has an étale atlas, for instance if `F` is an algebraic space, then an open subset `W` of
`|F|` is quasi-compact if and only if the open subspace of `W` has an étale atlas by an affine
scheme. -/
theorem isCompact_iff_exists_isAffine (ha : EtaleAtlas a) {W : Opens (pointSet F)} :
    IsCompact (W : Set (pointSet F)) ↔ ∃ (V : Scheme.{u}) (_ : IsAffine V)
      (b : yoneda.obj V ⟶ (opensSubfunctor W).toFunctor), EtaleAtlas b := by
  obtain ⟨b, -, hb⟩ := exists_etaleAtlas_opensSubfunctor_of_eq_image ha.etale
    ⟨_, W.isOpen.preimage (pointSet.continuous_ofHom a)⟩
    (Set.image_preimage_eq (W : Set (pointSet F)) ha.ofHom_surjective).symm
  rw [← compactSpace_pointSet_iff_exists_etaleAtlas_isAffine ⟨_, b, hb⟩,
    ← range_map_opensSubfunctor_ι, ← Set.image_univ, ← (pointSet.isOpenEmbedding_map
      (presheaf_isOpenImmersion_opensSubfunctor_ι W)).isInducing.isCompact_iff, isCompact_univ_iff]

/-- **Small neighbourhoods with an affine étale atlas** (Stacks, Lemma 66.6.2 (03FY)): let `F` have
an étale atlas, for instance let `F` be an algebraic space, and let `f : F ⟶ h_S` be a morphism to a
scheme. Every neighbourhood `W` of a point of `F` contains an open neighbourhood whose open subspace
has an étale atlas by an affine scheme and maps into an affine open of `S`. -/
theorem exists_mem_le_isAffine (ha : EtaleAtlas a) {S : Scheme.{u}} (f : F ⟶ yoneda.obj S)
    {W : Opens (pointSet F)} {p : pointSet F} (hp : p ∈ W) :
    ∃ W' ≤ W, p ∈ W' ∧
      (∃ (V : Scheme.{u}) (_ : IsAffine V)
        (b : yoneda.obj V ⟶ (opensSubfunctor W').toFunctor), EtaleAtlas b) ∧
      ∃ (S' : S.Opens) (_ : IsAffineOpen S')
        (g : (opensSubfunctor W').toFunctor ⟶ yoneda.obj S'.toScheme),
        g ≫ yoneda.map S'.ι = (opensSubfunctor W').ι ≫ f := by
  obtain ⟨x, rfl⟩ := ha.ofHom_surjective p
  obtain ⟨h, hh⟩ := yoneda.map_surjective (a ≫ f)
  obtain ⟨S', hS', hxS', -⟩ := exists_isAffineOpen_mem_and_subset (x := h x) (U := ⊤) trivial
  -- An affine open neighbourhood of `x` in `U` that maps into `W` and into `S'`.
  obtain ⟨V, hV, hxV, hVW⟩ := exists_isAffineOpen_mem_and_subset (x := x)
    (U := ⟨_, W.isOpen.preimage (pointSet.continuous_ofHom a)⟩ ⊓ h ⁻¹ᵁ S') ⟨hp, hxS'⟩
  let W' : Opens (pointSet F) :=
    ⟨pointSet.ofHom a '' V, ha.isOpenQuotientMap.isOpenMap _ V.isOpen⟩
  obtain ⟨b, -, hb⟩ := exists_etaleAtlas_opensSubfunctor_of_eq_image ha.etale V (W := W') rfl
  refine ⟨W', ?_, ⟨x, hxV, rfl⟩, ⟨V, hV, b, hb⟩, S', hS', ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact (hVW hy).1
  · refine (exists_comp_eq_iff_range_map_subset (MorphismProperty.relative_map inferInstance)).2 ?_
    rw [pointSet.map_comp, Set.range_comp, range_map_opensSubfunctor_ι]
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    let s : S'.toScheme := ⟨h y, (hVW hy).2⟩
    exact ⟨pointSet.ofHom (𝟙 _) s, by
      rw [pointSet.map_ofHom, pointSet.map_ofHom, ← hh, Category.id_comp,
        pointSet.ofHom_yoneda_map, pointSet.ofHom_yoneda_map, Scheme.Opens.ι_apply]⟩

/-- **The Zariski cover by opens with an affine étale atlas** (Stacks, Lemma 66.6.2 (03FY)): let `F`
have an étale atlas, for instance let `F` be an algebraic space, and let `f : F ⟶ h_S` be a morphism
to a scheme. Then `F` has a small cover by open subspaces each of which has an étale atlas by an
affine scheme and maps into an affine open of `S`. -/
@[stacks 03FY]
theorem exists_iSup_eq_top_isAffine (ha : EtaleAtlas a) {S : Scheme.{u}} (f : F ⟶ yoneda.obj S) :
    ∃ (ι : Type u) (W : ι → Opens (pointSet F)), ⨆ i, W i = ⊤ ∧ ∀ i,
      (∃ (V : Scheme.{u}) (_ : IsAffine V)
        (b : yoneda.obj V ⟶ (opensSubfunctor (W i)).toFunctor), EtaleAtlas b) ∧
      ∃ (S' : S.Opens) (_ : IsAffineOpen S')
        (g : (opensSubfunctor (W i)).toFunctor ⟶ yoneda.obj S'.toScheme),
        g ≫ yoneda.map S'.ι = (opensSubfunctor (W i)).ι ≫ f := by
  choose W _ hxW hW using fun x : U ↦
    ha.exists_mem_le_isAffine f (Opens.mem_top (pointSet.ofHom a x))
  refine ⟨U, W, top_le_iff.1 fun p _ ↦ ?_, hW⟩
  obtain ⟨x, rfl⟩ := ha.ofHom_surjective p
  exact Opens.mem_iSup.2 ⟨x, hxW x⟩

/-- If `F` has an étale atlas, for instance if `F` is an algebraic space, then the quasi-compact
open subsets of `|F|` form a basis of its topology. -/
theorem prespectralSpace_pointSet (ha : EtaleAtlas a) : PrespectralSpace (pointSet F) where
  isTopologicalBasis := isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ h.1) fun p W hp hW ↦ by
    let f : F ⟶ yoneda.obj (⊤_ Scheme.{u}) := { app := fun _ ↦ ↾fun _ ↦ terminal.from _ }
    obtain ⟨W', hle, hpW', hW', -⟩ := ha.exists_mem_le_isAffine f (W := ⟨W, hW⟩) hp
    exact ⟨W', ⟨W'.isOpen, ha.isCompact_iff_exists_isAffine.2 hW'⟩, hpW', hle⟩

end EtaleAtlas

/-- **Reduction to an affine atlas and an affine base.** An algebraic space `F` over a scheme `S` is
a scheme if and only if each of its open subspaces that has an étale atlas by an affine scheme and
maps into an affine open of `S` is a scheme. -/
theorem IsAlgebraicSpace.isRepresentable_iff_forall_isAffine (hF : IsAlgebraicSpace F)
    {S : Scheme.{u}} (f : F ⟶ yoneda.obj S) :
    F.IsRepresentable ↔ ∀ (W : Opens (pointSet F)) ⦃V : Scheme.{u}⦄ [IsAffine V]
      (b : yoneda.obj V ⟶ (Spaces.opensSubfunctor W).toFunctor) (S' : S.Opens)
      (g : (Spaces.opensSubfunctor W).toFunctor ⟶ yoneda.obj S'.toScheme), EtaleAtlas b →
        IsAffineOpen S' → g ≫ yoneda.map S'.ι = (Spaces.opensSubfunctor W).ι ≫ f →
          (Spaces.opensSubfunctor W).toFunctor.IsRepresentable := by
  refine ⟨fun _ W _ _ _ _ _ _ _ _ ↦ hF.isRepresentable_opensSubfunctor_iff.2 (by simp),
    fun h ↦ ?_⟩
  obtain ⟨U, a, ha⟩ := hF.exists_etaleAtlas
  obtain ⟨ι, W, hW, hW'⟩ := ha.exists_iSup_eq_top_isAffine f
  refine hF.isRepresentable_of_iSup_eq_top (fun i ↦ ?_) hW
  obtain ⟨⟨V, _, b, hb⟩, S', hS', g, hg⟩ := hW' i
  exact h (W i) b S' g hb hS' hg

end TauCeti.AlgebraicGeometry.Spaces
