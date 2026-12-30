/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import TauCeti.AlgebraicGeometry.Gluing.Extension
public import TauCeti.AlgebraicGeometry.Limits.Affine.Localization
public import TauCeti.AlgebraicGeometry.Limits.Descent
public import TauCeti.AlgebraicGeometry.Limits.Proper
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Centre
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum

/-!
# Extending modifications of a local scheme

Let `s` be a point of a scheme `S` and `U` an open of `S` containing every point other than `s`,
such that the inclusion of `U` is quasi-compact; for instance `U = S ∖ {s}` for a closed point `s`
of a locally Noetherian scheme. Let `g : Y ⟶ Spec 𝒪_{S,s}` be of finite presentation and an
isomorphism over the inverse image of `U`, which for `U = S ∖ {s}` is the punctured spectrum of
`𝒪_{S,s}`. Then `g` is the base change along `Spec 𝒪_{S,s} ⟶ S` of a morphism `q : X ⟶ S` of
finite presentation which is an isomorphism over `U`
(`AlgebraicGeometry.Scheme.Hom.exists_isPullback_fromSpecStalk`). This is the essential
surjectivity in Stacks, Lemma 32.21.1 (0B3X). If `g` is proper, `q` can be chosen proper
(`AlgebraicGeometry.Scheme.Hom.exists_isProper_isPullback_fromSpecStalk`), as in Stacks,
Lemma 32.21.2 (0BFN). If `g` is a modification, then `q` can be chosen to be a modification
(`AlgebraicGeometry.Scheme.Hom.exists_isModification_isPullback_fromSpecStalk`).

These statements turn a modification of the local ring at a closed point of a surface into a
modification of the surface which changes nothing away from that point. Lipman's resolution of
two-dimensional schemes uses this to pass between modifications of a normal surface and of its
local rings: that rationality of a singularity passes to the local rings of its normal
modifications (Stacks, Lemma 54.8.4 (0BG0)), and that a modification is a sequence of normalized
blowups exactly when its restrictions to the local rings at its centres are (Stacks, Lemmas
54.6.4 (0BFY) and 54.6.5 (0BFZ)).

If `Y` and `S` are normal, so is `X`, whatever extension `q` is chosen
(`CategoryTheory.IsPullback.isNormalScheme_of_fromSpecStalk`): over `U` it is isomorphic to `S`,
and at a point over `s` its local ring is a local ring of `Y`. Indeed, the base change
`Y ⟶ X` of `Spec 𝒪_{S,s} ⟶ S` is flat and a preimmersion, so it induces isomorphisms of local
rings (`AlgebraicGeometry.Scheme.Hom.bijective_stalkMap_of_flat_of_isPreimmersion`).

## Proof

Present `Spec 𝒪_{S,s}` as the limit of the principal open neighbourhoods `Dᵢ` of `s` in an affine
open of `S` (`AlgebraicGeometry.IsAffineOpen.specStalkConeIsLimit`). Then `g` is the base change
of a finitely presented `p : Y₀ ⟶ Dᵢ` for some `i`
(`CategoryTheory.Limits.IsLimit.exists_isPullback_of_finitePresentation`), proper if `g` is
(`CategoryTheory.Limits.IsLimit.exists_isPullback_of_isProper`). The inverse image of
`U` in `Spec 𝒪_{S,s}` is the limit of the quasi-compact opens `Dⱼ ∩ U`, and the base change of
`p` to this limit is the restriction of `g`, an isomorphism. Isomorphisms of finitely presented
schemes descend to a finite stage (Stacks, Lemma 32.8.11 (081E),
`CategoryTheory.Limits.IsLimit.exists_isIso_pullbackMap`), so for some `j` the base change of `p`
to `Dⱼ` is an isomorphism over `Dⱼ ∩ U`. Gluing it with `U` along `Dⱼ ∩ U`
(`AlgebraicGeometry.Scheme.Hom.exists_isPullback_isIso_morphismRestrict`) gives `q`. Since `Dⱼ`
and `U` cover `S`, properties local on the target, stable under base change and holding for
identities, such as finite presentation and properness, pass from the base change of `p` to `q`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.exists_isPullback_fromSpecStalk`: a finitely presented morphism
  to `Spec 𝒪_{S,s}` which is an isomorphism over the inverse image of `U` is the base change of a
  finitely presented morphism to `S` which is an isomorphism over `U`.
* `AlgebraicGeometry.Scheme.Hom.exists_isProper_isPullback_fromSpecStalk`: the same for a proper
  morphism, with a proper extension.
* `AlgebraicGeometry.Scheme.Hom.exists_isModification_isPullback_fromSpecStalk`: the same for a
  modification, with an extension which is a modification.
* `CategoryTheory.IsPullback.isNormalScheme_of_fromSpecStalk`: an extension of a morphism from a
  normal scheme to a normal `S` has normal source.

## References

* [The Stacks Project, Lemma 32.21.1 (0B3X)](https://stacks.math.columbia.edu/tag/0B3X) and
  [Lemma 32.21.2 (0BFN)](https://stacks.math.columbia.edu/tag/0BFN).
* [The Stacks Project, Section 54.6](https://stacks.math.columbia.edu/tag/0AE1), modifying over
  local rings.
-/

public section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

variable {S : Scheme.{u}} {U : S.Opens} [QuasiCompact U.ι] {s : S} (hU : (U : Set S)ᶜ ⊆ {s})
  {Y : Scheme.{u}} (g : Y ⟶ Spec (S.presheaf.stalk s)) [IsIso (g ∣_ S.fromSpecStalk s ⁻¹ᵁ U)]

include hU in
/-- The construction at a stage: if `g` is the base change of a finitely presented `p` over a
principal open neighbourhood of `s` in an affine open, then `g` is the base change of a morphism
to `S` which is an isomorphism over `U` and has every property of `p` which is local on the target,
stable under base change and holds for identities. -/
private theorem exists_isPullback_fromSpecStalk_of_stage {A : S.Opens} (hA : IsAffineOpen A)
    (hs : s ∈ A) {i : (Finset (hA.primeIdealOf ⟨s, hs⟩).asIdeal.primeCompl)ᵒᵖ} {Y₀ : Scheme.{u}}
    (p : Y₀ ⟶ (hA.specStalkDiagram hs).obj i) [LocallyOfFinitePresentation p] [QuasiCompact p]
    (a : Y ⟶ Y₀) (h : IsPullback a g p ((hA.specStalkCone hs).π.app i)) :
    ∃ (X : Scheme.{u}) (q : X ⟶ S) (b : Y ⟶ X), IsPullback b g q (S.fromSpecStalk s) ∧
      IsIso (q ∣_ U) ∧ ∀ (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P]
        [P.ContainsIdentities] [P.IsStableUnderBaseChange], P p → P q := by
  have hc : IsLimit (hA.specStalkCone hs) := hA.specStalkConeIsLimit hs
  -- The part `W = Dᵢ ∩ U` of the stage over `U` is quasi-compact.
  let W := hA.specStalkDiagramι hs i ⁻¹ᵁ U
  have : QuasiCompact W.ι := MorphismProperty.of_isPullback (P := @QuasiCompact)
    (isPullback_morphismRestrict (hA.specStalkDiagramι hs i) U) ‹_›
  have : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace W.ι
  have : QuasiSeparatedSpace W := quasiSeparatedSpace_of_quasiSeparated W.ι
  have : QuasiCompact (p ∣_ W) := IsZariskiLocalAtTarget.restrict ‹_› W
  have : CompactSpace (p ⁻¹ᵁ W) := QuasiCompact.compactSpace_of_compactSpace (p ∣_ W)
  have : IsZariskiLocalAtTarget @LocallyOfFinitePresentation.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget @LocallyOfFinitePresentation
  have : LocallyOfFinitePresentation (p ∣_ W) := IsZariskiLocalAtTarget.restrict ‹_› W
  -- Over the limit, the restriction of `p` to `W` becomes the restriction of `g` over `U`.
  have : IsIso (g ∣_ ((hA.specStalkCone hs).π.app i ⁻¹ᵁ W)) := by
    -- `π ⁻¹ᵁ W` is `(π ≫ ι) ⁻¹ᵁ U` by definition of `W` and `Scheme.Hom.comp_preimage`, a `rfl`
    -- lemma that `rw` cannot apply under the dependent `morphismRestrict`.
    change IsIso (g ∣_ (((hA.specStalkCone hs).π.app i ≫ hA.specStalkDiagramι hs i) ⁻¹ᵁ U))
    rw [hA.specStalkCone_π_app_specStalkDiagramι hs i]
    infer_instance
  -- Stated with the identity of the cone point, as the descent lemma below expects.
  have : IsIso (pullback.map ((hA.specStalkCone hs).π.app i) ((p ⁻¹ᵁ W).ι ≫ p)
      ((hA.specStalkCone hs).π.app i) W.ι (𝟙 _) (p ∣_ W) (𝟙 _) (by simp) (by simp)) :=
    (h.isIso_morphismRestrict_iff_isIso_pullbackMap W).mp ‹_›
  -- Hence the restriction of `p` to `W` becomes an isomorphism at a finite stage `Dⱼ`.
  obtain ⟨j, t, hj⟩ := hc.exists_isIso_pullbackMap (p ∣_ W) (morphismRestrict_ι p W)
  let Dt := (hA.specStalkDiagram hs).map t
  let f := pullback.snd p Dt
  let J := Dt ≫ hA.specStalkDiagramι hs i
  have hJ : J = hA.specStalkDiagramι hs j := hA.specStalkDiagram_map_specStalkDiagramι hs t
  have : IsOpenImmersion J := hJ ▸ inferInstance
  have hfU : IsIso (f ∣_ J ⁻¹ᵁ U) :=
    ((IsPullback.of_hasPullback p Dt).isIso_morphismRestrict_iff_isIso_pullbackMap W).mpr hj
  -- Glue the stage `f` over `Dⱼ` with `U` along `Dⱼ ∩ U`.
  obtain ⟨X, ιX, q, _, hq, hqU, -⟩ := J.exists_isPullback_isIso_morphismRestrict U f
  have hcov : J.opensRange ⊔ U = ⊤ := by
    refine top_le_iff.mp fun x _ ↦ ?_
    by_cases hx : x ∈ U
    · exact Or.inr hx
    · obtain ⟨y, hy⟩ := hA.mem_opensRange_specStalkDiagramι hs j
      exact Or.inl ⟨y, by rw [hJ, hy, hU hx]⟩
  have hπ : (hA.specStalkCone hs).π.app j ≫ J = S.fromSpecStalk s := by
    rw [hJ]
    exact hA.specStalkCone_π_app_specStalkDiagramι hs j
  have hj' : IsPullback _ g f ((hA.specStalkCone hs).π.app j) :=
    (show IsPullback a g p ((hA.specStalkCone hs).π.app j ≫ Dt) by
      rwa [(hA.specStalkCone hs).w t]).of_right' (IsPullback.of_hasPullback p Dt)
  refine ⟨X, q, _, hπ ▸ hj'.paste_horiz hq.flip, hqU, fun P _ _ _ hp ↦ ?_⟩
  exact IsZariskiLocalAtTarget.of_isPullback_of_isIso_morphismRestrict hq hqU hcov
    (MorphismProperty.pullback_snd p Dt hp)

variable [LocallyOfFinitePresentation g]

include hU in
/-- **Extending a morphism from a local ring of the base** (Stacks, Lemma 32.21.1 (0B3X)). Let `U`
be an open of `S` containing every point other than `s`, with quasi-compact inclusion, for
instance `U = S ∖ {s}` for a closed point `s` of a locally Noetherian scheme. A finitely presented
morphism `g : Y ⟶ Spec 𝒪_{S,s}` which is an isomorphism over the inverse image of `U` is the base
change of a finitely presented morphism `q : X ⟶ S` which is an isomorphism over `U`. -/
@[stacks 0B3X "essential surjectivity"]
theorem Scheme.Hom.exists_isPullback_fromSpecStalk [QuasiCompact g] [QuasiSeparated g] :
    ∃ (X : Scheme.{u}) (q : X ⟶ S) (b : Y ⟶ X), LocallyOfFinitePresentation q ∧
      QuasiCompact q ∧ QuasiSeparated q ∧ IsIso (q ∣_ U) ∧
      IsPullback b g q (S.fromSpecStalk s) := by
  obtain ⟨A, hA, hs, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp S.isBasis_affineOpens
    (U := ⊤) (x := s) trivial
  obtain ⟨i, -, Y₀, p, _, _, _, a, h⟩ :=
    (hA.specStalkConeIsLimit hs).exists_isPullback_of_finitePresentation (Opposite.op ∅) g
  obtain ⟨X, q, b, hq, hqU, hP⟩ := exists_isPullback_fromSpecStalk_of_stage hU g hA hs p a h
  have : IsZariskiLocalAtTarget @LocallyOfFinitePresentation.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget @LocallyOfFinitePresentation
  have : MorphismProperty.ContainsIdentities @LocallyOfFinitePresentation.{u} :=
    MorphismProperty.IsMultiplicative.toContainsIdentities
  have : MorphismProperty.ContainsIdentities @QuasiCompact.{u} :=
    MorphismProperty.IsMultiplicative.toContainsIdentities
  have : MorphismProperty.ContainsIdentities @QuasiSeparated.{u} :=
    MorphismProperty.IsMultiplicative.toContainsIdentities
  exact ⟨X, q, b, hP _ ‹_›, hP _ ‹_›, hP _ ‹_›, hqU, hq⟩

include hU in
/-- **Extending a proper morphism from a local ring of the base** (Stacks, Lemmas 32.21.1 (0B3X)
and 32.21.2 (0BFN)). Under the hypotheses of
`AlgebraicGeometry.Scheme.Hom.exists_isPullback_fromSpecStalk`, if `g` is moreover proper, then it
is the base change of a proper, finitely presented morphism `q : X ⟶ S` which is an isomorphism
over `U`. -/
@[stacks 0BFN "existence of a proper extension"]
theorem Scheme.Hom.exists_isProper_isPullback_fromSpecStalk [IsProper g] :
    ∃ (X : Scheme.{u}) (q : X ⟶ S) (b : Y ⟶ X), IsProper q ∧ LocallyOfFinitePresentation q ∧
      IsIso (q ∣_ U) ∧ IsPullback b g q (S.fromSpecStalk s) := by
  obtain ⟨A, hA, hs, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp S.isBasis_affineOpens
    (U := ⊤) (x := s) trivial
  obtain ⟨i, Y₀, p, _, _, a, h⟩ :=
    (hA.specStalkConeIsLimit hs).exists_isPullback_of_isProper (Opposite.op ∅) g
  obtain ⟨X, q, b, hq, hqU, hP⟩ := exists_isPullback_fromSpecStalk_of_stage hU g hA hs p a h
  have : MorphismProperty.ContainsIdentities @IsProper :=
    MorphismProperty.IsMultiplicative.toContainsIdentities
  have : IsZariskiLocalAtTarget @LocallyOfFinitePresentation.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget @LocallyOfFinitePresentation
  have : MorphismProperty.ContainsIdentities @LocallyOfFinitePresentation.{u} :=
    MorphismProperty.IsMultiplicative.toContainsIdentities
  exact ⟨X, q, b, hP @IsProper ‹_›, hP _ inferInstance, hqU, hq⟩

include hU in
/-- **Extending a modification from a local ring of the base.** Under the hypotheses of
`AlgebraicGeometry.Scheme.Hom.exists_isPullback_fromSpecStalk`, if `g` is a modification, then it
is the base change of a finitely presented modification `q : X ⟶ S` which is an isomorphism over
`U`. The open `U` is not assumed dense. -/
theorem Scheme.Hom.exists_isModification_isPullback_fromSpecStalk
    [TauCeti.AlgebraicGeometry.IsModification g] :
    ∃ (X : Scheme.{u}) (q : X ⟶ S) (b : Y ⟶ X), TauCeti.AlgebraicGeometry.IsModification q ∧
      LocallyOfFinitePresentation q ∧ IsIso (q ∣_ U) ∧ IsPullback b g q (S.fromSpecStalk s) := by
  -- If `U` is not dense, then `s` is an isolated point, `g` is an isomorphism and we take
  -- `q = 𝟙 S`.
  by_cases hUd : Dense (U : Set S)
  swap
  · -- The point `s` has no proper generization, as such a point would lie in `U`.
    have hs (y : S) (hy : y ⤳ s) : y = s := by
      by_contra hys
      have hyU : y ∈ U := by_contra fun h ↦ hys (hU h)
      refine hUd (dense_iff_closure_eq.mpr (Set.eq_univ_of_forall fun x ↦ ?_))
      by_cases hx : x ∈ U
      · exact subset_closure hx
      · exact (hU hx : x = s) ▸ hy.mem_closed isClosed_closure (subset_closure hyU)
    -- So `Spec 𝒪_{S,s}` is a point, and the modification `g` is an isomorphism over all of it.
    have : IsIso g := by
      have : Nonempty (Spec (S.presheaf.stalk s)) := ⟨IsLocalRing.closedPoint _⟩
      have hgen (z : Spec (S.presheaf.stalk s)) : S.fromSpecStalk s z = s :=
        hs _ (Scheme.range_fromSpecStalk.subset (Set.mem_range_self z))
      obtain ⟨v, hv⟩ := (TauCeti.AlgebraicGeometry.IsModification.dense_isoLocus g).nonempty
      exact g.isoLocus_eq_top_iff.mp (top_le_iff.mp fun x _ ↦
        (S.fromSpecStalk s).isEmbedding.injective ((hgen x).trans (hgen v).symm) ▸ hv)
    exact ⟨S, 𝟙 S, g ≫ S.fromSpecStalk s, inferInstance, inferInstance, inferInstance,
      IsPullback.of_vert_isIso ⟨by simp⟩⟩
  obtain ⟨X, q, b, _, hfp, hqU, hq⟩ := g.exists_isProper_isPullback_fromSpecStalk hU
  have hgV := TauCeti.AlgebraicGeometry.IsModification.dense_preimage ‹_›
    ((S.fromSpecStalk s).dense_preimage_of_flat hUd)
  -- Every point of `X` outside the inverse image of `U` lies over `s`, so comes from `Y`, where
  -- the inverse image of `U` is dense.
  have hqV : Dense (q ⁻¹ᵁ U : Set X) := by
    refine dense_iff_closure_eq.mpr (Set.eq_univ_of_forall fun x ↦ ?_)
    by_cases hx : q x ∈ U
    · exact subset_closure hx
    obtain ⟨z, rfl⟩ : x ∈ Set.range b := by
      rw [Scheme.Pullback.range_fst_of_isPullback hq, Set.mem_preimage]
      exact ⟨IsLocalRing.closedPoint _, Scheme.fromSpecStalk_closedPoint.trans (hU hx).symm⟩
    refine map_mem_closure b.continuous (hgV.closure_eq ▸ Set.mem_univ z) fun y hy ↦ ?_
    rw [SetLike.mem_coe, Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply, hq.w,
      Scheme.Hom.comp_apply]
    exact hy
  exact ⟨X, q, b, ⟨⟨U, hUd, hqV, hqU⟩⟩, hfp, hqU, hq⟩

end AlgebraicGeometry

namespace AlgebraicGeometry

/-- **A flat preimmersion induces isomorphisms of local rings.** The stalk maps of a flat
preimmersion are surjective, and injective since a flat local homomorphism of local rings is
faithfully flat. -/
theorem Scheme.Hom.bijective_stalkMap_of_flat_of_isPreimmersion {X Y : Scheme.{u}} (b : Y ⟶ X)
    [Flat b] [IsPreimmersion b] (y : Y) : Function.Bijective (b.stalkMap y) := by
  refine ⟨?_, b.stalkMap_surjective y⟩
  algebraize [(b.stalkMap y).hom]
  have : Module.FaithfullyFlat (X.presheaf.stalk (b y)) (Y.presheaf.stalk y) :=
    @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _
      (Flat.stalkMap b y) (b.toLRSHom.prop y)
  exact ‹RingHom.FaithfullyFlat _›.injective

/-- **Extensions of morphisms between normal schemes are normal.** Let `U` be an open of `S`
containing every point other than `s`, and `q : X ⟶ S` an isomorphism over `U` whose base change
along `Spec 𝒪_{S,s} ⟶ S` is a morphism from a normal scheme `Y`. If `S` is normal, then so is `X`:
over `U` it is isomorphic to `S`, and its local rings at the points over `s` are local rings of
`Y`. -/
theorem _root_.CategoryTheory.IsPullback.isNormalScheme_of_fromSpecStalk {S X Y : Scheme.{u}}
    {s : S} {U : S.Opens} (hU : (U : Set S)ᶜ ⊆ {s}) {q : X ⟶ S} [IsIso (q ∣_ U)] {b : Y ⟶ X}
    {h : Y ⟶ Spec (S.presheaf.stalk s)} (H : IsPullback b h q (S.fromSpecStalk s))
    [TauCeti.AlgebraicGeometry.IsNormalScheme S] [TauCeti.AlgebraicGeometry.IsNormalScheme Y] :
    TauCeti.AlgebraicGeometry.IsNormalScheme X := by
  refine TauCeti.AlgebraicGeometry.isNormalScheme_iff_forall_stalk.mpr fun x ↦ ?_
  by_cases hx : q x ∈ U
  · have : TauCeti.AlgebraicGeometry.IsNormalScheme (q ⁻¹ᵁ U) := .of_isOpenImmersion (q ∣_ U)
    exact ((q ⁻¹ᵁ U).ι.isDomain_and_isIntegrallyClosed_stalk_iff_of_isOpenImmersion
      ⟨x, hx⟩).mpr (TauCeti.AlgebraicGeometry.isNormalScheme_iff_forall_stalk.mp this _)
  -- A point over `s` comes from `Y`, whose local rings are those of `X`.
  obtain ⟨y, rfl⟩ : x ∈ Set.range b := by
    rw [Scheme.Pullback.range_fst_of_isPullback H, Set.mem_preimage]
    exact ⟨IsLocalRing.closedPoint _, Scheme.fromSpecStalk_closedPoint.trans (hU hx).symm⟩
  have : IsPreimmersion b := MorphismProperty.of_isPullback H.flip inferInstance
  have : Flat b := MorphismProperty.of_isPullback H.flip inferInstance
  let e := RingEquiv.ofBijective (b.stalkMap y).hom
    (b.bijective_stalkMap_of_flat_of_isPreimmersion y)
  exact ⟨e.toMulEquiv.isDomain _, .of_equiv e.symm⟩

end AlgebraicGeometry
