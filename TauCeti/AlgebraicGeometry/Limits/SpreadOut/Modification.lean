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
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Section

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
Lemma 32.21.2 (0BFN). If `S` is irreducible, `U` is nonempty and `g` is a modification, then `q`
is a modification (`AlgebraicGeometry.Scheme.Hom.exists_isModification_isPullback_fromSpecStalk`).

These statements turn a modification of the local ring at a closed point of a surface into a
modification of the surface which changes nothing away from that point. Lipman's resolution of
two-dimensional schemes uses this to pass between modifications of a normal surface and of its
local rings: that rationality of a singularity passes to the local rings of its normal
modifications (Stacks, Lemma 54.8.4 (0BG0)), and that a modification is a sequence of normalized
blowups exactly when its restrictions to the local rings at its centres are (Stacks, Lemmas
54.6.4 (0BFY) and 54.6.5 (0BFZ)).

## Proof

Present `Spec 𝒪_{S,s}` as the limit of the principal open neighbourhoods `Dᵢ` of `s` in an affine
open of `S` (`AlgebraicGeometry.IsAffineOpen.specStalkConeIsLimit`). Then `g` is the base change
of a finitely presented `p : Y₀ ⟶ Dᵢ` for some `i`
(`CategoryTheory.Limits.IsLimit.exists_isPullback_of_finitePresentation`). The inverse image of
`U` in `Spec 𝒪_{S,s}` is the limit of the quasi-compact opens `Dⱼ ∩ U`, and the base change of
`p` to this limit is the restriction of `g`, an isomorphism. Isomorphisms of finitely presented
schemes descend to a finite stage (Stacks, Lemma 32.8.11 (081E),
`CategoryTheory.Limits.IsLimit.exists_isIso_pullbackMap`), so for some `j` the base change of `p`
to `Dⱼ` is an isomorphism over `Dⱼ ∩ U`. Gluing it with `U` along `Dⱼ ∩ U`
(`AlgebraicGeometry.Scheme.Hom.exists_isPullback_isIso_morphismRestrict`) gives `q`. Since `Dⱼ`
and `U` cover `S`, properties local on the target, such as finite presentation and properness,
pass from the base change of `p` to `q`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.exists_isPullback_fromSpecStalk`: a finitely presented morphism
  to `Spec 𝒪_{S,s}` which is an isomorphism over the inverse image of `U` is the base change of a
  finitely presented morphism to `S` which is an isomorphism over `U`.
* `AlgebraicGeometry.Scheme.Hom.exists_isProper_isPullback_fromSpecStalk`: the same for a proper
  morphism, with a proper extension.
* `AlgebraicGeometry.Scheme.Hom.exists_isModification_isPullback_fromSpecStalk`: over an
  irreducible base, the same for a modification, with an extension which is a modification.
* `CategoryTheory.IsPullback.isIso_morphismRestrict_iff_isIso_pullbackMap`: a base change is an
  isomorphism over the inverse image of an open exactly when the base change of the restriction
  to that open is an isomorphism.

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

/-- **Isomorphisms over an open along a base change.** Let `g : Y ⟶ T` be the base change of
`p : Y₀ ⟶ B` along `t : T ⟶ B`, and let `W` be an open of `B`. Then `g` is an isomorphism over
`t⁻¹ W` exactly when the base change along `t` of the restriction `p ∣_ W : p⁻¹ W ⟶ W` is an
isomorphism. This is the form in which isomorphisms over an open descend along limits
(`CategoryTheory.Limits.IsLimit.exists_isIso_pullbackMap`). -/
theorem _root_.CategoryTheory.IsPullback.isIso_morphismRestrict_iff_isIso_pullbackMap
    {Y Y₀ T B : Scheme.{u}} {a : Y ⟶ Y₀} {g : Y ⟶ T} {p : Y₀ ⟶ B} {t : T ⟶ B}
    (h : IsPullback a g p t) (W : B.Opens) :
    IsIso (g ∣_ t ⁻¹ᵁ W) ↔
      IsIso (pullback.map t ((p ⁻¹ᵁ W).ι ≫ p) t W.ι (𝟙 _) (p ∣_ W) (𝟙 _) (by simp) (by simp)) := by
  -- Both are base changes of `p ∣_ W`: the first along `t ∣_ W : t⁻¹ W ⟶ W`, the second along
  -- `T ×_B W ⟶ W`, and the two bases are isomorphic over `W`.
  have h₁ := h.restrictTarget (le_refl (t ⁻¹ᵁ W))
  rw [Scheme.Hom.resLE_eq_morphismRestrict] at h₁
  have h₂ := (isPullback_mapSnd_snd (p ∣_ W) W.ι (morphismRestrict_ι p W) t).flip
  rw [pullback.mapSnd_def] at h₂
  let e : pullback t W.ι ⟶ t ⁻¹ᵁ W :=
    IsOpenImmersion.lift (t ⁻¹ᵁ W).ι (pullback.fst _ _) (by
      rintro _ ⟨z, rfl⟩
      rw [Scheme.Opens.range_ι, SetLike.mem_coe, Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply,
        pullback.condition, Scheme.Hom.comp_apply]
      exact (pullback.snd t W.ι z).property)
  have hl : e ≫ (t ⁻¹ᵁ W).ι = pullback.fst t W.ι := IsOpenImmersion.lift_fac _ _ _
  have he : e ≫ t ∣_ W = pullback.snd t W.ι := by
    rw [← cancel_mono W.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, hl,
      pullback.condition]
  let e' : (t ⁻¹ᵁ W).toScheme ⟶ pullback t W.ι :=
    pullback.lift (t ⁻¹ᵁ W).ι (t ∣_ W) (morphismRestrict_ι t W).symm
  have he' : e' ≫ pullback.snd t W.ι = t ∣_ W := pullback.lift_snd _ _ _
  constructor
  · intro
    rw [← he] at h₂
    exact (h₂.of_right' h₁).isIso_snd_of_isIso
  · intro
    rw [← he'] at h₁
    exact (h₁.of_right' h₂).isIso_snd_of_isIso

variable {S : Scheme.{u}} {U : S.Opens} [QuasiCompact U.ι] {s : S} (hU : (U : Set S)ᶜ ⊆ {s})
  {Y : Scheme.{u}} (g : Y ⟶ Spec (S.presheaf.stalk s)) [IsIso (g ∣_ S.fromSpecStalk s ⁻¹ᵁ U)]

include hU in
/-- The construction at a stage: if `g` is the base change of a finitely presented `p` over a
principal open neighbourhood of `s` in an affine open, then `g` is the base change of a morphism
to `S` which is an isomorphism over `U` and has every property local on the target and stable
under base change which `p` has. -/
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
  have hc := hA.specStalkConeIsLimit hs
  obtain ⟨i, -, Y₀, p, _, _, _, a, h⟩ :=
    hc.exists_isPullback_of_finitePresentation (Opposite.op ∅) g
  -- Properness of `g` descends to a later stage.
  have : IsProper (pullback.snd p ((hA.specStalkCone hs).π.app i)) := by
    rw [← h.isoPullback_inv_snd]
    infer_instance
  obtain ⟨j, t, _⟩ := hc.exists_isProper_pullback_snd p
  have hj : IsPullback _ g (pullback.snd p ((hA.specStalkDiagram hs).map t))
      ((hA.specStalkCone hs).π.app j) :=
    (show IsPullback a g p ((hA.specStalkCone hs).π.app j ≫ (hA.specStalkDiagram hs).map t) by
      rwa [(hA.specStalkCone hs).w t]).of_right' (IsPullback.of_hasPullback _ _)
  obtain ⟨X, q, b, hq, hqU, hP⟩ := exists_isPullback_fromSpecStalk_of_stage hU g hA hs _ _ hj
  have : MorphismProperty.ContainsIdentities @IsProper :=
    MorphismProperty.IsMultiplicative.toContainsIdentities
  have : IsZariskiLocalAtTarget @LocallyOfFinitePresentation.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget @LocallyOfFinitePresentation
  have : MorphismProperty.ContainsIdentities @LocallyOfFinitePresentation.{u} :=
    MorphismProperty.IsMultiplicative.toContainsIdentities
  exact ⟨X, q, b, hP @IsProper ‹_›, hP _ inferInstance, hqU, hq⟩

include hU in
/-- **Extending a modification from a local ring of the base.** Under the hypotheses of
`AlgebraicGeometry.Scheme.Hom.exists_isPullback_fromSpecStalk`, let `S` be irreducible and `U`
nonempty. If `g` is a modification, then it is the base change of a finitely presented
modification `q : X ⟶ S` which is an isomorphism over `U`. -/
theorem Scheme.Hom.exists_isModification_isPullback_fromSpecStalk [IrreducibleSpace S]
    (hU₀ : (U : Set S).Nonempty) [TauCeti.AlgebraicGeometry.IsModification g] :
    ∃ (X : Scheme.{u}) (q : X ⟶ S) (b : Y ⟶ X), TauCeti.AlgebraicGeometry.IsModification q ∧
      LocallyOfFinitePresentation q ∧ IsIso (q ∣_ U) ∧ IsPullback b g q (S.fromSpecStalk s) := by
  obtain ⟨X, q, b, _, hfp, hqU, hq⟩ := g.exists_isProper_isPullback_fromSpecStalk hU
  -- The inverse image `V` of `U` contains the point of `Spec 𝒪_{S,s}` over the generic point of
  -- `S`, which specializes to every point, so `V` is dense.
  obtain ⟨v, hv⟩ : genericPoint S ∈ Set.range (S.fromSpecStalk s) := by
    rw [range_fromSpecStalk]
    exact genericPoint_specializes s
  have hvU : v ∈ S.fromSpecStalk s ⁻¹ᵁ U := by
    obtain ⟨u, hu⟩ := hU₀
    rw [Scheme.Hom.mem_preimage, hv]
    exact (genericPoint_specializes u).mem_open U.isOpen hu
  have hV : Dense (S.fromSpecStalk s ⁻¹ᵁ U : Set (Spec (S.presheaf.stalk s))) := by
    refine dense_iff_closure_eq.mpr (Set.eq_univ_of_forall fun w ↦ ?_)
    have hvw : v ⤳ w := (S.fromSpecStalk s).isEmbedding.isInducing.specializes_iff.mp
      (hv ▸ genericPoint_specializes _)
    exact closure_mono (Set.singleton_subset_iff.mpr hvU) (specializes_iff_mem_closure.mp hvw)
  have hgV := TauCeti.AlgebraicGeometry.IsModification.dense_preimage ‹_› hV
  -- Every point of `X` outside the inverse image of `U` lies over `s`, so comes from `Y`, where
  -- the inverse image of `U` is dense.
  have hqV : Dense (q ⁻¹ᵁ U : Set X) := by
    refine dense_iff_closure_eq.mpr (Set.eq_univ_of_forall fun x ↦ ?_)
    by_cases hx : q x ∈ U
    · exact subset_closure hx
    obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := q)
      (g := S.fromSpecStalk s) x (IsLocalRing.closedPoint (S.presheaf.stalk s))
      ((hU hx).trans Scheme.fromSpecStalk_closedPoint.symm)
    have hbz : b (hq.isoPullback.inv z) = x := by
      rw [← Scheme.Hom.comp_apply, hq.isoPullback_inv_fst, hz]
    rw [← hbz]
    refine map_mem_closure b.continuous (hgV.closure_eq ▸ Set.mem_univ _) fun y hy ↦ ?_
    rw [SetLike.mem_coe, Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply, hq.w,
      Scheme.Hom.comp_apply]
    exact hy
  exact ⟨X, q, b, ⟨⟨U, U.isOpen.dense hU₀, hqV, hqU⟩⟩, hfp, hqU, hq⟩

end AlgebraicGeometry
