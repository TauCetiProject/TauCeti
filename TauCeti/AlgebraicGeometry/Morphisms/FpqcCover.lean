/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Sites.EffectiveEpimorphic
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Scheme.Basic

/-!
# Fpqc covers by a single morphism

A morphism of schemes `f : X ⟶ Y` is an *fpqc cover* (`TauCeti.AlgebraicGeometry.IsFpqcCover`) if it
is flat and surjective, and every affine open of `Y` is the image of a quasi-compact open of `X`:
that is, `{f}` is an fpqc covering of `Y` in the sense of the Stacks Project. There are two main
sources: surjective flat morphisms which are quasi-compact, and those which are universally open,
for instance because they are locally of finite presentation. The second kind need not be
quasi-compact, and Mathlib's descent results are stated separately for quasi-compact morphisms and
for morphisms locally of finite presentation. This class allows descent arguments to treat them
together.

## Main results

* `TauCeti.AlgebraicGeometry.isFpqcCover_iff_singleton_mem_fpqcPrecoverage`: fpqc covers are the
  morphisms which by themselves are coverings for Mathlib's fpqc precoverage.
* `TauCeti.AlgebraicGeometry.IsFpqcCover.of_quasiCompact` and
  `TauCeti.AlgebraicGeometry.IsFpqcCover.of_universallyOpen`: the two sources of fpqc covers.
* `TauCeti.AlgebraicGeometry.IsFpqcCover.sigmaDesc`: the coproduct of the members of an open cover
  is an fpqc cover.
* `TauCeti.AlgebraicGeometry.IsFpqcCover.isStableUnderBaseChange`: fpqc covers are stable under base
  change.
* `TauCeti.AlgebraicGeometry.IsFpqcCover.effectiveEpi`: fpqc covers are effective epimorphisms.
* `TauCeti.AlgebraicGeometry.effectiveEpiFamily_of_flat` and
  `TauCeti.AlgebraicGeometry.effectiveEpiFamily_of_isPullback_of_flat`: a finite, jointly surjective
  family of flat quasi-compact morphisms is an effective epimorphic family, and so are its base
  changes.
* `TauCeti.AlgebraicGeometry.IsFpqcCover.isQuotientMap`: fpqc covers are topological quotient maps.
* `TauCeti.AlgebraicGeometry.IsFpqcCover.descendsAlong`: a property of morphisms which is local on
  the target and descends along surjective, flat, quasi-compact morphisms descends along fpqc
  covers.
* `TauCeti.AlgebraicGeometry.IsFpqcCover.exists_opens_quasiCompact`: an fpqc cover of an affine
  scheme restricts to a surjective, flat, quasi-compact morphism on an open subscheme.

## References

* [Stacks Project, Definition 34.9.1](https://stacks.math.columbia.edu/tag/022B)
* [Stacks Project, Lemma 34.9.7](https://stacks.math.columbia.edu/tag/022C)
-/

public section

open CategoryTheory Limits MorphismProperty TopologicalSpace AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

variable {X Y Z : Scheme.{u}}

/-- A morphism of schemes `f : X ⟶ Y` is an *fpqc cover* if it is flat and surjective, and every
affine open of `Y` is the image of a quasi-compact open of `X`. The last condition holds if `f` is
quasi-compact or open. -/
@[mk_iff]
class IsFpqcCover (f : X ⟶ Y) : Prop where
  /-- An fpqc cover is flat. -/
  flat : Flat f
  /-- An fpqc cover is surjective. -/
  surjective : Surjective f
  /-- The affine opens of the target of an fpqc cover are images of quasi-compact opens. -/
  quasiCompactCover : QuasiCompactCover (PreZeroHypercover.singleton.{0} f)

namespace IsFpqcCover

attribute [instance 100] flat surjective

/-- A surjective, flat and quasi-compact morphism is an fpqc cover. -/
instance (priority := low) of_quasiCompact (f : X ⟶ Y) [Surjective f] [Flat f] [QuasiCompact f] :
    IsFpqcCover f :=
  ⟨‹_›, ‹_›, inferInstance⟩

/-- A surjective, flat and universally open morphism is an fpqc cover. This applies to surjective
flat morphisms locally of finite presentation, by `AlgebraicGeometry.UniversallyOpen.of_flat`. -/
instance (priority := low) of_universallyOpen (f : X ⟶ Y) [Surjective f] [Flat f]
    [UniversallyOpen f] : IsFpqcCover f :=
  ⟨‹_›, ‹_›, .of_isOpenMap (𝒰 := f.cover (P := ⊤) trivial) fun _ ↦ f.isOpenMap⟩

/-- The morphism from the coproduct of the members of an open cover is an fpqc cover. -/
instance sigmaDesc (𝒰 : X.OpenCover) [Small.{u} 𝒰.I₀] : IsFpqcCover (Sigma.desc 𝒰.f) := by
  have : Surjective (Sigma.desc 𝒰.f) := .sigmaDesc_of_union_range_eq_univ 𝒰.iUnion_range
  infer_instance

/-- A morphism is an fpqc cover if and only if it is, by itself, a covering for Mathlib's fpqc
precoverage. -/
theorem _root_.TauCeti.AlgebraicGeometry.isFpqcCover_iff_singleton_mem_fpqcPrecoverage (f : X ⟶ Y) :
    IsFpqcCover f ↔ Presieve.singleton f ∈ Scheme.fpqcPrecoverage Y := by
  have hqc : Presieve.singleton f ∈ Scheme.qcPrecoverage Y ↔
      QuasiCompactCover (PreZeroHypercover.singleton.{0} f) := by
    rw [← PreZeroHypercover.presieve₀_singleton, Scheme.presieve₀_mem_qcPrecoverage_iff]
  constructor
  · intro h
    exact ⟨hqc.mpr h.quasiCompactCover,
      (Scheme.singleton_mem_precoverage_iff _ f).mpr ⟨f.surjective, h.flat⟩⟩
  · rintro ⟨h₁, h₂⟩
    obtain ⟨hs, hf⟩ := (Scheme.singleton_mem_precoverage_iff _ f).mp h₂
    exact ⟨hf, ⟨hs⟩, hqc.mp h₁⟩

/-- Fpqc covers are effective epimorphisms. -/
instance effectiveEpi (f : X ⟶ Y) [IsFpqcCover f] : EffectiveEpi f := by
  rw [← Sieve.effectiveEpimorphic_singleton,
    Presieve.EffectiveEpimorphic.iff_forall_isSheafFor_yoneda]
  exact fun Z ↦ (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _).isSheafFor _
    (Precoverage.generate_mem_toGrothendieck
      ((isFpqcCover_iff_singleton_mem_fpqcPrecoverage f).mp ‹_›))

/-- Every quasi-compact open of the target of an fpqc cover is the image of a quasi-compact open. -/
theorem exists_isCompact_image_eq (f : X ⟶ Y) [IsFpqcCover f] {U : Y.Opens}
    (hU : IsCompact (U : Set Y)) : ∃ V : X.Opens, IsCompact (V : Set X) ∧ f '' V = U := by
  have := quasiCompactCover (f := f)
  obtain ⟨n, a, V, hV, h⟩ := QuasiCompactCover.exists_isAffineOpen_of_isCompact (.singleton f) hU
  let W (i : Fin n) : X.Opens := V i
  refine ⟨⨆ i, W i, ?_, ?_⟩
  · rw [Opens.coe_iSup]
    exact isCompact_iUnion fun i ↦ (hV i).isCompact
  · rw [Opens.coe_iSup, Set.image_iUnion]
    exact h

/-- An fpqc cover of an affine scheme restricts to a surjective, flat, quasi-compact morphism on
some open subscheme of its source. -/
theorem exists_opens_quasiCompact (f : X ⟶ Y) [IsAffine Y] [IsFpqcCover f] :
    ∃ V : X.Opens, Surjective (V.ι ≫ f) ∧ Flat (V.ι ≫ f) ∧ QuasiCompact (V.ι ≫ f) := by
  obtain ⟨V, hV, h⟩ := exists_isCompact_image_eq f (U := ⊤) isCompact_univ
  have := isCompact_iff_compactSpace.mp hV
  refine ⟨V, ⟨fun y ↦ ?_⟩, inferInstance, (quasiCompact_iff_compactSpace _).mpr this⟩
  obtain ⟨x, hx, rfl⟩ := h.ge (Set.mem_univ y)
  exact ⟨⟨x, hx⟩, rfl⟩

/-- Fpqc covers are stable under base change. -/
instance isStableUnderBaseChange : IsStableUnderBaseChange @IsFpqcCover.{u} where
  of_isPullback {X Y Y' S f g f' g'} h hg := by
    have := hg.quasiCompactCover
    refine ⟨MorphismProperty.of_isPullback h hg.flat,
      MorphismProperty.of_isPullback h hg.surjective, ?_⟩
    exact .of_hom (𝒱 := (PreZeroHypercover.singleton g).pullback₁ f)
      ⟨fun _ ↦ ⟨⟩, fun _ ↦ h.flip.isoPullback.inv, fun _ ↦ h.flip.isoPullback_inv_fst⟩

/-- The base change of an fpqc cover, as a first projection, is an fpqc cover. -/
instance pullback_fst (f : X ⟶ Z) (g : Y ⟶ Z) [IsFpqcCover g] : IsFpqcCover (pullback.fst f g) :=
  isStableUnderBaseChange.of_isPullback (.flip <| .of_hasPullback f g) ‹_›

/-- The base change of an fpqc cover, as a second projection, is an fpqc cover. -/
instance pullback_snd (f : X ⟶ Z) (g : Y ⟶ Z) [IsFpqcCover f] : IsFpqcCover (pullback.snd f g) :=
  isStableUnderBaseChange.of_isPullback (.of_hasPullback f g) ‹_›

/-- Fpqc covers are topological quotient maps. -/
theorem isQuotientMap (f : X ⟶ Y) [IsFpqcCover f] : Topology.IsQuotientMap f := by
  refine ⟨.of_isOpen_preimage_iff_isOpen fun s ↦
    ⟨fun hs ↦ ?_, fun hs ↦ hs.preimage f.continuous⟩, f.surjective⟩
  -- Over an affine open of `Y`, compose with a surjective, flat, quasi-compact restriction.
  rw [Y.affineCover.isOpenCover_opensRange.isOpen_iff_inter]
  intro i
  let g := pullback.fst (Y.affineCover.f i) f
  obtain ⟨V, _, _, _⟩ := exists_opens_quasiCompact g
  rw [Scheme.Hom.coe_opensRange, ← Set.image_preimage_eq_inter_range]
  refine (Y.affineCover.f i).isOpenEmbedding.isOpenMap _ ?_
  -- The preimage of `s` in `V` through `g` is its preimage through `f`, by `pullback.condition`.
  have hV : (V.ι ≫ g) ⁻¹' (Y.affineCover.f i ⁻¹' s) = (V.ι ≫ pullback.snd _ f) ⁻¹' (f ⁻¹' s) :=
    Scheme.Hom.preimage_preimage_eq_of_comp_eq (by simp [g, pullback.condition]) s
  rw [← (Flat.isQuotientMap_of_surjective (V.ι ≫ g)).isOpen_preimage, hV]
  exact hs.preimage (Scheme.Hom.continuous _)

/-- A property of morphisms which is local on the target and descends along surjective, flat,
quasi-compact morphisms descends along fpqc covers. -/
instance descendsAlong (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P]
    [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)] : P.DescendsAlong @IsFpqcCover := by
  refine IsZariskiLocalAtTarget.descendsAlong _ _ fun {R X Y} f g hf H ↦ ?_
  obtain ⟨V, h₁, h₂, h₃⟩ := exists_opens_quasiCompact f
  exact of_isPullback_of_descendsAlong (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    (.paste_vert (.of_hasPullback V.ι _) (.of_hasPullback f g)) ⟨⟨h₁, h₂⟩, h₃⟩
    (IsZariskiLocalAtTarget.of_isPullback (.flip <| .of_hasPullback _ _) H)

end IsFpqcCover

/-- **Descent along a finite flat family.** A finite, jointly surjective family of flat
quasi-compact morphisms is an effective epimorphic family: morphisms on its members which agree
wherever two members meet descend uniquely to the target. -/
theorem effectiveEpiFamily_of_flat {ι : Type*} [Finite ι] {S : Scheme.{u}} {Z : ι → Scheme.{u}}
    (f : ∀ i, Z i ⟶ S) [∀ i, Flat (f i)] [∀ i, QuasiCompact (f i)] (hf : ∀ s, ∃ i z, f i z = s) :
    EffectiveEpiFamily Z f := by
  let P : MorphismProperty Scheme.{u} := @Flat
  let 𝒰 : S.Cover (Scheme.precoverage P) :=
    { I₀ := ι
      X := Z
      f := f
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        exact ⟨hf, fun i ↦ (inferInstance : Flat (f i))⟩ }
  have : Finite 𝒰.I₀ := ‹_›
  have hq (i) : QuasiCompact (𝒰.f i) := inferInstanceAs (QuasiCompact (f i))
  rw [← Sieve.effectiveEpimorphic_family,
    Presieve.EffectiveEpimorphic.iff_forall_isSheafFor_yoneda]
  exact fun T ↦ (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _).isSheafFor _
    (Precoverage.generate_mem_toGrothendieck (J := Scheme.fpqcPrecoverage)
      ⟨Scheme.presieve₀_mem_qcPrecoverage_iff.mpr (.of_finite (𝒰 := 𝒰)), 𝒰.mem₀⟩)

/-- Every base change of a finite, jointly surjective family of flat quasi-compact morphisms is an
effective epimorphic family. -/
theorem effectiveEpiFamily_of_isPullback_of_flat {ι : Type*} [Finite ι] {S W : Scheme.{u}}
    {Z Z' : ι → Scheme.{u}} {f : ∀ i, Z i ⟶ S} [∀ i, Flat (f i)] [∀ i, QuasiCompact (f i)]
    (hf : ∀ s, ∃ i z, f i z = s) {w : W ⟶ S} {f' : ∀ i, Z' i ⟶ W} {w' : ∀ i, Z' i ⟶ Z i}
    (H : ∀ i, IsPullback (f' i) (w' i) w (f i)) : EffectiveEpiFamily Z' f' := by
  have hflat (i) : Flat (f' i) := MorphismProperty.of_isPullback (H i).flip inferInstance
  have hqc (i) : QuasiCompact (f' i) := MorphismProperty.of_isPullback (H i).flip inferInstance
  refine effectiveEpiFamily_of_flat f' fun x ↦ ?_
  obtain ⟨i, t, ht⟩ := hf (w x)
  obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback (H i) x t ht.symm
  exact ⟨i, z, hz⟩

end TauCeti.AlgebraicGeometry
