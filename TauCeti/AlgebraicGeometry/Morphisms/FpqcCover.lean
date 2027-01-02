/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.Over
import TauCeti.AlgebraicGeometry.Cover.Open
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Cover.Sigma
import TauCeti.AlgebraicGeometry.Scheme.Basic
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import TauCeti.CategoryTheory.Sites.Sieves.Basic
import TauCeti.CategoryTheory.Sites.Subcanonical

/-!
# Fpqc covers

A morphism of schemes `f : X ⟶ Y` is an *fpqc cover* (`TauCeti.AlgebraicGeometry.IsFpqcCover`) if it
is flat and surjective, and every affine open of `Y` is the image of a quasi-compact open of `X`:
that is, `{f}` is an fpqc covering of `Y` in the sense of the Stacks Project. There are two main
sources: surjective flat morphisms which are quasi-compact, and those which are universally open,
for instance because they are locally of finite presentation. The second kind need not be
quasi-compact, and Mathlib's descent results are stated separately for quasi-compact morphisms and
for morphisms locally of finite presentation. This class allows descent arguments to treat them
together.

Fpqc covers describe the covering sieves of the fpqc topology. Every such sieve on `X` contains a
family `Yᵢ ⟶ X` for which `∐ Yᵢ ⟶ X` is an fpqc cover, and a morphism, flat or not, generates a
covering sieve if and only if some fpqc cover factors through it.

For fpqc covering families, that is, members of Mathlib's `Scheme.fpqcPrecoverage`, we show that
they are effective epimorphic, so that morphisms descend along them. Finite, jointly surjective
families of flat quasi-compact morphisms are examples.

## Main results

* `TauCeti.AlgebraicGeometry.isFpqcCover_iff_singleton_mem_fpqcPrecoverage`: fpqc covers are the
  morphisms which by themselves are coverings for Mathlib's fpqc precoverage.
* `TauCeti.AlgebraicGeometry.isFpqcCover_iff_flat_and_generate_singleton_mem_fpqcTopology`: fpqc
  covers are the flat morphisms which generate a covering sieve of the fpqc topology.
* `TauCeti.AlgebraicGeometry.IsFpqcCover.generate_singleton_mem_fpqcTopology_over`: an fpqc cover
  over `S` generates a covering sieve of the big fpqc site of `S`.
* `TauCeti.AlgebraicGeometry.IsFpqcCover.sigmaDesc_of_mem_fpqcTopology`: the coproduct map of a
  small flat family generating an fpqc covering sieve is an fpqc cover.
* `CategoryTheory.MorphismProperty.iff_of_isPullback_of_mem_fpqcTopology`: a property
  Zariski local on the target, stable under base change and satisfying fpqc descent can be checked
  on the members of any family generating a covering sieve for the fpqc topology.
* `TauCeti.AlgebraicGeometry.Scheme.exists_isFpqcCover_sigmaDesc_of_mem_fpqcTopology`: an fpqc
  covering sieve of `X` contains a small family `Yᵢ ⟶ X` such that `∐ Yᵢ ⟶ X` is an fpqc cover.
* `AlgebraicGeometry.Scheme.Hom.generate_singleton_mem_fpqcTopology_iff`: a morphism generates an
  fpqc covering sieve if and only if some fpqc cover factors through it.
* `TauCeti.AlgebraicGeometry.IsFpqcCover.of_quasiCompact` and
  `TauCeti.AlgebraicGeometry.IsFpqcCover.of_universallyOpen`: the two sources of fpqc covers.
* `TauCeti.AlgebraicGeometry.IsFpqcCover.sigmaDesc`: the coproduct of the members of an open cover
  is an fpqc cover.
* `TauCeti.AlgebraicGeometry.IsFpqcCover.isStableUnderBaseChange`: fpqc covers are stable under base
  change.
* `TauCeti.AlgebraicGeometry.IsFpqcCover.effectiveEpi`: fpqc covers are effective epimorphisms.
* `TauCeti.AlgebraicGeometry.effectiveEpiFamily_of_mem_fpqcPrecoverage`: fpqc coverings are
  effective epimorphic families.
* `TauCeti.AlgebraicGeometry.ofArrows_mem_fpqcPrecoverage_of_finite`: a finite, jointly surjective
  family of flat quasi-compact morphisms is an fpqc covering.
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

universe v u

namespace TauCeti.AlgebraicGeometry

variable {X Y Z : Scheme.{u}}

/-- **Descent along fpqc coverings.** An fpqc covering is an effective epimorphic family: morphisms
on its members which agree wherever two members meet descend uniquely to the target. -/
theorem effectiveEpiFamily_of_mem_fpqcPrecoverage {ι : Type*} {S : Scheme.{u}} {Z : ι → Scheme.{u}}
    (f : ∀ i, Z i ⟶ S) (hf : Presieve.ofArrows Z f ∈ Scheme.fpqcPrecoverage S) :
    EffectiveEpiFamily Z f :=
  Scheme.fpqcTopology.effectiveEpiFamily_of_generate_ofArrows_mem f
    (Precoverage.generate_mem_toGrothendieck hf)

/-- A finite, jointly surjective family of flat quasi-compact morphisms is an fpqc covering. -/
theorem ofArrows_mem_fpqcPrecoverage_of_finite {ι : Type*} [Finite ι] {S : Scheme.{u}}
    {Z : ι → Scheme.{u}} (f : ∀ i, Z i ⟶ S) [∀ i, Flat (f i)] [∀ i, QuasiCompact (f i)]
    (hf : ∀ s, ∃ i z, f i z = s) : Presieve.ofArrows Z f ∈ Scheme.fpqcPrecoverage S := by
  let P : MorphismProperty Scheme.{u} := @Flat
  let 𝒰 : S.Cover (Scheme.precoverage P) :=
    { I₀ := ι
      X := Z
      f := f
      mem₀ := (Scheme.ofArrows_mem_precoverage_iff _).mpr ⟨hf, inferInstance⟩ }
  have : Finite 𝒰.I₀ := ‹_›
  have hq (i) : QuasiCompact (𝒰.f i) := inferInstanceAs (QuasiCompact (f i))
  exact ⟨Scheme.presieve₀_mem_qcPrecoverage_iff.mpr (.of_finite (𝒰 := 𝒰)), 𝒰.mem₀⟩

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

/-- A morphism is an fpqc cover if and only if it is flat and generates a covering sieve of the fpqc
topology. -/
theorem
    _root_.TauCeti.AlgebraicGeometry.isFpqcCover_iff_flat_and_generate_singleton_mem_fpqcTopology
    (f : X ⟶ Y) :
    IsFpqcCover f ↔ Flat f ∧ Sieve.generate (Presieve.singleton f) ∈ Scheme.fpqcTopology Y := by
  refine ⟨fun h ↦ ⟨h.flat, Precoverage.generate_mem_toGrothendieck
    ((isFpqcCover_iff_singleton_mem_fpqcPrecoverage f).mp h)⟩, fun ⟨_, hf⟩ ↦ ?_⟩
  rw [Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition] at hf
  obtain ⟨R, hR, hle⟩ := hf
  rw [Scheme.fpqcPrecoverage] at hR
  obtain ⟨𝒰, _, rfl⟩ :=
    (Scheme.mem_propQCPrecoverage_iff_exists_quasiCompactCover
      (P := show MorphismProperty Scheme.{u} from @Flat)).mp hR
  -- Each member of the covering family `𝒰` factors through `f`.
  have hU (k : 𝒰.I₀) : ∃ l : 𝒰.X k ⟶ X, l ≫ f = 𝒰.f k :=
    (Sieve.generateSingleton_eq f).le _ (hle _ _ ⟨k⟩)
  choose l hl using hU
  refine ⟨‹_›, ⟨fun y ↦ ?_⟩, .of_hom (𝒱 := 𝒰.toPreZeroHypercover) ⟨fun _ ↦ ⟨⟩, l, hl⟩⟩
  obtain ⟨k, z, rfl⟩ := 𝒰.exists_eq y
  exact ⟨l k z, by rw [← Scheme.Hom.comp_apply, hl]⟩

/-- If a small family of flat morphisms `fᵢ : Yᵢ ⟶ X` generates an fpqc covering sieve, then
`∐ Yᵢ ⟶ X` is an fpqc cover. -/
theorem sigmaDesc_of_mem_fpqcTopology {ι : Type v} [Small.{u} ι] {Y : ι → Scheme.{u}}
    {f : ∀ i, Y i ⟶ X} [∀ i, Flat (f i)] (hf : Sieve.ofArrows Y f ∈ Scheme.fpqcTopology X) :
    IsFpqcCover (Sigma.desc f) := by
  refine (isFpqcCover_iff_flat_and_generate_singleton_mem_fpqcTopology _).2 ⟨inferInstance, ?_⟩
  rw [Sieve.generateSingleton_eq]
  exact GrothendieckTopology.superset_covering _
    (Sieve.ofArrows_le_iff.2 fun i ↦ ⟨Sigma.ι Y i, Sigma.ι_comp_desc _ _⟩) hf

/-- Every covering sieve of the fpqc topology on `X` contains a family of morphisms `fᵢ : Yᵢ ⟶ X`,
indexed by a type in the universe of `X`, such that the morphism `∐ Yᵢ ⟶ X` is an fpqc cover. -/
theorem _root_.TauCeti.AlgebraicGeometry.Scheme.exists_isFpqcCover_sigmaDesc_of_mem_fpqcTopology
    {R : Sieve X} (hR : R ∈ Scheme.fpqcTopology X) :
    ∃ (ι : Type u) (Y : ι → Scheme.{u}) (f : ∀ i, Y i ⟶ X),
      (∀ i, R (f i)) ∧ IsFpqcCover (Sigma.desc f) := by
  obtain ⟨ι, Y, f, hf, hmem, hcover⟩ := Scheme.exists_flat_ofArrows_mem_fpqcPrecoverage hR
  exact ⟨ι, Y, f, hmem, sigmaDesc_of_mem_fpqcTopology
    (Precoverage.generate_mem_toGrothendieck hcover)⟩

/-- A morphism `f` generates a covering sieve of the fpqc topology if and only if some fpqc cover
factors through `f`. The morphism `f` need not be flat. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.generate_singleton_mem_fpqcTopology_iff (f : X ⟶ Y) :
    Sieve.generate (Presieve.singleton f) ∈ Scheme.fpqcTopology Y ↔
      ∃ (Z : Scheme.{u}) (g : Z ⟶ X), IsFpqcCover (g ≫ f) := by
  refine ⟨fun hf ↦ ?_, fun ⟨Z, g, hg⟩ ↦ ?_⟩
  · obtain ⟨ι, Z, q, hq, hq'⟩ :=
      TauCeti.AlgebraicGeometry.Scheme.exists_isFpqcCover_sigmaDesc_of_mem_fpqcTopology hf
    have hf' (i : ι) : ∃ a : Z i ⟶ X, a ≫ f = q i := (Sieve.generateSingleton_eq f).le _ (hq i)
    choose a ha using hf'
    refine ⟨∐ Z, Sigma.desc a, ?_⟩
    rwa [show Sigma.desc a ≫ f = Sigma.desc q by ext1; simp [ha]]
  · refine Scheme.fpqcTopology.superset_covering ?_
      ((isFpqcCover_iff_flat_and_generate_singleton_mem_fpqcTopology _).1 hg).2
    rw [Sieve.generate_le_iff, Presieve.singleton_le_iff, Sieve.generateSingleton_eq]
    exact ⟨g, rfl⟩

/-- A morphism of schemes over `S` that is an fpqc cover generates a covering sieve of the big fpqc
site of `S`. -/
theorem generate_singleton_mem_fpqcTopology_over {S : Scheme.{u}} {U V : Over S} (d : U ⟶ V)
    [IsFpqcCover d.left] :
    Sieve.generate (Presieve.singleton d) ∈ Scheme.fpqcTopology.over S V :=
  (Scheme.fpqcTopology.generate_singleton_mem_over_iff d).2
    ((isFpqcCover_iff_flat_and_generate_singleton_mem_fpqcTopology d.left).1 ‹_›).2

/-- Fpqc covers are effective epimorphisms. -/
instance effectiveEpi (f : X ⟶ Y) [IsFpqcCover f] : EffectiveEpi f :=
  Scheme.fpqcTopology.effectiveEpi_of_generate_singleton_mem f
    ((isFpqcCover_iff_flat_and_generate_singleton_mem_fpqcTopology f).mp ‹_›).2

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
  refine Y.affineCover.isOpen_iff.2 fun i ↦ ?_
  let g := pullback.fst (Y.affineCover.f i) f
  obtain ⟨V, _, _, _⟩ := exists_opens_quasiCompact g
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

end TauCeti.AlgebraicGeometry

namespace CategoryTheory.MorphismProperty

open TauCeti.AlgebraicGeometry

/-- **Descent along fpqc covering families.** Let `P` be a property of morphisms of schemes that is
stable under base change, Zariski local on the target and descends along fpqc covers. If the
morphisms `hᵢ : Yᵢ ⟶ S` generate an fpqc covering sieve, the base changes of `f : X ⟶ S` along all
`hᵢ` have `P` if and only if `f` has `P`. The `hᵢ` need not be flat. -/
theorem iff_of_isPullback_of_mem_fpqcTopology {P : MorphismProperty Scheme.{u}}
    [P.IsStableUnderBaseChange] [IsZariskiLocalAtTarget P]
    [P.DescendsAlong @IsFpqcCover]
    {ι : Type v} {X S : Scheme.{u}} {X' Y : ι → Scheme.{u}} {g' : ∀ i, X' i ⟶ X}
    {f' : ∀ i, X' i ⟶ Y i} {f : X ⟶ S} {h : ∀ i, Y i ⟶ S}
    (hh : Sieve.ofArrows Y h ∈ Scheme.fpqcTopology S) (H : ∀ i, IsPullback (g' i) (f' i) f (h i)) :
    (∀ i, P (f' i)) ↔ P f := by
  refine ⟨fun hP ↦ ?_, fun hf i ↦ P.of_isPullback (H i) hf⟩
  obtain ⟨κ, Z, q, i, l, hq, hcover, _, H'⟩ :=
    Scheme.exists_flat_isPullback_of_mem_fpqcTopology hh H
  exact of_isPullback_of_sigmaDesc (Q := @IsFpqcCover)
    (IsFpqcCover.sigmaDesc_of_mem_fpqcTopology (Precoverage.generate_mem_toGrothendieck hcover))
    H' fun k ↦ P.pullback_snd _ _ (hP (i k))

end CategoryTheory.MorphismProperty
