/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.WeaklyFiniteType
public import TauCeti.Topology.Spectral.LocallyProConstructible

/-!
# Locally quasi-finite and quasi-finite morphisms of adic spaces

A morphism `f : X ⟶ Y` of adic spaces is *locally quasi-finite* (Huber 1996, Definition 1.5.1) if
it is locally of weakly finite type and every fibre `f⁻¹(y)` is a discrete subset of `X`, for the
subspace topology of the underlying space of `X`; it is *quasi-finite* if it is moreover
quasi-compact. Discreteness is Mathlib's `IsDiscrete`, as in Mathlib's characterisation of locally
quasi-finite morphisms of schemes by discrete fibres
(`AlgebraicGeometry.Scheme.Hom.isDiscrete_preimage_singleton`).

The fibres of a quasi-finite morphism are finite, with no analyticity hypothesis
(`TauCeti.AdicSpace.QuasiFinite.finite_preimage_singleton`; Huber 1996, Lemma 1.5.2, (a) implies
(b)). A morphism locally of weakly finite type is adic, so its underlying map is locally spectral
(`TauCeti.AdicSpace.IsAdic.isLocallySpectralMap`), and the fibre over `y` is the preimage of the
locally pro-constructible singleton `{y}`, hence locally pro-constructible. It lies in the preimage
of an affinoid neighbourhood of `y`, which is quasi-compact because `f` is, and a discrete
locally pro-constructible subset of a quasi-compact subset of a locally spectral space is finite
(`TauCeti.IsLocallyProConstructible.finite`). Discreteness of the fibres alone does not suffice:
a disjoint union of infinitely many copies of an adic space, mapped to it, has discrete infinite
fibres, and is locally quasi-finite but not quasi-compact.

Composites of locally quasi-finite morphisms are locally quasi-finite, and composites of
quasi-finite morphisms are quasi-finite: a fibre of a composite is the preimage of a discrete
fibre under a locally quasi-finite morphism.

Open immersions, in particular identities and isomorphisms, are locally quasi-finite, since their
fibres have at most one point; open immersions with quasi-compact source into quasi-separated
spaces, and morphisms out of the empty adic space, are quasi-finite.

## Main definitions

* `TauCeti.AdicSpace.LocallyQuasiFinite`: locally quasi-finite morphisms of adic spaces.
* `TauCeti.AdicSpace.QuasiFinite`: quasi-finite morphisms of adic spaces.

## Main results

* `TauCeti.AdicSpace.LocallyQuasiFinite.isDiscrete_preimage`: the preimage of a discrete subset
  under a locally quasi-finite morphism is discrete.
* `TauCeti.AdicSpace.LocallyQuasiFinite.comp`, `TauCeti.AdicSpace.QuasiFinite.comp`: both
  classes are stable under composition.
* `TauCeti.AdicSpace.LocallyQuasiFinite.of_isOpenImmersion`,
  `TauCeti.AdicSpace.LocallyQuasiFinite.containsIdentities`,
  `TauCeti.AdicSpace.LocallyQuasiFinite.respectsIso`: open immersions and identities are locally
  quasi-finite, and the property is invariant under isomorphisms of the source and of the target.
* `TauCeti.AdicSpace.QuasiFinite.finite_preimage_singleton`,
  `TauCeti.AdicSpace.QuasiFinite.finite_preimage`: the fibres of a quasi-finite morphism, and more
  generally the preimages of finite subsets, are finite.
* `TauCeti.AdicSpace.QuasiFinite.isWeaklyFiniteType`: a quasi-finite morphism is of weakly finite
  type.
* `TauCeti.AdicSpace.QuasiFinite.of_isOpenImmersion`, `TauCeti.AdicSpace.QuasiFinite.of_isEmpty`:
  quasi-compact open immersions and morphisms out of the empty adic space are quasi-finite.

## References

* R. Huber, *Étale cohomology of rigid analytic varieties and adic spaces*, Aspects of
  Mathematics E30 (1996), §1.5, Definition 1.5.1 and Lemma 1.5.2.
-/

public section

open CategoryTheory TopologicalSpace Topology

namespace TauCeti

universe u

namespace AdicSpace

open PreAdicSpace

/-! ### Locally quasi-finite morphisms -/

/-- **Locally quasi-finite morphisms** (Huber 1996, Definition 1.5.1): a morphism `f : X ⟶ Y` of
adic spaces is *locally quasi-finite* when it is locally of weakly finite type and every fibre
`f⁻¹(y)` is discrete in the subspace topology of `X`. -/
def LocallyQuasiFinite : MorphismProperty AdicSpace.{u} := fun _ Y f ↦
  LocallyOfWeaklyFiniteType f ∧ ∀ y : Y.obj, IsDiscrete (f.hom.base ⁻¹' {y})

variable {X Y Z : AdicSpace.{u}}

/-- Unfolding lemma for `TauCeti.AdicSpace.LocallyQuasiFinite`. -/
theorem locallyQuasiFinite_iff (f : X ⟶ Y) :
    LocallyQuasiFinite f ↔
      LocallyOfWeaklyFiniteType f ∧ ∀ y : Y.obj, IsDiscrete (f.hom.base ⁻¹' {y}) :=
  Iff.rfl

/-- A locally quasi-finite morphism is locally of weakly finite type. -/
theorem LocallyQuasiFinite.locallyOfWeaklyFiniteType {f : X ⟶ Y} (hf : LocallyQuasiFinite f) :
    LocallyOfWeaklyFiniteType f :=
  hf.1

/-- The fibres of a locally quasi-finite morphism are discrete. -/
theorem LocallyQuasiFinite.isDiscrete_preimage_singleton {f : X ⟶ Y}
    (hf : LocallyQuasiFinite f) (y : Y.obj) : IsDiscrete (f.hom.base ⁻¹' {y}) :=
  hf.2 y

/-- **The preimage of a discrete subset under a locally quasi-finite morphism is discrete.** -/
theorem LocallyQuasiFinite.isDiscrete_preimage {f : X ⟶ Y} (hf : LocallyQuasiFinite f)
    {s : Set Y.obj} (hs : IsDiscrete s) : IsDiscrete (f.hom.base ⁻¹' s) :=
  hs.preimage' f.hom.base.hom.continuous.continuousOn hf.isDiscrete_preimage_singleton

/-- **A locally quasi-finite morphism is adic.** -/
theorem LocallyQuasiFinite.isAdic {f : X ⟶ Y} (hf : LocallyQuasiFinite f) : IsAdic f :=
  hf.locallyOfWeaklyFiniteType.isAdic

/-- **Composites of locally quasi-finite morphisms are locally quasi-finite.** -/
theorem LocallyQuasiFinite.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : LocallyQuasiFinite f)
    (hg : LocallyQuasiFinite g) : LocallyQuasiFinite (f ≫ g) :=
  ⟨hf.locallyOfWeaklyFiniteType.comp hg.locallyOfWeaklyFiniteType, fun z ↦ by
    rw [comp_hom_base, TopCat.coe_comp, Set.preimage_comp]
    exact hf.isDiscrete_preimage (hg.isDiscrete_preimage_singleton z)⟩

/-- **Open immersions are locally quasi-finite**: they are locally of weakly finite type, and
their fibres have at most one point. -/
theorem LocallyQuasiFinite.of_isOpenImmersion (f : X ⟶ Y)
    [PreAdicSpace.IsOpenImmersion f.hom] : LocallyQuasiFinite f :=
  ⟨.of_isOpenImmersion f, fun _ ↦
    (Set.subsingleton_singleton.preimage f.hom.isOpenEmbedding.injective).isDiscrete⟩

/-- **Identities are locally quasi-finite.** -/
instance LocallyQuasiFinite.containsIdentities :
    LocallyQuasiFinite.{u}.ContainsIdentities where
  id_mem X := of_isOpenImmersion (𝟙 X)

/-- Being locally quasi-finite is stable under composition. -/
instance LocallyQuasiFinite.isStableUnderComposition :
    LocallyQuasiFinite.{u}.IsStableUnderComposition where
  comp_mem _ _ hf hg := hf.comp hg

/-- Local quasi-finiteness is multiplicative: it contains identities and is stable under
composition. -/
instance LocallyQuasiFinite.isMultiplicative : LocallyQuasiFinite.{u}.IsMultiplicative where

/-- **Being locally quasi-finite is invariant under isomorphisms** of the source and of the
target: an isomorphism carries fibres homeomorphically onto fibres. -/
instance LocallyQuasiFinite.respectsIso : LocallyQuasiFinite.{u}.RespectsIso := by
  refine .mk _ (fun e f hf ↦ ⟨?_, fun y ↦ ?_⟩) fun e f hf ↦ ⟨?_, fun z ↦ ?_⟩
  · exact MorphismProperty.RespectsIso.precomp _ e.hom f hf.locallyOfWeaklyFiniteType
  · -- the fibre of `e ≫ f` over `y` is the preimage under `e` of the fibre of `f`
    have h := (hf.isDiscrete_preimage_singleton y).preimage
      e.hom.hom.base.hom.continuous.continuousOn
      (isHomeomorph_hom_base_of_isIso e.hom).injective
    rwa [← Set.preimage_comp, ← comp_hom_base] at h
  · exact MorphismProperty.RespectsIso.postcomp _ e.hom f hf.locallyOfWeaklyFiniteType
  · -- the fibre of `f ≫ e` over `z` is the preimage under `f` of a subsingleton
    have h := hf.isDiscrete_preimage
      ((Set.subsingleton_singleton (a := z)).preimage
        (isHomeomorph_hom_base_of_isIso e.hom).injective).isDiscrete
    rwa [← Set.preimage_comp, ← comp_hom_base] at h

/-! ### Quasi-finite morphisms -/

/-- **Quasi-finite morphisms** (Huber 1996, Definition 1.5.1): a morphism of adic spaces is
*quasi-finite* when it is locally quasi-finite and quasi-compact. -/
def QuasiFinite : MorphismProperty AdicSpace.{u} := fun _ _ f ↦
  LocallyQuasiFinite f ∧ QuasiCompact f

/-- Unfolding lemma for `TauCeti.AdicSpace.QuasiFinite`. -/
theorem quasiFinite_iff (f : X ⟶ Y) :
    QuasiFinite f ↔ LocallyQuasiFinite f ∧ QuasiCompact f :=
  Iff.rfl

/-- A quasi-finite morphism is locally quasi-finite. -/
theorem _root_.TauCeti.AdicSpace.QuasiFinite.locallyQuasiFinite {f : X ⟶ Y}
    (hf : QuasiFinite f) : LocallyQuasiFinite f :=
  hf.1

/-- A quasi-finite morphism is quasi-compact. -/
theorem _root_.TauCeti.AdicSpace.QuasiFinite.quasiCompact {f : X ⟶ Y} (hf : QuasiFinite f) :
    QuasiCompact f :=
  hf.2

/-- **A quasi-finite morphism is of weakly finite type.** -/
theorem _root_.TauCeti.AdicSpace.QuasiFinite.isWeaklyFiniteType {f : X ⟶ Y} (hf : QuasiFinite f) :
    IsWeaklyFiniteType f :=
  (isWeaklyFiniteType_iff f).mpr ⟨hf.locallyQuasiFinite.locallyOfWeaklyFiniteType, hf.quasiCompact⟩

/-- **Composites of quasi-finite morphisms are quasi-finite.** -/
theorem _root_.TauCeti.AdicSpace.QuasiFinite.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : QuasiFinite f)
    (hg : QuasiFinite g) : QuasiFinite (f ≫ g) :=
  ⟨hf.locallyQuasiFinite.comp hg.locallyQuasiFinite,
    MorphismProperty.comp_mem _ _ _ hf.quasiCompact hg.quasiCompact⟩

/-- Being quasi-finite is stable under composition. -/
instance QuasiFinite.isStableUnderComposition :
    QuasiFinite.{u}.IsStableUnderComposition where
  comp_mem _ _ hf hg := hf.comp hg

/-- Quasi-finiteness is multiplicative: it contains identities and is stable under
composition. -/
instance QuasiFinite.isMultiplicative : QuasiFinite.{u}.IsMultiplicative where

/-- **Identities are quasi-finite**, including the identity of an adic space that is not
quasi-compact. -/
instance QuasiFinite.containsIdentities : QuasiFinite.{u}.ContainsIdentities where
  id_mem X := ⟨LocallyQuasiFinite.of_isOpenImmersion (𝟙 X), QuasiCompact.id_mem X⟩

/-- **Being quasi-finite is invariant under isomorphisms** of the source and of the target. -/
instance QuasiFinite.respectsIso : QuasiFinite.{u}.RespectsIso :=
  MorphismProperty.RespectsIso.inf LocallyQuasiFinite QuasiCompact

/-- **An open immersion with quasi-compact source into a quasi-separated adic space is
quasi-finite.** -/
theorem QuasiFinite.of_isOpenImmersion (f : X ⟶ Y) [PreAdicSpace.IsOpenImmersion f.hom]
    [CompactSpace X.obj] [QuasiSeparatedSpace Y.obj] : QuasiFinite f :=
  ⟨LocallyQuasiFinite.of_isOpenImmersion f, QuasiCompact.of_isOpenImmersion f⟩

/-- **Every morphism out of an empty adic space is quasi-finite.** -/
theorem QuasiFinite.of_isEmpty (f : X ⟶ Y) [IsEmpty X.obj] : QuasiFinite f :=
  ⟨⟨(IsWeaklyFiniteType.of_isEmpty f).locallyOfWeaklyFiniteType, fun _ ↦
    (Set.subsingleton_of_subsingleton).isDiscrete⟩, QuasiCompact.of_isEmpty f⟩

/-- **The fibres of a quasi-finite morphism are finite** (Huber 1996, Lemma 1.5.2, (a) implies
(b)). No analyticity hypothesis is needed: the fibre is a discrete locally pro-constructible
subset of the quasi-compact preimage of an affinoid neighbourhood of `y`. -/
theorem _root_.TauCeti.AdicSpace.QuasiFinite.finite_preimage_singleton {f : X ⟶ Y}
    (hf : QuasiFinite f) (y : Y.obj) : (f.hom.base ⁻¹' {y}).Finite := by
  obtain ⟨V, hV, hyV⟩ := Y.property.isLocallyAffinoid y
  exact ((isLocallyProConstructible_singleton y).preimage
      Y.property.isLocallyAffinoid.isLocallySpectralSpace
      hf.locallyQuasiFinite.isAdic.isLocallySpectralMap).finite
    X.property.isLocallyAffinoid.isLocallySpectralSpace
    (hf.locallyQuasiFinite.isDiscrete_preimage_singleton y)
    (hf.quasiCompact.isCompact_preimage (isCompact_of_mem_affinoidOpens hV))
    (Set.preimage_mono (Set.singleton_subset_iff.mpr hyV))

/-- **The preimage of a finite subset under a quasi-finite morphism is finite.** -/
theorem _root_.TauCeti.AdicSpace.QuasiFinite.finite_preimage {f : X ⟶ Y} (hf : QuasiFinite f)
    {s : Set Y.obj} (hs : s.Finite) : (f.hom.base ⁻¹' s).Finite :=
  hs.preimage' fun y _ ↦ hf.finite_preimage_singleton y

end AdicSpace

end TauCeti
