/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.HuberPair
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.Basis
public import TauCeti.RingTheory.Huber.Completion.Category
public import TauCeti.RingTheory.Huber.LocalizationTopology.Pair
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Localization.UniversalProperty.Pair
import TauCeti.RingTheory.Huber.RingOfDefinition

/-!
# Rational localisations in the category of complete Huber pairs

A rational localisation of a complete Hausdorff Huber pair `X` at a rational subset `U` of its adic
spectrum is described here by its universal property among the complete Hausdorff Huber pairs, so
no presentation `R(T/s)` is part of the data. For a presentation `T/s` of `U`, the completed
localization `X⟨T/s⟩` has this property when the ring of definition lies in `X⁺` and the power
condition holds. Two rational localisations at the same subset are isomorphic.

## Main definitions

* `TauCeti.CompleteSeparatedHuberPairCat.IsRationalLocalization`: a morphism `φ : X ⟶ Y` is the
  rational localisation of `X` at a rational subset `U` of its adic spectrum.
* `TauCeti.CompleteSeparatedHuberPairCat.IsRationalLocalization.lift`: the factorisation through a
  rational localisation.
* `TauCeti.CompleteSeparatedHuberPairCat.IsRationalLocalization.iso`: two rational localisations at
  the same subset are isomorphic.

## Main results

* `TauCeti.Huber.PairOfDefinition.isRationalLocalization_toCompletionLocHom`: the structure
  morphism to `X⟨T/s⟩` is the rational localisation at `R(T/s)` when the subset belongs to the
  rational family, the ring of definition lies in `X⁺` and the power condition holds.
* `TauCeti.CompleteSeparatedHuberPairCat.exists_isRationalLocalization`: rational localisations
  exist.

## References

* [T. Wedhorn, *Adic Spaces*][wedhorn_adic], Lemma 8.1 and Proposition 8.2.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.CompleteSeparatedHuberPairCat

open Huber ValuationSpectrum
open scoped HuberPairCat

variable {X Y Z : CompleteSeparatedHuberPairCat.{u}}

/-- A morphism `φ : X ⟶ Y` of complete Hausdorff Huber pairs is the *rational localisation* of `X`
at `U ⊆ Spa X` if `U` is a rational subset with open numerator ideal, `Spa φ` lands in `U`, and
each morphism out of `X` whose map on adic spectra lands in `U` factors uniquely through `φ`. -/
structure IsRationalLocalization (φ : X ⟶ Y) (U : Set (spa X.obj.pair.plus)) : Prop where
  /-- The subset is rational, with open numerator ideal. -/
  mem_spaRationalFamily : U ∈ spaRationalFamily X.obj.pair.plus
  /-- The map on adic spectra lands in the subset. -/
  spaComap_mem (w : spa Y.obj.pair.plus) : φ.hom.hom.spaComap w ∈ U
  /-- The universal property. -/
  existsUnique_comp_eq ⦃Z : CompleteSeparatedHuberPairCat.{u}⦄ (f : X ⟶ Z)
    (hf : ∀ w, f.hom.hom.spaComap w ∈ U) : ∃! g : Y ⟶ Z, φ ≫ g = f

/-- **The completed localization is a rational localisation.** Suppose `R(T/s)` belongs to the
rational family of `X`. For each pair of definition `P` whose ring of definition lies in `X⁺`
and which satisfies the denominator power condition for `T/s`, the structure morphism
`X ⟶ X⟨T/s⟩` is the rational localisation of `X` at `R(T/s)`. -/
theorem _root_.TauCeti.Huber.PairOfDefinition.isRationalLocalization_toCompletionLocHom
    (P : PairOfDefinition X.obj) (hP : P.ringOfDefinition ≤ X.obj.pair.plus)
    (T : Finset X.obj) (s : X.obj) (L : Type u) [CommRing L] [Algebra X.obj L]
    [IsLocalization.Away s L] (hden : P.HasDenominatorPower T s L)
    (hU : Subtype.val ⁻¹' rationalSubset X.obj.pair.plus T s ∈
      spaRationalFamily X.obj.pair.plus) :
    letI := P.locUniformSpace T s L hden
    haveI := P.isUniformAddGroup_locUniformSpace T s L hden
    haveI := P.isTopologicalRing_locUniformSpace T s L hden
    haveI := P.isHuberRing_completion_locTopology T s L hden
    IsRationalLocalization (X := X) (Y := of (P.rationalLocalizationPair X.obj.pair hP T s L hden))
      (ObjectProperty.homMk (HuberPairCat.ofHom (P.toCompletionLocHom X.obj.pair hP T s L hden)))
      (Subtype.val ⁻¹' rationalSubset X.obj.pair.plus T s) := by
  let := P.locUniformSpace T s L hden
  have := P.isUniformAddGroup_locUniformSpace T s L hden
  have := P.isTopologicalRing_locUniformSpace T s L hden
  have := P.isHuberRing_completion_locTopology T s L hden
  refine ⟨hU,
    P.spaComap_toCompletionLocHom_mem_rationalSubset X.obj.pair hP T s L hden, fun Z f hf ↦ ?_⟩
  obtain ⟨g, hg, hg'⟩ := P.existsUnique_pairHom_of_forall_spaComap_mem_rationalSubset
    X.obj.pair hP T s L hden f.hom.hom hf
  refine ⟨ObjectProperty.homMk (HuberPairCat.ofHom g),
    ObjectProperty.hom_ext _ (ConcreteCategory.ext hg), fun k hk ↦
    ObjectProperty.hom_ext _ (ConcreteCategory.ext (hg' k.hom.hom ?_))⟩
  rw [← hk, ObjectProperty.FullSubcategory.comp_hom, HuberPairCat.hom_comp]
  exact congrArg k.hom.hom.comp (HuberPairCat.hom_ofHom _).symm

/-- **Rational localisations exist**: each rational subset with open numerator ideal of the adic
spectrum of a complete Hausdorff Huber pair has a rational localisation. -/
theorem exists_isRationalLocalization {U : Set (spa X.obj.pair.plus)}
    (hU : U ∈ spaRationalFamily X.obj.pair.plus) :
    ∃ (Y : CompleteSeparatedHuberPairCat.{u}) (φ : X ⟶ Y), IsRationalLocalization φ U := by
  obtain ⟨T, s, hT, rfl⟩ := mem_spaRationalFamily_iff.mp hU
  obtain ⟨P, hP⟩ := exists_pairOfDefinition_ringOfDefinition_le
    X.obj.pair.isRingOfIntegralElements.isOpen
  exact ⟨_, _, P.isRationalLocalization_toCompletionLocHom hP T s (Localization.Away s)
    (P.hasDenominatorPower_of_isOpen_span T s (Localization.Away s) hT)
    (mem_spaRationalFamily_iff.mpr ⟨T, s, hT, rfl⟩)⟩

namespace IsRationalLocalization

variable {φ : X ⟶ Y} {U : Set (spa X.obj.pair.plus)}

/-- The factorisation through a rational localisation at `U` of a morphism whose map on adic
spectra lands in `U`. -/
noncomputable def lift (hφ : IsRationalLocalization φ U) (f : X ⟶ Z)
    (hf : ∀ w, f.hom.hom.spaComap w ∈ U) : Y ⟶ Z :=
  (hφ.existsUnique_comp_eq f hf).choose

/-- The factorisation `lift` composes with the rational localisation to the given morphism. -/
@[reassoc (attr := simp)]
theorem comp_lift (hφ : IsRationalLocalization φ U) (f : X ⟶ Z)
    (hf : ∀ w, f.hom.hom.spaComap w ∈ U) : φ ≫ hφ.lift f hf = f :=
  (hφ.existsUnique_comp_eq f hf).choose_spec.1

/-- The map on adic spectra of a morphism that factors through a rational localisation at `U`
lands in `U`. -/
theorem spaComap_comp_mem (hφ : IsRationalLocalization φ U) (g : Y ⟶ Z)
    (w : spa Z.obj.pair.plus) : (φ ≫ g).hom.hom.spaComap w ∈ U := by
  rw [ObjectProperty.FullSubcategory.comp_hom, HuberPairCat.hom_comp, Pair.Hom.spaComap_comp]
  exact hφ.spaComap_mem _

/-- A rational localisation is an epimorphism of complete Hausdorff Huber pairs. -/
theorem epi (hφ : IsRationalLocalization φ U) : Epi φ where
  left_cancellation _ k h :=
    (hφ.existsUnique_comp_eq (φ ≫ k) (hφ.spaComap_comp_mem k)).unique h rfl

/-- Two rational localisations of `X` at the same subset are isomorphic. -/
noncomputable def iso {ψ : X ⟶ Z} (hφ : IsRationalLocalization φ U)
    (hψ : IsRationalLocalization ψ U) : Y ≅ Z where
  hom := hφ.lift ψ hψ.spaComap_mem
  inv := hψ.lift φ hφ.spaComap_mem
  hom_inv_id := by
    have := hφ.epi
    simp [← cancel_epi φ]
  inv_hom_id := by
    have := hψ.epi
    simp [← cancel_epi ψ]

/-- The forward map of `iso` is the factorisation of the second rational localisation through the
first. -/
@[simp]
theorem iso_hom {ψ : X ⟶ Z} (hφ : IsRationalLocalization φ U) (hψ : IsRationalLocalization ψ U) :
    (hφ.iso hψ).hom = hφ.lift ψ hψ.spaComap_mem :=
  (rfl)

/-- The inverse of `iso` is the factorisation of the first rational localisation through the
second. -/
@[simp]
theorem iso_inv {ψ : X ⟶ Z} (hφ : IsRationalLocalization φ U) (hψ : IsRationalLocalization ψ U) :
    (hφ.iso hψ).inv = hψ.lift φ hφ.spaComap_mem :=
  (rfl)

end IsRationalLocalization

/-- The identity is the rational localisation at the whole adic spectrum. -/
@[simp]
theorem isRationalLocalization_id (X : CompleteSeparatedHuberPairCat.{u}) :
    IsRationalLocalization (𝟙 X) Set.univ where
  mem_spaRationalFamily := univ_mem_spaRationalFamily _
  spaComap_mem _ := Set.mem_univ _
  existsUnique_comp_eq _ f _ := by simp

end TauCeti.CompleteSeparatedHuberPairCat
