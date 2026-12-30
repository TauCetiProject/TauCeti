/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.MorphismSpectral
public import TauCeti.Topology.Spectral.Limits.Detection

/-!
# Finite rational coverings of a limit of adic spectra

Suppose a cone of opposite Huber pairs induces a limit cone of spaces and the stages are
Tate pairs. Given a finite covering of the cone point, assume each member is the
inverse image of a rational open at some stage. Cofilteredness gives a common stage for
these opens. Their union is constructible, so equality with the whole space is detected
after a further transition.

## Main results

* `TauCeti.HuberPairCat.exists_rationalCovering_stage_of_exists_preimage` gives a rational
  covering of one stage with the original labels and the prescribed inverse images.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations* (2015),
  §2.6, Lemma 2.6.5(a) and Remark 2.6.7.

## Provenance

AI assistance: OpenAI Codex.
-/

public section

open CategoryTheory CategoryTheory.Limits Set Topology

namespace TauCeti.HuberPairCat

open Huber ValuationSpectrum

universe v u w

/-- A finite covering of the limit descends with its labels if each member is the inverse
image of a rational open at some stage. The stage opens cover the entire stage even when the
projection is not surjective.
The label type may be empty. -/
theorem exists_rationalCovering_stage_of_exists_preimage
    {J : Type v} [SmallCategory J] [IsCofiltered J]
    {D : J ⥤ HuberPairCat.{max v u}ᵒᵖ} [∀ i, IsTateRing (D.obj i).unop]
    (c : Cone D) (hc : IsLimit (spaToTopCat.mapCone c))
    {ι : Type w} [Finite ι] (U : ι → Set (spa c.pt.unop.pair.plus))
    (hcover : ⋃ a, U a = univ)
    (hdesc : ∀ a, ∃ (i : J) (V : Set (spa (D.obj i).unop.pair.plus)),
      V ∈ spaRationalFamily (D.obj i).unop.pair.plus ∧
        (c.π.app i).unop.hom.spaComap ⁻¹' V = U a) :
    ∃ (i : J) (V : ι → Set (spa (D.obj i).unop.pair.plus)),
      (∀ a, V a ∈ spaRationalFamily (D.obj i).unop.pair.plus) ∧
      (⋃ a, V a) = univ ∧
      ∀ a, (c.π.app i).unop.hom.spaComap ⁻¹' V a = U a := by
  -- The two transitions use the same cone identity, first to collect the labels and then
  -- to preserve them when the constructible union becomes the whole stage.
  classical
  let := Fintype.ofFinite ι
  choose i V hV hπ using hdesc
  obtain ⟨j, hj⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image i)
  let f (a : ι) : j ⟶ i a := (hj (Finset.mem_image_of_mem i (Finset.mem_univ a))).some
  let W (a : ι) := (D.map (f a)).unop.hom.spaComap ⁻¹' V a
  have hW : ∀ a, W a ∈ spaRationalFamily (D.obj j).unop.pair.plus := fun a ↦
    (D.map (f a)).unop.hom.spaComap_preimage_mem_spaRationalFamily_of_isTateRing (hV a)
  have htransition {k l : J} (g : k ⟶ l) (Z : Set (spa (D.obj l).unop.pair.plus)) :
      (c.π.app k).unop.hom.spaComap ⁻¹' ((D.map g).unop.hom.spaComap ⁻¹' Z) =
        (c.π.app l).unop.hom.spaComap ⁻¹' Z := by
    rw [← preimage_comp, ← Huber.Pair.Hom.spaComap_comp, ← hom_comp, ← unop_comp, c.w]
  have hpull : ∀ a, (c.π.app j).unop.hom.spaComap ⁻¹' W a = U a := fun a ↦
    (htransition (f a) (V a)).trans (hπ a)
  have hconstructible : IsConstructible (⋃ a, W a) :=
    IsConstructible.iUnion fun a ↦ (isCompact_of_mem_spaRationalFamily (hW a)).isConstructible
      ((isTopologicalBasis_spaRationalFamily _).isOpen (hW a))
  have hspectral : ∀ {k l} (g : k ⟶ l), IsSpectralMap ((D ⋙ spaToTopCat).map g) :=
    fun g ↦ (D.map g).unop.hom.isSpectralMap_spaComap_of_isTateRing
  have heq : (c.π.app j).unop.hom.spaComap ⁻¹' (⋃ a, W a) =
      (c.π.app j).unop.hom.spaComap ⁻¹' univ := by
    rw [preimage_iUnion, preimage_univ, ← hcover]
    exact iUnion_congr hpull
  -- The functor object is the adic spectrum by `spaToTopCat_obj`. Instance search
  -- does not unfold the composite functor automatically.
  let : ∀ i, SpectralSpace ((D ⋙ spaToTopCat).obj i) := fun i ↦
    inferInstanceAs (SpectralSpace (spa (D.obj i).unop.pair.plus))
  obtain ⟨k, g, hg⟩ := TopCat.exists_preimage_eq_of_isConstructible
    (D ⋙ spaToTopCat) hspectral _ hc hconstructible IsConstructible.univ heq
  refine ⟨k, fun a ↦ (D.map g).unop.hom.spaComap ⁻¹' W a, fun a ↦
    (D.map g).unop.hom.spaComap_preimage_mem_spaRationalFamily_of_isTateRing (hW a), ?_, ?_⟩
  · have hg' : (D.map g).unop.hom.spaComap ⁻¹' (⋃ a, W a) =
        (D.map g).unop.hom.spaComap ⁻¹' univ := hg
    simpa only [preimage_iUnion, preimage_univ] using hg'
  · exact fun a ↦ (htransition g (W a)).trans (hpull a)

end TauCeti.HuberPairCat
