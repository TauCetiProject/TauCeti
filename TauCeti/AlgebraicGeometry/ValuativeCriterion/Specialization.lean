/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.Topology.Spectral.LocallyProConstructible

import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Realizing specializations by valuation subrings

A field-valued point of a scheme extends over a valuation subring of its own field with closed
point over any specialization of its image. This gives valuative arcs with a prescribed generic
point. If the image of a family of field-valued points is locally pro-constructible, its closure
consists of the centres of arcs extending members of the family. Finite images satisfy this
condition.

## Main results

* `AlgebraicGeometry.Scheme.Hom.specializes_iff_exists_valuationSubring`: a specialization of
  a field-valued point is exactly a centre of an extension to a valuation subring of the field.
* `AlgebraicGeometry.Scheme.mem_closure_range_iff_exists_valuationSubring`: for a family of
  field-valued points with locally pro-constructible image, closure membership is equivalent to
  being a centre of an extension of some member.
* `AlgebraicGeometry.Scheme.mem_closure_range_iff_exists_valuationSubring_of_finite`: the same
  characterization for a family of field-valued points with finite image.

## References

* Compare the use of valuation subrings in Mathlib's
  `AlgebraicGeometry.ValuativeCriterion.Existence.specializingMap` (Stacks Project, Tag 01KE).
-/

public section

open CategoryTheory IsLocalRing

universe u

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} {K : Type u} [Field K]

/-- A point specializes from the image of a `K`-point if and only if it is the image of the
closed point of an extension to the spectrum of a valuation subring of `K`. -/
theorem Hom.specializes_iff_exists_valuationSubring (f : Spec (.of K) ⟶ X) {x : X} :
    f (closedPoint (CommRingCat.of K)) ⤳ x ↔
      ∃ (V : ValuationSubring K) (g : Spec (.of V) ⟶ X),
        Spec.map (CommRingCat.ofHom V.subtype) ≫ g = f ∧
          g (closedPoint (CommRingCat.of V)) = x := by
  constructor
  · intro h
    let ψ : X.presheaf.stalk x ⟶ CommRingCat.of K :=
      X.presheaf.stalkSpecializes h ≫ stalkClosedPointTo f
    obtain ⟨V, hV, hlocal⟩ := IsLocalRing.exists_factor_valuationRing ψ.hom
    let φ : X.presheaf.stalk x →+* V := ψ.hom.codRestrict V.toSubring hV
    have hφ : IsLocalHom (CommRingCat.ofHom φ).hom := by
      rw [CommRingCat.hom_ofHom]
      exact hlocal
    have hcomp : CommRingCat.ofHom φ ≫ CommRingCat.ofHom V.subtype = ψ := by
      refine CommRingCat.hom_ext (RingHom.ext fun a ↦ ?_)
      rw [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
        CommRingCat.hom_ofHom, ValuationSubring.subtype_apply]
      exact RingHom.codRestrict_apply ψ.hom V.toSubring hV a
    refine ⟨V, Spec.map (CommRingCat.ofHom φ) ≫ X.fromSpecStalk x, ?_, ?_⟩
    · rw [← Spec.map_comp_assoc, hcomp]
      dsimp only [ψ]
      rw [Spec.map_comp_assoc, SpecMap_stalkSpecializes_fromSpecStalk,
        Spec_stalkClosedPointTo_fromSpecStalk]
    · rw [Hom.comp_apply (Spec.map (CommRingCat.ofHom φ)) (X.fromSpecStalk x)
          (closedPoint (CommRingCat.of V)),
        Spec_closedPoint (f := CommRingCat.ofHom φ), fromSpecStalk_closedPoint]
  · rintro ⟨V, g, hg, hx⟩
    rw [← hg, ← hx]
    let q := closedPoint (CommRingCat.of K)
    exact (Hom.comp_apply (Spec.map (CommRingCat.ofHom V.subtype)) g q).symm ▸
      (specializes_closedPoint (Spec.map (CommRingCat.ofHom V.subtype) q)).map g.continuous

/-- If the image of a family of `K`-points is locally pro-constructible, its closure consists
of the centres of extensions of those points to spectra of valuation subrings of `K`. -/
theorem mem_closure_range_iff_exists_valuationSubring {ι : Type*} (f : ι → (Spec (.of K) ⟶ X))
    (hpro : TauCeti.IsLocallyProConstructible
      (Set.range fun i ↦ f i (closedPoint (CommRingCat.of K)))) {x : X} :
    x ∈ closure (Set.range fun i ↦ f i (closedPoint (CommRingCat.of K))) ↔
      ∃ (i : ι) (V : ValuationSubring K) (g : Spec (.of V) ⟶ X),
        Spec.map (CommRingCat.ofHom V.subtype) ≫ g = f i ∧
          g (closedPoint (CommRingCat.of V)) = x := by
  constructor
  · intro hx
    have hX : TauCeti.IsLocallySpectralSpace X :=
      TauCeti.isLocallySpectralSpace_iff.mpr fun y ↦ by
        obtain ⟨_, ⟨U, hU, rfl⟩, hyU, -⟩ :=
          X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
        let e : U ≃ₜ PrimeSpectrum Γ(X, U) := hU.isoSpec.hom.homeomorph
        have : CompactSpace U := e.symm.compactSpace
        exact ⟨U, U.isOpen, hyU, e.isOpenEmbedding.spectralSpace⟩
    rw [hpro.closure_eq_setOfPred_specializes hX] at hx
    obtain ⟨y, ⟨i, rfl⟩, h⟩ := hx
    obtain ⟨V, g, hg, hcentre⟩ := (f i).specializes_iff_exists_valuationSubring.mp h
    exact ⟨i, V, g, hg, hcentre⟩
  · rintro ⟨i, V, g, hg, hcentre⟩
    have h := (f i).specializes_iff_exists_valuationSubring.mpr ⟨V, g, hg, hcentre⟩
    exact closure_mono (Set.singleton_subset_iff.mpr (Set.mem_range_self i)) h.mem_closure

/-- If the image of a family of `K`-points is finite, its closure consists of the centres of
extensions of those points to spectra of valuation subrings of `K`. -/
theorem mem_closure_range_iff_exists_valuationSubring_of_finite {ι : Type*}
    (f : ι → (Spec (.of K) ⟶ X))
    (hfin : (Set.range fun i ↦ f i (closedPoint (CommRingCat.of K))).Finite) {x : X} :
    x ∈ closure (Set.range fun i ↦ f i (closedPoint (CommRingCat.of K))) ↔
      ∃ (i : ι) (V : ValuationSubring K) (g : Spec (.of V) ⟶ X),
        Spec.map (CommRingCat.ofHom V.subtype) ≫ g = f i ∧
          g (closedPoint (CommRingCat.of V)) = x := by
  apply mem_closure_range_iff_exists_valuationSubring f
  rw [← Set.biUnion_of_singleton (Set.range fun i ↦ f i (closedPoint (CommRingCat.of K)))]
  exact hfin.isLocallyProConstructible_biUnion (fun y _ ↦
    TauCeti.isLocallyProConstructible_singleton y)

end AlgebraicGeometry.Scheme
