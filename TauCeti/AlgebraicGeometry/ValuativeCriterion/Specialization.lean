/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.Topology.Spectral.LocallyProConstructible

import Mathlib.RingTheory.Valuation.LocalSubring
import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum
import TauCeti.AlgebraicGeometry.Scheme.Spectral
import TauCeti.AlgebraicGeometry.Scheme.Stalk.Specializes
import TauCeti.RingTheory.DiscreteValuationRing.Domination
import TauCeti.RingTheory.Valuation.Dominates
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Realizing specializations by valuation subrings

A field-valued point of a scheme extends over a valuation subring of its own field with closed
point over any specialization of its image. This gives valuative arcs with a prescribed generic
point. If the local ring at the specialization is Noetherian, for instance on a locally Noetherian
scheme, the valuation subring can be taken to be a discrete valuation ring, provided that the
specialization is not trivial and that the field is finitely generated over the residue field of the
image. If the image of a family of field-valued points is locally pro-constructible, its closure
consists of the centres of arcs extending members of the family. Finite images satisfy this
condition.

## Main results

* `AlgebraicGeometry.Scheme.exists_specMap_subtype_comp_eq`: if a map from the local ring at `x` to
  a commutative ring `K` corestricts to a local homomorphism to a given local subring `V` of `K`,
  for instance a valuation subring of a field, the `K`-point it defines extends to `Spec V`, with
  the closed point mapping to `x`.
* `AlgebraicGeometry.Scheme.Hom.specializes_iff_exists_valuationSubring`: a specialization of
  a field-valued point is exactly a centre of an extension to a valuation subring of the field.
* `Specializes.exists_isDiscreteValuationRing`: a specialization of distinct points of a scheme,
  with Noetherian local ring at the second point, is realized by a discrete valuation ring of any
  finitely generated extension of the residue field of the first point.
* `AlgebraicGeometry.Scheme.mem_closure_range_iff_exists_valuationSubring`: for a family of
  field-valued points with locally pro-constructible image, closure membership is equivalent to
  being a centre of an extension of some member.
* `AlgebraicGeometry.Scheme.mem_closure_range_iff_exists_valuationSubring_of_finite`: the same
  characterization for a family of field-valued points with finite image.

## References

* [The Stacks Project, Lemma 054F](https://stacks.math.columbia.edu/tag/054F) for the realization
  by discrete valuation rings.
* Compare the use of valuation subrings in Mathlib's
  `AlgebraicGeometry.ValuativeCriterion.Existence.specializingMap` (Stacks Project, Tag 01KE).
-/

public section

open CategoryTheory IsLocalRing

universe u

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}}

/-- Let `V` be a local subring of a commutative ring `K`, for instance a valuation subring of a
field. A map `ψ` from the local ring of `X` at `x` to `K` that corestricts to a local homomorphism
to `V` gives a morphism `Spec V ⟶ X` which extends the `K`-point of `X` defined by `ψ` and sends the
closed point to `x`. -/
theorem exists_specMap_subtype_comp_eq {K : Type u} [CommRing K] {x : X}
    (ψ : X.presheaf.stalk x ⟶ .of K) {V : Subring K} [IsLocalRing V] (hV : ∀ a, ψ.hom a ∈ V)
    (hlocal : IsLocalHom (ψ.hom.codRestrict V hV)) :
    ∃ g : Spec (.of V) ⟶ X,
      Spec.map (CommRingCat.ofHom V.subtype) ≫ g = Spec.map ψ ≫ X.fromSpecStalk x ∧
        g (closedPoint (CommRingCat.of V)) = x := by
  let φ : X.presheaf.stalk x →+* V := ψ.hom.codRestrict V hV
  have hφ : IsLocalHom (CommRingCat.ofHom φ).hom := by
    rw [CommRingCat.hom_ofHom]
    exact hlocal
  have hcomp : CommRingCat.ofHom φ ≫ CommRingCat.ofHom V.subtype = ψ := by
    refine CommRingCat.hom_ext (RingHom.ext fun a ↦ ?_)
    rw [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
      CommRingCat.hom_ofHom, Subring.subtype_apply]
    exact RingHom.codRestrict_apply ψ.hom V hV a
  refine ⟨Spec.map (CommRingCat.ofHom φ) ≫ X.fromSpecStalk x, ?_, ?_⟩
  · rw [← Spec.map_comp_assoc, hcomp]
  · rw [Hom.comp_apply (Spec.map (CommRingCat.ofHom φ)) (X.fromSpecStalk x)
        (closedPoint (CommRingCat.of V)),
      Spec_closedPoint (f := CommRingCat.ofHom φ), fromSpecStalk_closedPoint]

variable {K : Type u} [Field K]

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
    obtain ⟨g, hg, hx⟩ := exists_specMap_subtype_comp_eq (V := V.toSubring) ψ hV hlocal
    exact ⟨V, g, hg.trans (SpecMap_stalkSpecializes_stalkClosedPointTo_fromSpecStalk f h), hx⟩
  · rintro ⟨V, g, hg, hx⟩
    rw [← hg, ← hx]
    let q := closedPoint (CommRingCat.of K)
    exact (Hom.comp_apply (Spec.map (CommRingCat.ofHom V.subtype)) g q).symm ▸
      (specializes_closedPoint (Spec.map (CommRingCat.ofHom V.subtype) q)).map g.continuous

/-- **Realizing a specialization by a discrete valuation ring.** Let `s ⤳ x` be a specialization
of distinct points of a scheme `X` whose local ring at `x` is Noetherian, for instance a locally
Noetherian scheme, and let `K` be a finitely generated field extension of the residue field `κ(s)`,
for instance `κ(s)` itself. Then the `K`-point of `X` over `s` extends to the spectrum of a discrete
valuation ring of `K` whose closed point maps to `x`. -/
@[stacks 054F "(2)"]
theorem _root_.Specializes.exists_isDiscreteValuationRing {s x : X}
    [IsNoetherianRing (X.presheaf.stalk x)] (h : s ⤳ x) (hx : s ≠ x) [Algebra (X.residueField s) K]
    [Algebra.EssFiniteType (X.residueField s) K] :
    ∃ (V : ValuationSubring K) (g : Spec (.of V) ⟶ X), IsDiscreteValuationRing V ∧
      Spec.map (CommRingCat.ofHom V.subtype) ≫ g =
        Spec.map (CommRingCat.ofHom (algebraMap (X.residueField s) K)) ≫
          X.fromSpecResidueField s ∧
        g (closedPoint (CommRingCat.of V)) = x := by
  -- `K` is essentially of finite type over `𝒪_{X,x}`, through `𝒪_{X,s}` and `κ(s)`.
  let A := X.presheaf.stalk x
  let ι : X.residueField s ⟶ .of K := CommRingCat.ofHom (algebraMap (X.residueField s) K)
  let := (X.presheaf.stalkSpecializes h).hom.toAlgebra
  let := (X.residue s).hom.toAlgebra
  let := (X.presheaf.stalkSpecializes h ≫ X.residue s).hom.toAlgebra
  let : Algebra A K := (X.presheaf.stalkSpecializes h ≫ X.residue s ≫ ι).hom.toAlgebra
  have : IsScalarTower A (X.presheaf.stalk s) (X.residueField s) := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A (X.residueField s) K := .of_algebraMap_eq fun _ ↦ rfl
  let P := (maximalIdeal (X.presheaf.stalk s)).comap (X.presheaf.stalkSpecializes h).hom
  have := TauCeti.AlgebraicGeometry.Scheme.isLocalization_stalkSpecializes h
  have : Algebra.EssFiniteType A (X.presheaf.stalk s) := .of_isLocalization _ P.primeCompl
  have : Algebra.FiniteType (X.presheaf.stalk s) (X.residueField s) :=
    RingHom.FiniteType.of_surjective _ (X.residue_surjective s)
  have : Algebra.EssFiniteType A (X.residueField s) := .comp A (X.presheaf.stalk s) _
  have : Algebra.EssFiniteType A K := .comp A (X.residueField s) K
  -- The kernel of `𝒪_{X,x} → K` is the prime of `s`, which is not maximal as `s ≠ x`.
  have hker : RingHom.ker (algebraMap A K) = P := by
    ext a
    rw [RingHom.mem_ker, IsScalarTower.algebraMap_apply A (X.residueField s) K,
      FaithfulSMul.algebraMap_eq_zero_iff, Ideal.mem_comap]
    exact residue_eq_zero_iff _
  obtain ⟨V, hV, hdvr⟩ := TauCeti.exists_isCenteredAt_isDiscreteValuationRing_of_ker_lt (L := K)
    (P := maximalIdeal A) <| hker.trans_lt <| (le_maximalIdeal_of_isPrime P).lt_of_ne <|
      mt (TauCeti.AlgebraicGeometry.Scheme.comap_stalkSpecializes_maximalIdeal_eq_iff h).mp hx
  obtain ⟨hmem, hlocal⟩ :=
    ValuationSubring.dominates_iff_exists_isLocalHom_codRestrict.mp hV.dominates
  obtain ⟨g, hg, hgx⟩ := exists_specMap_subtype_comp_eq (V := V.toSubring)
    (X.presheaf.stalkSpecializes h ≫ X.residue s ≫ ι) hmem hlocal
  refine ⟨V, g, hdvr, hg.trans ?_, hgx⟩
  rw [Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc,
    SpecMap_stalkSpecializes_fromSpecStalk, fromSpecResidueField]
  -- The two sides now differ only in unfolding `ι` and in writing `κ(s)` as `.of κ(s)`.
  rfl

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
    rw [hpro.closure_eq_setOfPred_specializes X.isLocallySpectralSpace] at hx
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
