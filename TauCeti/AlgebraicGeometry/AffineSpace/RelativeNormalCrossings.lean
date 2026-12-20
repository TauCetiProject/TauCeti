/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.NormalCrossings.Relative
public import TauCeti.AlgebraicGeometry.AffineSpace.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop

/-!
# Relative normal crossings of the polynomial coordinate divisor

The first `r` coordinate variables cut out a relative strict normal crossings divisor
on the spectrum of the polynomial algebra over any commutative ring.
-/

public section

namespace AlgebraicGeometry.AffineSpace

open Scheme Scheme.IdealSheafData

universe u

open CategoryTheory

variable (K : Type u) [CommRing K]

open _root_.MvPolynomial

/-- Pullback of a coordinate hyperplane is cut out by the pulled-back coordinate. -/
theorem comap_coordHyperplane_eq_ofIdealTop {S Y : Scheme.{u}} {σ : Type u} (i : σ)
    (f : Y ⟶ 𝔸(σ; S)) :
    (coordHyperplane S i).comap f = ofIdealTop (Ideal.span {f.appTop (coord S i)}) := by
  rw [coordHyperplane_def, comap_ofIdealTop, Ideal.map_span, Set.image_singleton]

/-- The first `r` coordinate hyperplanes in the polynomial spectrum. -/
noncomputable abbrev polynomialSNCData {n r : ℕ} (hr : r ≤ n) :
    (Spec (.of (MvPolynomial (Fin n) K))).SNCData where
  ι := ULift.{u} (Fin r)
  comp i := ofIdealSpec (R := .of (MvPolynomial (Fin n) K)) (Ideal.span {X (Fin.castLE hr i.down)})

/-- The polynomial coordinate branches are relatively transverse over the coefficient ring. -/
theorem isRelativeTransverse_polynomialSNCData {n r : ℕ} (hr : r ≤ n) :
    (polynomialSNCData K hr).IsRelativeTransverse
      (Spec.map (CommRingCat.ofHom (C : K →+* MvPolynomial (Fin n) K))) := by
  let emb : Fin r ↪ ULift.{u} (Fin n) :=
    ⟨fun i ↦ ULift.up (Fin.castLE hr i), ULift.up_injective.comp (Fin.castLEEmb hr).injective⟩
  let L := Finset.univ.map emb
  let η : Spec (.of (MvPolynomial (Fin n) K)) ⟶ 𝔸(ULift.{u} (Fin n); Spec (.of K)) :=
    (specMvPolynomialIsoAffineSpaceULift K (Fin n)).hom.left
  have hw : η ≫ 𝔸(ULift.{u} (Fin n); Spec (.of K)) ↘ Spec (.of K) =
      Spec.algebraMap K (MvPolynomial (Fin n) K) :=
    specMvPolynomialIsoAffineSpaceULift_hom_left_over K (Fin n)
  have : IsIso η := inferInstanceAs (IsIso (specMvPolynomialIsoAffineSpaceULift K (Fin n)).hom.left)
  have h := (isRelativeTransverse_coordHyperplaneSNCData (Spec (.of K)) L).comap η
  rw [hw, Spec.algebraMap, MvPolynomial.algebraMap_eq, SNCData.isRelativeTransverse_iff] at h
  let e : (polynomialSNCData K hr).ι ↪ L :=
    ⟨fun i ↦ ⟨emb i.down, Finset.mem_map_of_mem emb (Finset.mem_univ _)⟩,
      fun _ _ he ↦ congrArg ULift.up (emb.injective (congrArg Subtype.val he))⟩
  have hc (i : (polynomialSNCData K hr).ι) :
      ((coordHyperplaneSNCData (Spec (.of K)) L).comap η).comp (e i) =
        (polynomialSNCData K hr).comp i := by
    rw [SNCData.comp_comap, coordHyperplaneSNCData_comp, comap_coordHyperplane_eq_ofIdealTop]
    have he : η.appTop (coord (Spec (.of K)) (e i).val) =
        (Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) K))).inv (X (Fin.castLE hr i.down)) :=
      specMvPolynomialIsoAffineSpaceULift_hom_left_appTop_coord K (Fin n) (Fin.castLE hr i.down)
    simp only [he, polynomialSNCData, ofIdealSpec, Ideal.map_span, Set.image_singleton]
  rw [SNCData.isRelativeTransverse_iff]
  intro J hJ
  have hs : ((coordHyperplaneSNCData (Spec (.of K)) L).comap η).stratum (J.map e) =
      (polynomialSNCData K hr).stratum J := by
    rw [SNCData.stratum_def, SNCData.stratum_def, Finset.map_eq_image, Finset.iSup_finset_image]
    exact iSup_congr fun i ↦ iSup_congr fun _ ↦ hc i
  have hJ' := h (J.map e) hJ.map
  rwa [hs, Finset.card_map] at hJ'

/-- **Coordinate hyperplanes are relatively strict normal crossings** over any base ring. -/
theorem isRelativeStrictNormalCrossings_ofIdealTop_span_prod_X (n r : ℕ) (hr : r ≤ n) :
    (ofIdealTop
      ((Ideal.span {∏ i : Fin r, (X (Fin.castLE hr i) : MvPolynomial (Fin n) K)}).map
        (Scheme.ΓSpecIso (CommRingCat.of
          (MvPolynomial (Fin n) K))).inv.hom)).IsRelativeStrictNormalCrossings
      (Spec.map (CommRingCat.ofHom (C : K →+* MvPolynomial (Fin n) K))) := by
  have hs : Smooth (Spec.algebraMap K (MvPolynomial (Fin n) K)) := by
    let η : Spec (.of (MvPolynomial (Fin n) K)) ⟶ 𝔸(ULift.{u} (Fin n); Spec (.of K)) :=
      (specMvPolynomialIsoAffineSpaceULift K (Fin n)).hom.left
    have : IsIso η :=
      inferInstanceAs (IsIso (specMvPolynomialIsoAffineSpaceULift K (Fin n)).hom.left)
    rw [← specMvPolynomialIsoAffineSpaceULift_hom_left_over K (Fin n)]
    exact (inferInstance : Smooth (η ≫ 𝔸(ULift.{u} (Fin n); Spec (.of K)) ↘ Spec (.of K)))
  rw [Spec.algebraMap, MvPolynomial.algebraMap_eq] at hs
  rw [isRelativeStrictNormalCrossings_iff]
  refine ⟨hs, polynomialSNCData K hr, ?_, isRelativeTransverse_polynomialSNCData K hr⟩
  simp only [SNCData.divisor_def, polynomialSNCData, ofIdealSpec, ← ofIdealTop_prod,
    Ideal.map_span, Set.image_singleton, Ideal.prod_span_singleton, ← map_prod]
  have hprod : (∏ i : ULift.{u} (Fin r), (X (Fin.castLE hr i.down) : MvPolynomial (Fin n) K)) =
      ∏ i : Fin r, X (Fin.castLE hr i) :=
    Fintype.prod_equiv Equiv.ulift _ _ fun _ ↦ rfl
  rw [hprod]

end AlgebraicGeometry.AffineSpace
