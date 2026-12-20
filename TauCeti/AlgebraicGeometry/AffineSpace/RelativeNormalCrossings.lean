/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.NormalCrossings.Relative
public import TauCeti.AlgebraicGeometry.AffineSpace.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.CategoryTheory.Comma.Over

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
noncomputable abbrev modelSNCData (n r : ℕ) (hr : r ≤ n) :
    (Spec (.of (MvPolynomial (Fin n) K))).SNCData where
  ι := ULift.{u} (Fin r)
  comp i := ofIdealSpec (R := .of (MvPolynomial (Fin n) K)) (Ideal.span {X (Fin.castLE hr i.down)})

@[simp] theorem modelSNCData_comp (n r : ℕ) (hr : r ≤ n) (i : ULift.{u} (Fin r)) :
    (modelSNCData K n r hr).comp i =
      ofIdealSpec (R := .of (MvPolynomial (Fin n) K)) (Ideal.span {X (Fin.castLE hr i.down)}) :=
  rfl

theorem card_modelSNCData (n r : ℕ) (hr : r ≤ n) :
    Fintype.card (modelSNCData K n r hr).ι = r := by
  simp [modelSNCData]

/-- The divisor of the polynomial model is cut out by the product of its coordinates. -/
theorem divisor_modelSNCData (n r : ℕ) (hr : r ≤ n) :
    (modelSNCData K n r hr).divisor = ofIdealTop
      ((Ideal.span {∏ i : Fin r, (X (Fin.castLE hr i) : MvPolynomial (Fin n) K)}).map
        (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin n) K))).inv.hom) := by
  rw [← Equiv.prod_comp (Equiv.ulift : ULift.{u} (Fin r) ≃ Fin r)
    (fun i ↦ (X (Fin.castLE hr i) : MvPolynomial (Fin n) K))]
  simp only [SNCData.divisor_def, ofIdealSpec, ← ofIdealTop_prod,
    ← Ideal.prod_span_singleton, Ideal.map_finset_prod, Equiv.ulift_apply]

/-- The polynomial coordinate branches are relatively transverse over the coefficient ring. -/
theorem isRelativeTransverse_modelSNCData (n r : ℕ) (hr : r ≤ n) :
    (modelSNCData K n r hr).IsRelativeTransverse
      (Spec.map (CommRingCat.ofHom (C : K →+* MvPolynomial (Fin n) K))) := by
  let emb : Fin r ↪ ULift.{u} (Fin n) :=
    (Fin.castLEEmb hr).trans Equiv.ulift.symm.toEmbedding
  let L := Finset.univ.map emb
  let η : Spec (.of (MvPolynomial (Fin n) K)) ⟶ 𝔸(ULift.{u} (Fin n); Spec (.of K)) :=
    (specMvPolynomialIsoAffineSpaceULift K (Fin n)).hom.left
  have hw : η ≫ 𝔸(ULift.{u} (Fin n); Spec (.of K)) ↘ Spec (.of K) =
      Spec.algebraMap K (MvPolynomial (Fin n) K) :=
    Over.w (specMvPolynomialIsoAffineSpaceULift K (Fin n)).hom
  have : IsIso η := inferInstanceAs (IsIso (specMvPolynomialIsoAffineSpaceULift K (Fin n)).hom.left)
  have h := (isRelativeTransverse_coordHyperplaneSNCData (Spec (.of K)) L).comap η
  rw [hw, Spec.algebraMap, MvPolynomial.algebraMap_eq, SNCData.isRelativeTransverse_iff] at h
  let e : (modelSNCData K n r hr).ι ↪ L :=
    Function.Embedding.codRestrict (↑L) (Equiv.ulift.toEmbedding.trans emb)
      (fun i ↦ Finset.mem_map_of_mem emb (Finset.mem_univ _))
  have hc (i : (modelSNCData K n r hr).ι) :
      ((coordHyperplaneSNCData (Spec (.of K)) L).comap η).comp (e i) =
        (modelSNCData K n r hr).comp i := by
    rw [SNCData.comp_comap, coordHyperplaneSNCData_comp, comap_coordHyperplane_eq_ofIdealTop]
    have he : η.appTop (coord (Spec (.of K)) (e i).val) =
        (Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) K))).inv (X (Fin.castLE hr i.down)) :=
      specMvPolynomialIsoAffineSpaceULift_hom_left_appTop_coord K (Fin n) (Fin.castLE hr i.down)
    rw [modelSNCData_comp]
    simp only [he, ofIdealSpec, Ideal.map_span, Set.image_singleton]
  rw [SNCData.isRelativeTransverse_iff]
  intro J hJ
  have hs : ((coordHyperplaneSNCData (Spec (.of K)) L).comap η).stratum (J.map e) =
      (modelSNCData K n r hr).stratum J := by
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
  have hs : Smooth (Spec.map (CommRingCat.ofHom (C : K →+* MvPolynomial (Fin n) K))) := by
    rw [HasRingHomProperty.Spec_iff (P := @Smooth), CommRingCat.hom_ofHom,
      ← MvPolynomial.algebraMap_eq, RingHom.smooth_algebraMap]
    infer_instance
  rw [isRelativeStrictNormalCrossings_iff]
  refine ⟨hs, modelSNCData K n r hr, ?_, isRelativeTransverse_modelSNCData K n r hr⟩
  rw [divisor_modelSNCData]

end AlgebraicGeometry.AffineSpace
