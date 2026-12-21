/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.NormalCrossings.Relative
public import TauCeti.AlgebraicGeometry.SmoothPair.AlgebraicChart.StrictNormalCrossings
public import TauCeti.AlgebraicGeometry.AffineSpace.RelativeNormalCrossings
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom

/-!
# Relative transversality of the branches of an algebraic chart

For an étale coordinate chart over a field, each nonempty selection of boundary components
cuts out a smooth stratum of the expected relative codimension. The proof compares the
specified components and all their intersections with the coordinate strata of affine space.

## References

* A. J. de Jong, *Smoothness, semi-stability and alterations*, Publ. Math. IHÉS 83 (1996), 2.4.
-/

public section

namespace TauCeti.SmoothPair

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
  _root_.AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace AlgebraicChart

open CategoryTheory

variable {K : Type u} [Field K] {R : CommRingCat.{u}} {σ : K →+* R} {I : Ideal R}
  (c : AlgebraicChart K σ I)

/-- The coordinate ring map induces an étale morphism on spectra. -/
instance : Etale (Spec.map (CommRingCat.ofHom c.coord)) :=
  (HasRingHomProperty.Spec_iff (P := @Etale.{u})).mpr c.etale

/-- The chart components are the inverse images of the polynomial coordinate branches. -/
@[simp] theorem comap_modelSNCData :
    (AffineSpace.modelSNCData K c.n c.r c.le).comap (Spec.map (CommRingCat.ofHom c.coord)) =
      c.sncData := by
  -- Reduce the target ring and the rebundled codomain of `ofHom` to the same constructor.
  cases R
  unfold AffineSpace.modelSNCData SNCData.comap sncData
  congr 1
  funext i
  rw [comap_ofIdealSpec, Ideal.map_span, Set.image_singleton, c.boundaryCoord_def]
  simp only [CommRingCat.hom_ofHom, ofIdealSpec]

/-- **The coordinate hyperplanes of a chart are relatively transverse over the ground field.** -/
theorem isRelativeTransverse_sncData :
    c.sncData.IsRelativeTransverse (Spec.map (CommRingCat.ofHom σ)) := by
  have h := (AffineSpace.isRelativeTransverse_modelSNCData K c.n c.r c.le).comap
    (Spec.map (CommRingCat.ofHom c.coord))
  rw [c.comap_modelSNCData, ← Spec.map_comp, ← CommRingCat.ofHom_comp, c.coord_comp_C] at h
  exact h

/-- **The boundary of an algebraic normal crossings chart is a relative strict normal crossings
divisor** over `Spec K`: it is the étale pullback of the product of the first `r` coordinate
hyperplanes of affine `n`-space over `Spec K`. -/
theorem isRelativeStrictNormalCrossings {K : Type u} [Field K] {R : CommRingCat.{u}}
    {σ : K →+* R} {I : Ideal R} (c : AlgebraicChart K σ I) :
    (ofIdealTop (I.map (Scheme.ΓSpecIso R).inv.hom)).IsRelativeStrictNormalCrossings
      (Spec.map (CommRingCat.ofHom σ)) := by
  let e := AffineSpace.specMvPolynomialIsoAffineSpaceULift K (Fin c.n)
  let η : Spec (.of (MvPolynomial (Fin c.n) K)) ⟶ 𝔸(ULift.{u} (Fin c.n); Spec (.of K)) :=
    e.hom.left
  have : IsIso η := (Over.forget _).map_isIso e.hom
  let ψ : Spec R ⟶ 𝔸(ULift.{u} (Fin c.n); Spec (.of K)) :=
    Spec.map (CommRingCat.ofHom c.coord) ≫ η
  have : Etale ψ := by unfold ψ; infer_instance
  have hover : ψ ≫ 𝔸(ULift.{u} (Fin c.n); Spec (.of K)) ↘ Spec (.of K) =
      Spec.map (CommRingCat.ofHom σ) := by
    have he : η ≫ 𝔸(ULift.{u} (Fin c.n); Spec (.of K)) ↘ Spec (.of K) =
        Spec.algebraMap K (MvPolynomial (Fin c.n) K) := Over.w e.hom
    unfold ψ
    rw [Category.assoc, he, Spec.algebraMap, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext c.coord_C
  let idx : Fin c.r ↪ ULift.{u} (Fin c.n) :=
    ⟨fun i ↦ .up (Fin.castLE c.le i),
      fun _ _ h ↦ Fin.castLE_injective c.le (congrArg ULift.down h)⟩
  have hidx (i : Fin c.r) : idx i = .up (Fin.castLE c.le i) := rfl
  have hbase := (AffineSpace.isRelativeStrictNormalCrossings_prod_coordHyperplane
    (Spec (.of K)) (Finset.univ.map idx)).comap ψ
  rw [hover] at hbase
  have hdiv :
      (∏ i ∈ Finset.univ.map idx, AffineSpace.coordHyperplane (Spec (.of K)) i).comap ψ =
      ofIdealTop (I.map (Scheme.ΓSpecIso R).inv.hom) := by
    rw [← c.divisor_sncData, SNCData.divisor_def, comap_prod, Finset.prod_map]
    refine Fintype.prod_equiv Equiv.ulift.symm
      (fun i ↦ (AffineSpace.coordHyperplane (Spec (.of K)) (idx i)).comap ψ)
      c.sncData.comp fun i ↦ ?_
    refine Eq.trans ?_ (c.sncData_comp (Equiv.ulift.symm i)).symm
    simp only [AffineSpace.coordHyperplane_def, comap_ofIdealTop, Ideal.map_span,
      Set.image_singleton, Equiv.ulift_symm_apply, ULift.down_up]
    congr 2
    unfold ψ
    rw [hidx, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    have hcoord := congrArg (fun z ↦ (Spec.map (CommRingCat.ofHom c.coord)).appTop z)
      (AffineSpace.specMvPolynomialIsoAffineSpaceULift_hom_left_appTop_coord K (Fin c.n)
        (Fin.castLE c.le i))
    rw [Spec.map_appTop_ΓSpecIso_inv] at hcoord
    rw [boundaryCoord_def]
    exact congrArg (fun z ↦ ({z} : Set _)) hcoord
  exact hdiv ▸ hbase

end AlgebraicChart

end TauCeti.SmoothPair
