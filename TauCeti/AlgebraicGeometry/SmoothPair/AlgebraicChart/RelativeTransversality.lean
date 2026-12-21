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
  have hs : Smooth (Spec.map (CommRingCat.ofHom σ)) := by
    rw [← c.coord_comp_C, CommRingCat.ofHom_comp, Spec.map_comp]
    have : Smooth (Spec.map (CommRingCat.ofHom (MvPolynomial.C :
        K →+* MvPolynomial (Fin c.n) K))) := by
      exact (HasRingHomProperty.Spec_iff (P := @Smooth.{u})).mpr
        (by change RingHom.Smooth (algebraMap K (MvPolynomial (Fin c.n) K))
            exact RingHom.smooth_algebraMap.mpr inferInstance)
    infer_instance
  rw [isRelativeStrictNormalCrossings_iff]
  exact ⟨hs, c.sncData, c.divisor_sncData.symm, c.isRelativeTransverse_sncData⟩

end AlgebraicChart

end TauCeti.SmoothPair
