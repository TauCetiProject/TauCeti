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

open _root_.MvPolynomial in
/-- **Coordinate hyperplanes are relatively strict normal crossings** over any base ring. -/
theorem isRelativeStrictNormalCrossings_ofIdealTop_span_prod_X (n r : ℕ) (hr : r ≤ n) :
    (ofIdealTop
      ((Ideal.span {∏ i : Fin r, (X (Fin.castLE hr i) : MvPolynomial (Fin n) K)}).map
        (Scheme.ΓSpecIso (CommRingCat.of
          (MvPolynomial (Fin n) K))).inv.hom)).IsRelativeStrictNormalCrossings
      (Spec.map (CommRingCat.ofHom (C : K →+* MvPolynomial (Fin n) K))) := by
  let emb : Fin r ↪ ULift.{u} (Fin n) :=
    (Fin.castLEEmb hr).trans Equiv.ulift.symm.toEmbedding
  let e := AffineSpace.specMvPolynomialIsoAffineSpaceULift K (Fin n)
  let η : Spec (.of (MvPolynomial (Fin n) K)) ⟶ 𝔸(ULift.{u} (Fin n); Spec (.of K)) := e.hom.left
  have : IsIso η := inferInstanceAs (IsIso e.hom.left)
  have hw : η ≫ 𝔸(ULift.{u} (Fin n); Spec (.of K)) ↘ Spec (.of K) =
      Spec.algebraMap K (MvPolynomial (Fin n) K) :=
    specMvPolynomialIsoAffineSpaceULift_hom_left_over K (Fin n)
  have h := (AffineSpace.isRelativeStrictNormalCrossings_prod_coordHyperplane (Spec (.of K))
    (Finset.univ.map emb)).comap η
  rw [hw, Spec.algebraMap, MvPolynomial.algebraMap_eq,
    Finset.prod_map, comap_prod] at h
  have hcoord (i : Fin r) : η.appTop (AffineSpace.coord (Spec (.of K)) (emb i)) =
      (Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) K))).inv (X (Fin.castLE hr i)) :=
    AffineSpace.specMvPolynomialIsoAffineSpaceULift_hom_left_appTop_coord K (Fin n)
      (Fin.castLE hr i)
  simp only [AffineSpace.coordHyperplane_def, comap_ofIdealTop, Ideal.map_span,
    Set.image_singleton, hcoord, ← ofIdealTop_prod,
    Ideal.prod_span_singleton, ← map_prod] at h
  rw [Ideal.map_span, Set.image_singleton]
  exact h

end AlgebraicGeometry.AffineSpace
