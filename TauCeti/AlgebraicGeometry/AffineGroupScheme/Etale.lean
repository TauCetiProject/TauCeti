/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec

/-!
# Étale affine group schemes

This file compares étaleness of a commutative Hopf algebra over its base with étaleness of the
structural morphism of its Hopf spectrum, as `TauCeti.moduleFlat_iff_flat_hopfSpec` does for
flatness and `TauCeti.algebraSmooth_iff_smooth_hopfSpec` does for smoothness.

## Main declarations

* `TauCeti.algebraEtale_iff_etale_hopfSpec`: a commutative Hopf algebra is étale over its base
  exactly when the structural morphism of its Hopf spectrum is étale.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry

universe u

namespace TauCeti

/-- A commutative Hopf algebra is étale over its base exactly when the structural morphism of its
Hopf spectrum is étale. -/
theorem algebraEtale_iff_etale_hopfSpec
    (R : Type u) [CommRing R] (H : CommHopfAlgCat.{u} R) :
    Algebra.Etale R H ↔
      Etale (((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj (op H)).X.hom) := by
  rw [morphismProperty_hopfSpec_obj_X_hom_iff (P := @Etale) R H,
    HasRingHomProperty.Spec_iff (P := @Etale)]
  exact RingHom.etale_algebraMap.symm

end TauCeti
