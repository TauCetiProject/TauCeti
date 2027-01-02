/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Restriction

/-!
# Restriction on polynomial projective space

Epimorphic projective restriction gives epimorphic closed family restriction on polynomial
projective space, even for infinitely many variables.
-/

public section

open CategoryTheory AlgebraicGeometry MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

universe u v

namespace HomogeneousIdeal

open Scheme.Modules TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

variable {R : Type (max u v)} [CommRing R] {σ : Type v}

local notation "𝒜" => MvPolynomial.homogeneousSubmodule σ R

/-- On polynomial projective space the standard coordinate cover identifies the two
section restrictions, so epimorphic projective restriction implies epimorphic restriction
to the closed family. -/
instance epi_closedFamilySectionRestriction_mvPolynomial (K : HomogeneousIdeal 𝒜) (d : ℤ)
    [Epi (K.projRestriction d)] :
    Epi (K.projι.ker.closedFamilySectionRestriction
      (IsPullback.of_id_fst (f := Proj.toSpecCoeff 𝒜)).toCommSq (Proj.twistingSheaf 𝒜 d)) :=
  have hiso := Proj.isIso_pullbackTwistingSheafMap K.quotientGradingMk
    (irrelevant_le_map_of_surjective _ K.quotientGradingMk_surjective) X X_mem_homogeneousSubmodule
    (Proj.iSup_basicOpen_X_eq_top R σ) d
  (K.epi_closedFamilySectionRestriction_iff_epi_projRestriction d hiso).mpr inferInstance

end HomogeneousIdeal
