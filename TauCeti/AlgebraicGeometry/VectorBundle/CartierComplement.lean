/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.SchematicDensity
import TauCeti.AlgebraicGeometry.Morphisms.QuasiCompact
import TauCeti.AlgebraicGeometry.VectorBundle.Pullback

/-!
# Restriction of vector bundles to effective Cartier complements

Restricting finite locally free sheaves from the complement of a closed subscheme to the
complement of an effective Cartier divisor containing it is faithful.
-/

public section

open CategoryTheory

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry

universe u

/-- Restriction from any open containing the complement of an effective Cartier divisor
to that complement is faithful. -/
theorem pullback_homOfLE_faithful_of_isEffectiveCartier {X : Scheme.{u}}
    {I' : X.IdealSheafData} {V : X.Opens}
    (h : I'.support.compl ≤ V) (hI' : I'.IsEffectiveCartier) :
    (pullback (X.homOfLE h)).Faithful := by
  have : IsAffineHom (Scheme.Opens.ι I'.support.compl) :=
    I'.isAffineHom_support_compl_ι_of_locallyPrincipal hI'.locallyPrincipal
  have := hI'.isSchemeTheoreticallyDominant_homOfLE_compl_support h
  infer_instance

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
