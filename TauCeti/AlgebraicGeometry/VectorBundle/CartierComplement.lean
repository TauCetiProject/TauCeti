/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.SchematicDensity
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
open Scheme.IdealSheafData (compl_support_mono)

universe u

/-- If the closed subscheme defined by `I` is contained in the effective Cartier divisor defined
by `I'`, then restriction from the complement of `I` to the complement of `I'` is faithful. -/
theorem pullback_homOfLE_faithful_of_isEffectiveCartier {X : Scheme.{u}}
    {I' I : X.IdealSheafData}
    (h : I' ≤ I) (hI' : I'.IsEffectiveCartier) :
    (pullback (X.homOfLE (compl_support_mono h))).Faithful := by
  have := hI'.quasiCompact_homOfLE_compl_support h
  have := hI'.isSchemeTheoreticallyDominant_homOfLE_compl_support h
  exact pullback_faithful_of_isSchemeTheoreticallyDominant _

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
