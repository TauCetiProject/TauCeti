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
  let hle := compl_support_mono h
  let j := X.homOfLE hle
  let I'' := I'.comap (Scheme.Opens.ι I.support.compl)
  have hI'' : I''.IsEffectiveCartier := hI'.comap (Scheme.Opens.ι I.support.compl)
  have hU : I''.support.compl = Scheme.Opens.ι I.support.compl ⁻¹ᵁ I'.support.compl :=
    I'.compl_support_comap (Scheme.Opens.ι I.support.compl)
  have : IsAffineHom (Scheme.Opens.ι I''.support.compl) :=
    I''.isAffineHom_support_compl_ι_of_locallyPrincipal hI''.locallyPrincipal
  have : IsSchemeTheoreticallyDominant (Scheme.Opens.ι I''.support.compl) :=
    hI''.isSchemeTheoreticallyDominant_support_compl_ι
  have hRange : Set.range j = Set.range (Scheme.Opens.ι I''.support.compl) := by
    rw [Scheme.Opens.range_ι]
    exact congrArg SetLike.coe ((X.opensRange_homOfLE hle).trans hU.symm)
  let e := IsOpenImmersion.isoOfRangeEq j (Scheme.Opens.ι I''.support.compl) hRange
  have hj_eq : j = e.hom ≫ Scheme.Opens.ι I''.support.compl :=
    (IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hRange).symm
  have : QuasiCompact j := by rw [hj_eq]; infer_instance
  have : IsSchemeTheoreticallyDominant j := by rw [hj_eq]; infer_instance
  exact pullback_faithful_of_isSchemeTheoreticallyDominant j

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
