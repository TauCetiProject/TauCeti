/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Contraction.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus
import TauCeti.AlgebraicGeometry.Descent.Contraction
public import TauCeti.AlgebraicGeometry.IdealSheaf.IsoLocus

/-!
# Contractions with singleton centre

The centre determines the isomorphism locus. If the centre is a singleton, the fibres
are determined by the preimage of that point. Consequently two contractions with singleton
centres and the same exceptional set have canonically isomorphic targets.
-/

public section

open CategoryTheory TopologicalSpace TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

universe u

/-- Two contractions with singleton centres and the same exceptional set have targets unique up
to a unique isomorphism identifying the contractions. -/
theorem existsUnique_iso_of_isContraction {X Y₁ Y₂ : Scheme.{u}}
    (c₁ : X ⟶ Y₁) (c₂ : X ⟶ Y₂) [IsContraction c₁] [IsContraction c₂]
    {q₁ : Y₁} {q₂ : Y₂} (hc₁ : c₁.centre = {q₁}) (hc₂ : c₂.centre = {q₂})
    (hfib : c₁ ⁻¹' {q₁} = c₂ ⁻¹' {q₂}) :
    ∃! e : Y₁ ≅ Y₂, c₁ ≫ e.hom = c₂ := by
  apply existsUnique_iso_of_universallyClosed c₁ c₂
    (fun U ↦ IsContraction.isIso_app U) (fun U ↦ IsContraction.isIso_app U)
  intro x y
  rw [c₁.apply_eq_iff_of_centre_eq_singleton hc₁, c₂.apply_eq_iff_of_centre_eq_singleton hc₂, hfib]


end AlgebraicGeometry.Scheme.Hom
