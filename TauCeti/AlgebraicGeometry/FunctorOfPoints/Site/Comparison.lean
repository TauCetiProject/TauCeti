/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fppf
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Zariski.Basic
import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import TauCeti.RingTheory.RingHom.FaithfullyFlat

/-!
# Comparison of the algebraic affine topologies

On the affine site `(CommAlgCat R)ᵒᵖ`, every Zariski covering family is an fppf covering family:
a principal localization `A → A[1/f]` is flat and of finite presentation, and if the `fᵢ`
generate the unit ideal then `A → ∏ A[1/fᵢ]` is faithfully flat. Together with
`TauCeti.CommAlgCat.fppfTopologyAlgebraic_le_fpqcTopology` this gives the chain
`zariskiTopology R ≤ fppfTopologyAlgebraic R ≤ fpqcTopology R`.

## Main declarations

* `TauCeti.CommAlgCat.zariskiPrecoverage_le_fppfPrecoverageAlgebraic`: Zariski covering families
  are fppf covering families.
* `TauCeti.CommAlgCat.zariskiTopology_le_fppfTopologyAlgebraic`: every Zariski cover is an fppf
  cover.
* `TauCeti.CommAlgCat.affineTopology_le`: the chain of the three algebraic affine topologies.
-/

public section

open CategoryTheory Opposite

universe u

namespace TauCeti.CommAlgCat

open _root_.CommAlgCat

variable (R : Type u) [CommRing R]

/-- Every Zariski covering family on `(CommAlgCat R)ᵒᵖ` is an algebraic fppf covering family. -/
theorem zariskiPrecoverage_le_fppfPrecoverageAlgebraic :
    zariskiPrecoverage R ≤ fppfPrecoverageAlgebraic R := by
  intro X S hS
  obtain ⟨n, f, hf, rfl⟩ := (mem_zariskiPrecoverage_iff).mp hS
  rw [principalLocalizationPresieve_eq_ofArrows, ofArrows_mem_fppfPrecoverageAlgebraic_iff]
  -- The ring map of each localization arrow is the algebra map to the localization.
  have hloc (i : Fin n) : (principalLocalizationMap X.unop (f i)).hom.toRingHom =
      algebraMap X.unop (Localization.Away (f i)) :=
    RingHom.ext (principalLocalizationMap_hom_apply X.unop (f i))
  simp only [Quiver.Hom.unop_op, hloc]
  exact ⟨RingHom.FaithfullyFlat.pi_algebraMap_localizationAway f hf, fun i ↦
    RingHom.finitePresentation_algebraMap.mpr (IsLocalization.Away.finitePresentation (f i))⟩

/-- **Every Zariski cover is an fppf cover.** -/
theorem zariskiTopology_le_fppfTopologyAlgebraic :
    zariskiTopology R ≤ fppfTopologyAlgebraic R := by
  rw [zariskiTopology_def, fppfTopologyAlgebraic_def]
  exact Precoverage.toGrothendieck_mono (zariskiPrecoverage_le_fppfPrecoverageAlgebraic R)

/-- The native affine topologies have the expected refinement order:
`zariskiTopology R ≤ fppfTopologyAlgebraic R ≤ fpqcTopology R`. -/
theorem affineTopology_le :
    zariskiTopology R ≤ fppfTopologyAlgebraic R ∧ fppfTopologyAlgebraic R ≤ fpqcTopology R :=
  ⟨zariskiTopology_le_fppfTopologyAlgebraic R, fppfTopologyAlgebraic_le_fpqcTopology R⟩

end TauCeti.CommAlgCat
