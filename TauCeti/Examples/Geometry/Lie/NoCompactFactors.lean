/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.SpecialLinear.NoCompactFactors
public import TauCeti.RepresentationTheory.SU2.LieGroup

/-!
# Compact factors of some Lie groups

* `SL₂(ℝ) × SL₂(ℝ)` has no compact factors.
* The compact group `SU(2)` has a compact factor, and so has `SL₂(ℝ) × SU(2)`, although its real
  rank `1` is positive (`TauCeti.Lie.groupRealRank_specialLinearGroup_two_prod_GLSpecialUnitary_two`
  in `TauCeti.Examples.Geometry.Lie.RealRank`).

## Main results

* `TauCeti.Lie.hasNoCompactFactors_specialLinearGroup_two_prod_self`: the group with no compact
  factors.
* `TauCeti.Lie.not_hasNoCompactFactors_GLSpecialUnitary_two`,
  `TauCeti.Lie.not_hasNoCompactFactors_specialLinearGroup_two_prod_GLSpecialUnitary_two`: the groups
  with a compact factor.
-/

public section

open LieAlgebra Matrix
open Matrix.SpecialLinearGroup (Model)
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace TauCeti.Lie

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

local notation "SL2" => SpecialLinearGroup (Fin 2) ℝ
local notation "I2" => 𝓘(ℝ, Model (Fin 2) ℝ)
local notation "SU2" => GLSpecialUnitary (Fin 2) ℂ
local notation "J2" => 𝓘(ℝ, LieSubalgebra.toSubmodule (GLSpecialUnitary.lieAlgebra (Fin 2) ℂ))

/-- `SL₂(ℝ) × SL₂(ℝ)` has no compact factors. -/
theorem hasNoCompactFactors_specialLinearGroup_two_prod_self :
    HasNoCompactFactors ((I2).prod I2) (SL2 × SL2) :=
  hasNoCompactFactors_prod_iff.mpr
    ⟨hasNoCompactFactors_specialLinearGroup _, hasNoCompactFactors_specialLinearGroup _⟩

/-- `SU(2)` has a compact factor. -/
theorem not_hasNoCompactFactors_GLSpecialUnitary_two : ¬ HasNoCompactFactors J2 SU2 := by
  rw [hasNoCompactFactors_iff_subsingleton_of_compactSpace]
  exact fun _ ↦ SU2.not_isLieAbelian_leftInvariantDerivation inferInstance

/-- `SL₂(ℝ) × SU(2)` has a compact factor, although its real rank `1` is positive. -/
theorem not_hasNoCompactFactors_specialLinearGroup_two_prod_GLSpecialUnitary_two :
    ¬ HasNoCompactFactors ((I2).prod J2) (SL2 × SU2) :=
  fun h ↦ not_hasNoCompactFactors_GLSpecialUnitary_two (hasNoCompactFactors_prod_iff.mp h).2

end TauCeti.Lie
