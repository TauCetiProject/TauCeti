/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import TauCeti.AlgebraicTopology.SemilocallySimplyConnected.Basic
public import TauCeti.Geometry.Lie.SpecialLinear.RealRank
public import TauCeti.RepresentationTheory.SU2.LieGroup
import TauCeti.Algebra.Lie.Orthogonal.Killing
import TauCeti.Geometry.Manifold.Topology

/-!
# Real ranks of some Lie groups

This file computes the real rank `TauCeti.Lie.groupRealRank` of small semisimple Lie groups from the
real rank `r` of `SL_{r+1}(ℝ)` and the invariance properties of the real rank.

* `SL₂(ℝ) × SL₂(ℝ)` has real rank `2`, although its two factors have real rank `1`, and `SL₃(ℝ)` has
  real rank `2`. So both have higher rank.
* The compact group `SU(2)` has real rank `0`, and `SL₂(ℝ) × SU(2)` has real rank `1`: a compact
  factor does not contribute.
* `PSL_{r+1}(ℝ)` and the universal cover of `SL_{r+1}(ℝ)` have the same real rank `r` as
  `SL_{r+1}(ℝ)`. For `r = 1` they are `PSL₂(ℝ)` and the universal cover of `SL₂(ℝ)`, of real
  rank `1`.

## Main results

* `TauCeti.Lie.groupRealRank_specialLinearGroup_two_prod_self`,
  `TauCeti.Lie.isHigherRank_specialLinearGroup_two_prod_self`: the case of `SL₂(ℝ) × SL₂(ℝ)`.
* `TauCeti.Lie.isHigherRank_specialLinearGroup_three`: `SL₃(ℝ)` has higher rank.
* `TauCeti.Lie.groupRealRank_specialUnitaryGroup_two`: `SU(2)` has real rank `0`.
* `TauCeti.Lie.groupRealRank_specialLinearGroup_two_prod_specialUnitaryGroup_two`:
  `SL₂(ℝ) × SU(2)` has real rank `1`.
* `TauCeti.Lie.groupRealRank_projectiveSpecialLinearGroup`: `PSL_{r+1}(ℝ)` has real rank `r`.
* `TauCeti.Lie.groupRealRank_universalCover_specialLinearGroup`: the universal cover of
  `SL_{r+1}(ℝ)` has real rank `r`.
-/

public section

open LieAlgebra Matrix Matrix.SpecialLinearGroup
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

/-- `SL₂(ℝ) × SL₂(ℝ)` has real rank `2`, the sum of the real ranks `1` of its factors. -/
theorem groupRealRank_specialLinearGroup_two_prod_self :
    groupRealRank ((I2).prod I2) (SL2 × SL2) = 2 := by
  rw [groupRealRank_prod I2 SL2 I2 SL2, groupRealRank_eq 1]

/-- `SL₂(ℝ) × SL₂(ℝ)` has higher rank. -/
theorem isHigherRank_specialLinearGroup_two_prod_self :
    IsHigherRank ((I2).prod I2) (SL2 × SL2) :=
  isHigherRank_iff.mpr groupRealRank_specialLinearGroup_two_prod_self.ge

/-- `SL₃(ℝ)` has higher rank: its real rank is `2`. -/
theorem isHigherRank_specialLinearGroup_three :
    IsHigherRank 𝓘(ℝ, Model (Fin 3) ℝ) (SpecialLinearGroup (Fin 3) ℝ) :=
  (Matrix.SpecialLinearGroup.isHigherRank_iff 2).mpr le_rfl

/-- The compact group `SU(2)` has real rank `0`. -/
theorem groupRealRank_specialUnitaryGroup_two : groupRealRank J2 SU2 = 0 :=
  groupRealRank_eq_zero_of_compactSpace J2 SU2

/-- The Lie algebra of `SU(2)` is semisimple, being isomorphic to `𝔰𝔬(3)`. -/
instance isSemisimple_leftInvariantDerivation_specialUnitaryGroup_two :
    IsSemisimple ℝ (LeftInvariantDerivation J2 SU2) :=
  have := hasTrivialRadical_so (K := ℝ) (l := Fin 3) (by simp)
  have := (SU2.nativeLieEquivSoThree.symm).isKilling
  inferInstance

/-- `SL₂(ℝ) × SU(2)` has real rank `1`: the compact factor does not contribute. -/
theorem groupRealRank_specialLinearGroup_two_prod_specialUnitaryGroup_two :
    groupRealRank ((I2).prod J2) (SL2 × SU2) = 1 := by
  rw [groupRealRank_prod I2 SL2 J2 SU2, groupRealRank_eq 1, groupRealRank_specialUnitaryGroup_two]

/-- `PSL_{r+1}(ℝ)` has real rank `r`, for any Lie group structure that induces its topology as a
quotient of `SL_{r+1}(ℝ)`. -/
theorem groupRealRank_projectiveSpecialLinearGroup (r : ℕ) {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [ChartedSpace H (ProjectiveSpecialLinearGroup (Fin (r + 1)) ℝ)]
    [LieGroup I ∞ (ProjectiveSpecialLinearGroup (Fin (r + 1)) ℝ)] :
    groupRealRank I (ProjectiveSpecialLinearGroup (Fin (r + 1)) ℝ) = r := by
  have : Finite (Subgroup.center (SpecialLinearGroup (Fin (r + 1)) ℝ)) :=
    .of_equiv _ (center_equiv_rootsOfUnity' (n := Fin (r + 1)) (R := ℝ) 0).symm.toEquiv
  rw [groupRealRank_quotient 𝓘(ℝ, Model (Fin (r + 1)) ℝ) I _ (Set.toFinite _).isDiscrete,
    groupRealRank_eq]

section UniversalCover

/-- `SL_{r+1}(ℝ)` is locally path connected, being a manifold. -/
local instance locallyPathConnectedSpace_specialLinearGroup (r : ℕ) :
    LocallyPathConnectedSpace (SpecialLinearGroup (Fin (r + 1)) ℝ) :=
  𝓘(ℝ, Model (Fin (r + 1)) ℝ).locallyPathConnectedSpace_of_chartedSpace _

/-- `SL_{r+1}(ℝ)` is semilocally simply connected, being a manifold. -/
local instance semilocallySimplyConnectedSpace_specialLinearGroup (r : ℕ) :
    SemilocallySimplyConnectedSpace (SpecialLinearGroup (Fin (r + 1)) ℝ) :=
  𝓘(ℝ, Model (Fin (r + 1)) ℝ).semilocallySimplyConnectedSpace _

/-- The universal cover of `SL_{r+1}(ℝ)` has real rank `r`. -/
theorem groupRealRank_universalCover_specialLinearGroup (r : ℕ) :
    groupRealRank 𝓘(ℝ, Model (Fin (r + 1)) ℝ)
      (UniversalCover (1 : SpecialLinearGroup (Fin (r + 1)) ℝ)) = r := by
  rw [groupRealRank_universalCover, groupRealRank_eq]

end UniversalCover

end TauCeti.Lie
