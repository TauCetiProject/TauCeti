/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.ProperAction
public import TauCeti.Topology.MetricSpace.IsometricSMul
public import TauCeti.Topology.MetricSpace.Orbit.Quotient

import Mathlib.Topology.Covering.Quotient
import TauCeti.Analysis.Complex.Fuchsian.ProperAction
import TauCeti.Topology.Algebra.ConstMulAction.TorsionFree
import TauCeti.Topology.MetricSpace.Orbit.StabilizerBall.Quotient

/-!
# Local isometry of Fuchsian quotient projections

For a discrete torsion-free subgroup of `PSL(2, ℝ)`, each orbit in the upper half-plane
is a discrete fiber of the quotient covering and each point has trivial stabilizer.
The small-ball theorem for stabilizer quotients therefore applies to the orbit projection.

`TauCeti.Fuchsian.exists_isometry_domRestrict_ball_quotientMk` gives a ball about each point
on which the quotient projection is an isometry.
-/

public section

open Metric MulAction Set Topology UpperHalfPlane
open scoped MatrixGroups

namespace TauCeti.Fuchsian

/-- The orbit projection of a discrete torsion-free subgroup of `PSL(2, ℝ)` is isometric on
some open ball of positive radius about each point in the upper half-plane. -/
theorem exists_isometry_domRestrict_ball_quotientMk
    {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ] [IsMulTorsionFree Γ] (x : ℍ) :
    ∃ r > 0, Isometry ((ball x r).domRestrict (Quotient.mk (orbitRel Γ ℍ))) := by
  let : IsCancelSMul Γ ℍ := ProperlyDiscontinuousSMul.isCancelSMul_of_isMulTorsionFree
  have hq := isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := Γ) (E := ℍ)
  have hcov : IsCoveringMap (Quotient.mk (orbitRel Γ ℍ)) := hq.isCoveringMap
  have hset :
      (Quotient.mk (orbitRel Γ ℍ)) ⁻¹' {(⟦x⟧ : orbitRel.Quotient Γ ℍ)} = orbit Γ x :=
    Set.ext fun _ ↦ hq.apply_eq_iff_mem_orbit
  have horbit : IsDiscrete (orbit Γ x) := hset ▸ isDiscrete_iff_discreteTopology.mpr
    (hcov (⟦x⟧ : orbitRel.Quotient Γ ℍ)).discreteTopology_fiber
  exact exists_isometry_domRestrict_ball_quotientMk_of_isDiscrete Γ x horbit
    (IsCancelSMul.stabilizer_eq_bot x)

end TauCeti.Fuchsian
