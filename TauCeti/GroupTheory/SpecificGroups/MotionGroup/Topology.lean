/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.MotionGroup.Basic
public import TauCeti.Topology.Algebra.Group.Semidirect.Product
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# The product topology on the Euclidean motion group

The rotation part acts continuously, making the semidirect product a topological group.
-/

public section

open scoped SemidirectProduct

namespace TauCeti.MotionGroup

/-- The action of the rotation parts is jointly continuous. -/
theorem continuous_rotationPart_apply {n : ℕ} :
    Continuous fun p : MotionGroup n × EuclideanSpace ℝ (Fin n) ↦
      (p.1.right : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin p.2 := by
  simp only [Matrix.toLpLin_apply]
  refine (PiLp.continuous_toLp 2 _).comp (Continuous.matrix_mulVec ?_ ?_)
  · exact continuous_subtypeVal.comp (SemidirectProduct.continuous_right.comp continuous_fst)
  · exact (PiLp.continuous_ofLp 2 _).comp continuous_snd

/-- The motion group is a topological group. -/
theorem isTopologicalGroup (n : ℕ) : IsTopologicalGroup (MotionGroup n) := by
  refine SemidirectProduct.isTopologicalGroup_of_continuous_action ?_
  simp only [rotationAction_apply, Matrix.toLpLin_apply]
  refine continuous_ofAdd.comp ((PiLp.continuous_toLp 2 _).comp
    (Continuous.matrix_mulVec (continuous_subtypeVal.comp continuous_fst) ?_))
  exact (PiLp.continuous_ofLp 2 _).comp (continuous_toAdd.comp continuous_snd)

end TauCeti.MotionGroup
