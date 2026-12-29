/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Units
public import TauCeti.Topology.Algebra.Group.Subgroup.InnerLimit
public import TauCeti.Topology.Algebra.Module.InnerLimitOfSelections

/-!
# Lie algebras of inner limits of subgroups

For a family of subgroups, every limit of a selection of tangent vectors belongs
to the Lie algebra of the identity component of the inner limit. This gives a
lower bound for the Lie dimension when the selections have independent limits.
-/

public section

open Filter

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] TauCeti.normedAlgebraRatOfReal

/-- A limit of tangent vectors is tangent to the identity component of the inner
limit of the subgroups. The subgroups need not be closed or connected. -/
theorem Filter.innerLimitOfSelections_linearLieSubalgebra_le {A ι : Type*}
    [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] (l : Filter ι)
    (H : ι → Subgroup Aˣ) :
    innerLimitOfSelections l (fun i ↦ (H i).linearLieSubalgebra.toSubmodule) ≤
      (Subgroup.innerLimit l H).ambientConnectedComponentOfOne.linearLieSubalgebra.toSubmodule := by
  have := FiniteDimensional.completeSpace ℝ A
  intro x hx
  obtain ⟨f, hf, ht⟩ := mem_innerLimitOfSelections_iff.mp hx
  have h : x ∈ (Subgroup.innerLimit l H).linearLieAlgebra := by
    apply Subgroup.mem_linearLieAlgebra_iff.mpr
    intro t
    refine Subgroup.mem_innerLimit_of_tendsto ?_
      (TauCeti.continuous_expUnit.continuousAt.tendsto.comp (ht.const_smul t))
    filter_upwards [hf] with i hi
    exact Subgroup.mem_linearLieSubalgebra_iff_forall_expUnit_smul_mem.mp hi t
  rw [LieSubalgebra.mem_toSubmodule, Subgroup.mem_linearLieSubalgebra_iff_forall_expUnit_smul_mem]
  exact fun t ↦ Subgroup.expUnit_mem_ambientConnectedComponentOfOne
    (Subgroup.smul_mem_linearLieAlgebra t h)
