/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.ExpandingAction
import TauCeti.Dynamics.Ergodic.MeasurePreserving.Coupling
import TauCeti.Topology.Algebra.GroupAction.CompactSupport

/-!
# Uniqueness from a coupling on contracting orbits

Suppose two invariant measures are the marginals of one finite measure.
If the coupled points lie almost surely on one contracting orbit, every
continuous test of compact support has the same integral on both marginals.
Consequently the marginals satisfy `μ = ν`.
-/

public section

open MeasureTheory Filter MulAction
open scoped Topology

namespace TauCeti

variable {X Ω : Type*} [MeasurableSpace X] [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [MeasurableSpace Ω] {π : Measure Ω} [IsFiniteMeasure π] {μ ν : Measure X} {f g : Ω → X}

variable {V : Type*} [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
  [MulAction V X] [ContinuousSMul V X]

/-- Two invariant measures are equal if they are the marginals of a finite coupling
whose paired points almost surely lie on one contracting orbit. -/
theorem ExpandingAction.eq_of_orbit_coupling (A : ExpandingAction μ V)
    (hν : MeasurePreserving A.T ν ν) (hf : MeasurePreserving f π μ)
    (hg : MeasurePreserving g π ν) (ho : ∀ᵐ p ∂π, g p ∈ orbit V (f p)) : μ = ν := by
  apply MeasurePreserving.eq_of_coupling_of_tendsto A.preserving_symm
    (MeasurePreserving.symm A.T hν) hf hg
  intro H
  filter_upwards [ho] with p hp
  obtain ⟨v, hv⟩ := hp
  rw [← hv]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht := H.hasCompactSupport.tendstoUniformly_comp_smul H.continuous (1 : V)
  filter_upwards [(A.contracting v).eventually (Metric.tendstoUniformly_iff.mp ht ε hε)]
    with n hn
  rw [iterate_smul_of_equivariant A.equivariant_symm]
  simpa only [Real.dist_eq, sub_zero, one_smul, abs_sub_comm] using hn (A.T.symm^[n] (f p))

end TauCeti
