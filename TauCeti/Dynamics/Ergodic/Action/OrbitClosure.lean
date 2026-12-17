/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Generation.Flows
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.MeasureTheory.Measure.Filter

/-!
# Orbit closure from separate tests on generating flows

Suppose that for each generating flow almost every point passes a test. The exceptional
set can depend on the flow. If the test asks whether a closed subgroup contains the
flow, one countable dense family suffices to conclude that almost every point passes
all the tests. This lets a single closed orbit account for the whole group.
-/

public section

open Set MeasureTheory MulAction

namespace Subgroup.GeneratedByFlows

variable {G X : Type*} [Group G] [TopologicalSpace G] [SecondCountableTopology G]
  {U : Subgroup G} {P : G → Prop} [MeasurableSpace X] {μ : Measure X}
  {C : X → Subgroup G → Prop}

/-- If each generating flow belongs almost everywhere to every candidate subgroup,
then almost everywhere all closed candidates contain the generated subgroup.
The exceptional set in the hypothesis may depend on the flow and on the time. -/
theorem ae_le_of_forall_ae_mem (hU : GeneratedByFlows U P)
    (h : ∀ u : ℝ → G, Continuous u → u 0 = 1 → (∀ s t, u (s + t) = u s * u t) →
      (∀ t, u t ∈ U ∧ P (u t)) → ∀ t, ∀ᵐ y ∂μ, ∀ J, C y J → u t ∈ J) :
    ∀ᵐ y ∂μ, ∀ J, C y J → IsClosed (J : Set G) → U ≤ J := by
  let S := {g : G | ∃ u : ℝ → G, Continuous u ∧ u 0 = 1 ∧
    (∀ s t, u (s + t) = u s * u t) ∧ (∀ t, u t ∈ U ∧ P (u t)) ∧ g ∈ range u}
  obtain ⟨D, hD, hDS, hs⟩ := TopologicalSpace.exists_countable_dense_subset S
  have hreg : ∀ᵐ y ∂μ, ∀ g ∈ D, ∀ J, C y J → g ∈ J := by
    rw [ae_ball_iff hD]
    intro g hg
    obtain ⟨u, hc, h₀, hm, hu, t, rfl⟩ := hDS hg
    exact h u hc h₀ hm hu t
  filter_upwards [hreg] with y hy J hJ hclosed
  rw [Subgroup.generatedByFlows_def.mp hU]
  exact (Subgroup.closure_le J).mpr
    (hs.trans (closure_minimal (fun g hg ↦ hy g hg J hJ) hclosed))

variable [TopologicalSpace X] [MulAction G X]

/-- Suppose almost every point admits a closed candidate whose orbit through the
initial point is closed and whose orbit through the test point lies in the orbit
closure. Separate tests along each generating flow give one candidate that
contains the full subgroup and realizes the orbit closure. -/
theorem exists_orbit_eq_closure [NeZero μ] (hU : GeneratedByFlows U P) (x : X)
    (hc : ∀ᵐ y ∂μ, ∃ J, C y J ∧ IsClosed (J : Set G) ∧ IsClosed (orbit J x) ∧
      orbit J y ⊆ _root_.closure (orbit U x))
    (h : ∀ u : ℝ → G, Continuous u → u 0 = 1 → (∀ s t, u (s + t) = u s * u t) →
      (∀ t, u t ∈ U ∧ P (u t)) → ∀ t, ∀ᵐ y ∂μ, ∀ J, C y J → u t ∈ J) :
    ∃ y J, C y J ∧ U ≤ J ∧ IsClosed (J : Set G) ∧ _root_.closure (orbit U x) = orbit J x := by
  obtain ⟨y, ⟨J, hJ, hj, ho, hs⟩, hy⟩ := (hc.and (hU.ae_le_of_forall_ae_mem h)).exists
  have hle := hy J hJ hj
  have hsub : _root_.closure (orbit U x) ⊆ orbit J x := by
    refine closure_minimal ?_ ho
    rintro _ ⟨a, rfl⟩
    exact ⟨⟨_, hle a.property⟩, rfl⟩
  have hmem : y ∈ orbit J x := hsub (hs (mem_orbit_self _))
  refine ⟨y, J, hJ, hle, hj, Subset.antisymm hsub ?_⟩
  rw [← orbit_eq_iff.mpr hmem]
  exact hs

end Subgroup.GeneratedByFlows
