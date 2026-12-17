/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Generation.Flows
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.MeasureTheory.Measure.Filter
import TauCeti.GroupTheory.GroupAction.Orbit.Basic

/-!
# Orbit closure from separate tests on generating flows

The first two results apply to any generating set. The exceptional
set can depend on the generator. If the test asks whether a closed subgroup contains a
flow, one countable dense family suffices to conclude that almost every point passes
all the tests. This lets a single closed orbit account for the whole group.
-/

public section

open Set MeasureTheory MulAction

namespace Subgroup

variable {G X : Type*} [Group G] [TopologicalSpace G] [SecondCountableTopology G]
  {U : Subgroup G} {P : G → Prop} [MeasurableSpace X] {μ : Measure X}
  {C : X → Subgroup G → Prop}

/-- Separate almost everywhere tests for the elements of an arbitrary set of
generators give one simultaneous test for its algebraic subgroup closure. -/
theorem ae_closure_le_of_forall_ae_mem {S : Set G}
    (h : ∀ g ∈ S, ∀ᵐ y ∂μ, ∀ J, C y J → g ∈ J) :
    ∀ᵐ y ∂μ, ∀ J, C y J → IsClosed (J : Set G) → Subgroup.closure S ≤ J := by
  obtain ⟨D, hD, hDS, hs⟩ := TopologicalSpace.exists_countable_dense_subset S
  have hreg : ∀ᵐ y ∂μ, ∀ g ∈ D, ∀ J, C y J → g ∈ J :=
    (ae_ball_iff hD).mpr fun g hg ↦ h g (hDS hg)
  filter_upwards [hreg] with y hy J hJ hclosed
  exact (Subgroup.closure_le J).mpr
    (hs.trans (closure_minimal (fun g hg ↦ hy g hg J hJ) hclosed))

/-- For an arbitrary generating set, almost everywhere membership tests
and closed candidate orbits identify an orbit that equals the orbit closure. -/
theorem exists_orbit_eq_closure_of_ae_mem [TopologicalSpace X] [MulAction G X]
    [NeZero μ] {S : Set G} (hU : U = Subgroup.closure S) (x : X)
    (hc : ∀ᵐ y ∂μ, ∃ J, C y J ∧ IsClosed (J : Set G) ∧ IsClosed (orbit J x) ∧
      orbit J y ⊆ _root_.closure (orbit U x))
    (h : ∀ g ∈ S, ∀ᵐ y ∂μ, ∀ J, C y J → g ∈ J) :
    ∃ y J, C y J ∧ U ≤ J ∧ IsClosed (J : Set G) ∧ _root_.closure (orbit U x) = orbit J x := by
  obtain ⟨y, ⟨J, hJ, hj, ho, hs⟩, hy⟩ :=
    (hc.and (ae_closure_le_of_forall_ae_mem h)).exists
  have hle : U ≤ J := hU.le.trans (hy J hJ hj)
  have hsub : _root_.closure (orbit U x) ⊆ orbit J x :=
    closure_minimal (orbit_subgroup_mono hle x) ho
  have hmem : y ∈ orbit J x := hsub (hs (mem_orbit_self _))
  refine ⟨y, J, hJ, hle, hj, Subset.antisymm hsub ?_⟩
  rw [← orbit_eq_iff.mpr hmem]
  exact hs

namespace GeneratedByFlows

/-- If each generating flow belongs almost everywhere to every candidate subgroup,
then almost everywhere all closed candidates contain the generated subgroup.
The exceptional set in the hypothesis may depend on the flow and on the time. -/
theorem ae_le_of_forall_ae_mem (hU : GeneratedByFlows U P)
    (h : ∀ u : ℝ → G, Continuous u → u 0 = 1 → (∀ s t, u (s + t) = u s * u t) →
      (∀ t, u t ∈ U ∧ P (u t)) → ∀ t, ∀ᵐ y ∂μ, ∀ J, C y J → u t ∈ J) :
    ∀ᵐ y ∂μ, ∀ J, C y J → IsClosed (J : Set G) → U ≤ J := by
  rw [generatedByFlows_def.mp hU]
  apply ae_closure_le_of_forall_ae_mem
  rintro _ ⟨u, hc, h₀, hm, hu, t, rfl⟩
  exact h u hc h₀ hm hu t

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
  apply exists_orbit_eq_closure_of_ae_mem (generatedByFlows_def.mp hU) x hc
  rintro _ ⟨u, hu, h₀, hm, hmem, t, rfl⟩
  exact h u hu h₀ hm hmem t

end GeneratedByFlows

end Subgroup
