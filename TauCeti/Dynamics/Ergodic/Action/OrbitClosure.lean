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

An almost everywhere inclusion of subgroups identifies a single orbit.
For a generating set, the exceptional set can depend on the generator.
One countable dense family suffices to reduce these separate tests to
the simultaneous inclusion.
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

omit [SecondCountableTopology G] in
/-- Almost everywhere, suppose some closed candidate has closed orbit through `x`
and has orbit through the test point inside the closure of `U • x`.
If almost every closed candidate contains `U`, one recovers the full closure. -/
theorem exists_orbit_eq_closure_of_ae_le [TopologicalSpace X] [MulAction G X]
    [NeZero μ] (x : X)
    (hc : ∀ᵐ y ∂μ, ∃ J, C y J ∧ IsClosed (J : Set G) ∧ IsClosed (orbit J x) ∧
      orbit J y ⊆ _root_.closure (orbit U x))
    (h : ∀ᵐ y ∂μ, ∀ J, C y J → IsClosed (J : Set G) → U ≤ J) :
    ∃ y J, C y J ∧ U ≤ J ∧ IsClosed (J : Set G) ∧ _root_.closure (orbit U x) = orbit J x := by
  obtain ⟨y, ⟨J, hJ, hj, ho, hs⟩, hy⟩ := (hc.and h).exists
  have hle := hy J hJ hj
  have hsub : _root_.closure (orbit U x) ⊆ orbit J x :=
    closure_minimal (orbit_subgroup_mono hle x) ho
  have hmem : y ∈ orbit J x := hsub (hs (mem_orbit_self _))
  refine ⟨y, J, hJ, hle, hj, Subset.antisymm hsub ?_⟩
  rw [← orbit_eq_iff.mpr hmem]
  exact hs

/-- For any set that generates a group containing `U`, separate membership tests
and closed candidate orbits identify an orbit that equals the orbit closure. -/
theorem exists_orbit_eq_closure_of_ae_mem [TopologicalSpace X] [MulAction G X]
    [NeZero μ] {S : Set G} (hU : U ≤ Subgroup.closure S) (x : X)
    (hc : ∀ᵐ y ∂μ, ∃ J, C y J ∧ IsClosed (J : Set G) ∧ IsClosed (orbit J x) ∧
      orbit J y ⊆ _root_.closure (orbit U x))
    (h : ∀ g ∈ S, ∀ᵐ y ∂μ, ∀ J, C y J → g ∈ J) :
    ∃ y J, C y J ∧ U ≤ J ∧ IsClosed (J : Set G) ∧ _root_.closure (orbit U x) = orbit J x := by
  refine exists_orbit_eq_closure_of_ae_le x hc ?_
  filter_upwards [ae_closure_le_of_forall_ae_mem h] with y hy J hJ hj
  exact hU.trans (hy J hJ hj)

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
  exact exists_orbit_eq_closure_of_ae_le x hc (hU.ae_le_of_forall_ae_mem h)

end GeneratedByFlows

end Subgroup
