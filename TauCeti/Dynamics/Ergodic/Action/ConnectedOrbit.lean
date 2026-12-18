/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Connected
public import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.Dynamics.Ergodic.Action.AEInvariants
public import Mathlib.Dynamics.Ergodic.Action.Basic
import TauCeti.GroupTheory.DoubleCoset.Fiber
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# An ergodic measure on a single component orbit

Suppose the action space is Hausdorff and its open sets are measurable.
Assume that the orbit maps of `H` are continuous.
Let a connected subgroup act ergodically and let a σ-compact subgroup `H`
contain it. Suppose that `H` has countably many components. If an `H`-orbit
has positive measure, an orbit of the identity component of `H` has full
measure. This reduces the support argument to a connected subgroup.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §3.
-/

public section

open Filter Set MeasureTheory MulAction Topology

namespace MulAction

variable {G X : Type*} [Group G] [MulAction G X] {U H : Subgroup G}

private theorem smul_eq_inclusion_smul (h : U ≤ H) (u : U) (z : X) :
    u • z = Subgroup.inclusion h u • z := by
  rw [Subgroup.smul_def, Subgroup.smul_def (Subgroup.inclusion h u), Subgroup.coe_inclusion]

variable [MeasurableSpace X] {ν : Measure X}

/-- If a subgroup acts ergodically, a null measurable orbit of a larger group
has full measure whenever it has positive measure. -/
theorem measure_compl_orbit_eq_zero_of_le [ErgodicSMul U X ν]
    (hUH : U ≤ H) {y : X} (hm : NullMeasurableSet (orbit H y) ν)
    (hy : ν (orbit H y) ≠ 0) : ν (orbit H y)ᶜ = 0 := by
  have hi (u : U) : (fun z ↦ u • z) ⁻¹' orbit H y =ᵐ[ν] orbit H y := by
    simp_rw [smul_eq_inclusion_smul hUH u]
    rw [Set.preimage_smul, MulAction.smul_orbit]
  exact ae_iff.mp (ae_mem_of_forall_preimage_smul_ae_eq_of_measure_ne_zero
    hm hi hy)

variable [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [T2Space X] [OpensMeasurableSpace X]
  [SigmaCompactSpace H] [Countable (H ⧸ Subgroup.connectedComponentOfOne H)]
  [ConnectedSpace U] [ErgodicSMul U X ν]

/-- If the orbit of `y` under the σ-compact subgroup `H` has positive measure,
some point of that orbit has an identity-component orbit of full measure.
Here `H` has continuous orbit maps and countably many components. It contains the subgroup
`U` that is connected and acts ergodically. -/
theorem exists_mem_orbit_measure_compl_orbit_ambientConnectedComponentOfOne_eq_zero
    (hUH : U ≤ H) (hc : ∀ x : X, Continuous fun g : H ↦ g • x)
    {y : X} (hy : ν (orbit H y) ≠ 0) :
    ∃ x ∈ orbit H y, ν (orbit H.ambientConnectedComponentOfOne x)ᶜ = 0 := by
  obtain ⟨x, hx, he⟩ := H.exists_orbit_eq_iUnion_orbit_map (Subgroup.connectedComponentOfOne H) y
  rw [← H.ambientConnectedComponentOfOne_eq_map] at he
  rw [he] at hy
  obtain ⟨c, hc'⟩ := exists_measure_pos_of_not_measure_iUnion_null hy
  have hcont : Continuous (fun g : H.ambientConnectedComponentOfOne ↦ g • x c) :=
    ((hc (x c)).comp (Subgroup.continuous_inclusion H.ambientConnectedComponentOfOne_le)).congr
      fun g ↦ (smul_eq_inclusion_smul H.ambientConnectedComponentOfOne_le g (x c)).symm
  exact ⟨x c, hx c, measure_compl_orbit_eq_zero_of_le
    (Subgroup.le_ambientConnectedComponentOfOne hUH)
    (measurableSet_orbit _ _ hcont).nullMeasurableSet hc'.ne'⟩

/-- Let a closed σ-compact subgroup with countably many components contain a
connected subgroup that acts ergodically. If one orbit of the larger subgroup has
full measure, a closed connected subgroup between the two has an orbit of full
measure inside it. We assume continuity of the orbit maps of the larger subgroup. -/
theorem exists_isClosed_connectedSpace_subgroup_measure_compl_orbit_eq_zero
    (hH : IsClosed (H : Set G)) (hUH : U ≤ H)
    (hc : ∀ x : X, Continuous fun g : H ↦ g • x) (y : X) (hy : ν (orbit H y)ᶜ = 0) :
    ∃ (L : Subgroup G) (x : X), U ≤ L ∧ L ≤ H ∧ IsClosed (L : Set G) ∧
      ConnectedSpace L ∧ x ∈ orbit H y ∧ ν (orbit L x)ᶜ = 0 := by
  suffices ∃ x ∈ orbit H y, ν (orbit H.ambientConnectedComponentOfOne x)ᶜ = 0 by
    obtain ⟨x, hx, hx'⟩ := this
    exact ⟨H.ambientConnectedComponentOfOne, x, Subgroup.le_ambientConnectedComponentOfOne hUH,
      H.ambientConnectedComponentOfOne_le, Subgroup.isClosed_ambientConnectedComponentOfOne hH,
      inferInstance, hx, hx'⟩
  by_cases hν : ν = 0
  · exact ⟨y, mem_orbit_self y, by simp [hν]⟩
  have : NeZero ν := ⟨hν⟩
  apply exists_mem_orbit_measure_compl_orbit_ambientConnectedComponentOfOne_eq_zero hUH hc
  have ha : ∀ᵐ z ∂ν, z ∈ orbit H y := ae_iff.mpr hy
  exact frequently_ae_iff.mp ha.frequently

end MulAction
