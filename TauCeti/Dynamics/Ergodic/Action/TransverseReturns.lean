/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Algebra.Group.Pointwise
import TauCeti.MeasureTheory.Measure.Support.Projected

/-!
# Small returns outside a prescribed set

Assume the group is first countable and right translations are continuous.
Suppose the preimage of `A` under the orbit map is Lindelöf and `A` has positive
measure in that orbit. For each point `y` of `A` in that orbit, suppose the points
`g • y` in `A` for `g ∈ S` form a null set.
Some point of `A` then returns along a sequence outside `S` that tends to the
identity. The action need not preserve the measure.

## References

* The proof follows
  `TauCeti.IsMinimalAlgebraicSupport.exists_forall_mem_nhds_exists_return_notMem`.
  A null image condition replaces algebraic exclusion. In the application,
  the excluded set is a subgroup with null orbits.
* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §3, pp. 356–358.
-/

public section

open Filter MeasureTheory MulAction Set Topology

namespace TauCeti

variable {G X : Type*} [Group G] [TopologicalSpace G] [ContinuousConstSMul Gᵐᵒᵖ G]
  [FirstCountableTopology G] [MulAction G X] [MeasurableSpace X] {μ : Measure X}

/-- Suppose `A` has positive measure in the orbit of `x` and its preimage under the orbit
map is Lindelöf. For each `y` in that intersection, suppose the image of `S` under
`g ↦ g • y` meets `A` in a null set. Some such `y` returns to `A` along a sequence of
elements outside `S` that tends to the identity. -/
theorem exists_transverse_returns {S : Set G} {A : Set X} (x : X)
    (hL : IsLindelof ((fun g : G ↦ g • x) ⁻¹' A)) (ha : μ (A ∩ orbit G x) ≠ 0)
    (hz : ∀ y ∈ A ∩ orbit G x, μ (A ∩ ((fun g : G ↦ g • y) '' S)) = 0) :
    ∃ y ∈ A ∩ orbit G x, ∃ g : ℕ → G, Tendsto g atTop (𝓝 1) ∧
      ∀ i, g i ∉ S ∧ g i • y ∈ A := by
  let π : G → X := fun a ↦ a • x
  have hp : μ (π '' (π ⁻¹' A)) ≠ 0 := by
    rw [image_preimage_eq_range_inter, inter_comm]
    exact ha
  obtain ⟨a, hmem⟩ := essentialLifts_nonempty π μ _ hL hp
  obtain ⟨ha, he⟩ := (mem_essentialLifts_iff _ _ _).mp hmem
  have hy : a • x ∈ A ∩ orbit G x := ⟨ha, mem_orbit x a⟩
  refine ⟨a • x, hy, exists_seq_forall_of_frequently (l := 𝓝 (1 : G))
    (p := fun g ↦ g ∉ S ∧ g • (a • x) ∈ A) (frequently_iff.mpr ?_)⟩
  intro V hv
  have hp := he _ (mul_singleton_mem_nhds_of_nhds_one a hv)
  obtain ⟨_, ⟨u, ⟨hu, huV⟩, rfl⟩, hnot⟩ := ((frequently_ae_iff.mpr hp).and_eventually
    (measure_eq_zero_iff_ae_notMem.mp (hz _ hy))).exists
  rw [Set.mul_singleton] at huV
  obtain ⟨g, hg, rfl⟩ := huV
  refine ⟨g, hg, fun h' ↦ hnot ⟨hu, g, h', (mul_smul g a x).symm⟩, ?_⟩
  rw [← mul_smul]
  exact hu

end TauCeti
