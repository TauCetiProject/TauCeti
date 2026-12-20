/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.ComponentKernel.Domain

/-!
# Limits of two orbit segments

Allow endpoints in translates of the component domain by elements of `V`.
For compact `V`, `isClosed_matched` gives closedness of the relation.
If the two starting points tend to a common point and the relative
displacement tends to a normalizing element, that element preserves the
component probability of the common point.

## References

The comparison of two orbit segments is used in the
opposite leaf argument of G. A. Margulis and G. M. Tomanov, *Invariant measures for actions
of unipotent groups over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §10.
-/

public section

open MeasureTheory Set Filter TauCeti
open scoped Pointwise Topology

namespace TauCeti.ComponentDomain

variable {G X : Type*} [Group G]
  [MulAction G X] [TopologicalSpace X] [MeasurableSpace X] [StandardBorelSpace X]
  {U : Subgroup G} {μ : Measure X} [IsFiniteMeasure μ]
  {C : Set X} {V : Set U} {x x' : X} {b : G}

/-- The two endpoint probabilities are those of the two starting points,
up to moving the endpoints by elements of a compact set. -/
def Matched (U : Subgroup G) (μ : Measure X) [IsFiniteMeasure μ] (C : Set X) (V : Set U)
    (x x' : X) (b : G) : Prop :=
  ∃ u ∈ V, ∃ v ∈ V, ∃ z ∈ C, x ∈ C ∧ actionComponentKernel U μ x = actionComponentKernel U μ z ∧
    x' ∈ C ∧ (v.val⁻¹ * b * u.val) • z ∈ C ∧ actionComponentKernel U μ x' =
      actionComponentKernel U μ ((v.val⁻¹ * b * u.val) • z)

section

omit [TopologicalSpace X]

theorem matched_iff :
    Matched U μ C V x x' b ↔
  ∃ u ∈ V, ∃ v ∈ V, ∃ z ∈ C, x ∈ C ∧ actionComponentKernel U μ x = actionComponentKernel U μ z ∧
    x' ∈ C ∧ (v.val⁻¹ * b * u.val) • z ∈ C ∧ actionComponentKernel U μ x' =
      actionComponentKernel U μ ((v.val⁻¹ * b * u.val) • z) := Iff.rfl

/-- Two points match when the shifts and the common point satisfy the component conditions. -/
theorem Matched.of_witnesses (h :
  ∃ u ∈ V, ∃ v ∈ V, ∃ z ∈ C, x ∈ C ∧ actionComponentKernel U μ x = actionComponentKernel U μ z ∧
    x' ∈ C ∧ (v.val⁻¹ * b * u.val) • z ∈ C ∧ actionComponentKernel U μ x' =
      actionComponentKernel U μ ((v.val⁻¹ * b * u.val) • z)) :
    Matched U μ C V x x' b := matched_iff.mpr h

/-- Extract the shifts and the common point from a match. -/
theorem Matched.exists_witnesses (h : Matched U μ C V x x' b) :
  ∃ u ∈ V, ∃ v ∈ V, ∃ z ∈ C, x ∈ C ∧ actionComponentKernel U μ x = actionComponentKernel U μ z ∧
    x' ∈ C ∧ (v.val⁻¹ * b * u.val) • z ∈ C ∧ actionComponentKernel U μ x' =
      actionComponentKernel U μ ((v.val⁻¹ * b * u.val) • z) := matched_iff.mp h

end

variable (h : ComponentDomain U μ C)

include h

/-- Two points on one subgroup orbit in the domain have the same component law. -/
theorem component_eq [MeasurableConstSMul U X] (hx : x ∈ C) (u : U) (hu : u • x ∈ C) :
    actionComponentKernel U μ x = actionComponentKernel U μ (u • x) := by
  have := h.invariant x hx
  exact (measurePreserving_smul u (actionComponentKernel U μ x)).map_eq.symm.trans
    (h.covariant x hx u.val (Subgroup.le_normalizer u.property) hu)

/-- Visits to a compact union of translates give matched pairs. -/
theorem matched_of_visits [MeasurableConstSMul U X] (hx : x ∈ C) (hx' : x' ∈ C) {r s : U}
    (hr : r • x ∈ V • C) (hs : s • x' ∈ V • C) (he : b • r • x = s • x') :
    Matched U μ C V x x' b := by
  obtain ⟨u, hu, z, hz, huz⟩ := mem_smul.mp hr
  obtain ⟨v, hv, w, hw, hvw⟩ := mem_smul.mp hs
  have hz' : (u⁻¹ * r) • x = z := by rw [mul_smul, ← huz, inv_smul_smul]
  have hw' : (v⁻¹ * s) • x' = w := by rw [mul_smul, ← hvw, inv_smul_smul]
  have he' : (v.val⁻¹ * b * u.val) • z = w := by
    rw [mul_smul, mul_smul, ← Subgroup.smul_def u, huz, he, ← hvw, Subgroup.smul_def v,
      inv_smul_smul]
  apply Matched.of_witnesses
  refine ⟨u, hu, v, hv, z, hz, hx, ?_, hx', he' ▸ hw, ?_⟩
  · simpa only [hz'] using h.component_eq hx (u⁻¹ * r) (hz'.symm ▸ hz)
  · rw [he']
    simpa only [hw'] using h.component_eq hx' (v⁻¹ * s) (hw'.symm ▸ hw)

/-- Both endpoints and both extra translates range over compact sets. -/
theorem isClosed_matched [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G X]
    (hV : IsCompact V) :
    IsClosed {p : X × X × G | Matched U μ C V p.1 p.2.1 p.2.2} := by
  have : CompactSpace V := isCompact_iff_compactSpace.mp hV
  have : CompactSpace C := isCompact_iff_compactSpace.mp h.compact
  let f : (X × X × G) × V × V × C → X × X := fun p ↦ (p.1.1, p.2.2.2.val)
  let g : (X × X × G) × V × V × C → X × X := fun p ↦
    (p.1.2.1, (p.2.2.1.val.val⁻¹ * p.1.2.2 * p.2.1.val.val) • p.2.2.2.val)
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have hc := isClosedMap_fst_of_compactSpace _
    ((h.closed.preimage hf).inter (h.closed.preimage hg))
  convert hc using 1
  ext p
  rw [mem_ofPred_eq, matched_iff]
  constructor
  · rintro ⟨u, hu, v, hv, z, hz, hx, he, hx', hm, he'⟩
    exact ⟨(p, ⟨u, hu⟩, ⟨v, hv⟩, ⟨z, hz⟩), ⟨⟨hx, hz, he⟩, hx', hm, he'⟩, rfl⟩
  · rintro ⟨⟨p, u, v, z⟩, ⟨⟨hx, hz, he⟩, hx', hm, he'⟩, rfl⟩
    exact ⟨u, u.property, v, v.property, z, hz, hx, he, hx', hm, he'⟩

/-- When the two starting points coincide, a match in the normalizer
gives a symmetry of that component. -/
theorem symmetry [MeasurableConstSMul G X] (hm : Matched U μ C V x x b)
    (hb : b ∈ Subgroup.normalizer (U : Set G)) :
    b ∈ (actionComponentKernel U μ x).smulStabilizer G := by
  obtain ⟨u, _, v, _, z, hz, hx, he, _, hy, he'⟩ := hm.exists_witnesses
  let L := (actionComponentKernel U μ x).smulStabilizer G
  have hU : U ≤ L := Measure.le_smulStabilizer_iff.mpr (h.invariant x hx)
  have hn := Subgroup.le_normalizer (H := U)
  have hm := h.covariant z hz _ (Subgroup.mul_mem _
    (Subgroup.mul_mem _ (Subgroup.inv_mem _ (hn v.property)) hb) (hn u.property)) hy
  rw [← he, ← he'] at hm
  exact (L.mul_mem_cancel_left (L.inv_mem (hU v.property))).mp
    ((L.mul_mem_cancel_right (hU u.property)).mp
      (Measure.mem_smulStabilizer_iff_map_eq.mpr hm))

end TauCeti.ComponentDomain
