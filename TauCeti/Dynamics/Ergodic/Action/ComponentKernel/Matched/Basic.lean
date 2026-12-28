/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.ComponentKernel.Domain

/-!
# Limits of two orbit segments

The matched pairs record visits to translates of a component domain by
elements of `V`. For compact `V`, `isClosed_setOf_componentMatched` gives a closed relation.
A match at a common starting point gives a symmetry of its component law if the displacement
`b` normalizes `U`.
The limit theorem in `Matched.Limit` applies this criterion to sequences.

## References

The comparison of two orbit segments is used in the
opposite leaf argument of G. A. Margulis and G. M. Tomanov, *Invariant measures for actions
of unipotent groups over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §10.
-/

public section

open MeasureTheory Set Filter TauCeti
open scoped Pointwise Topology

namespace TauCeti

variable {G X : Type*} [Group G]
  [MulAction G X] [TopologicalSpace X] [MeasurableSpace X] [StandardBorelSpace X]
  {U : Subgroup G} {μ : Measure X} [IsFiniteMeasure μ]
  {C : Set X} {V : Set U} {x x' : X} {b : G}

/-- Both starting points lie in `C`. There are `u, v ∈ V` and `z ∈ C` with
`(v⁻¹ * b * u) • z ∈ C`. The components at the starting points equal the components
at `z` and `(v⁻¹ * b * u) • z`, respectively. -/
def ComponentMatched (U : Subgroup G) (μ : Measure X) [IsFiniteMeasure μ] (C : Set X) (V : Set U)
    (x x' : X) (b : G) : Prop :=
  ∃ u ∈ V, ∃ v ∈ V, ∃ z ∈ C, x ∈ C ∧ actionComponentKernel U μ x = actionComponentKernel U μ z ∧
    x' ∈ C ∧ (v.val⁻¹ * b * u.val) • z ∈ C ∧ actionComponentKernel U μ x' =
      actionComponentKernel U μ ((v.val⁻¹ * b * u.val) • z)

omit [TopologicalSpace X] in
theorem componentMatched_iff :
    ComponentMatched U μ C V x x' b ↔
  ∃ u ∈ V, ∃ v ∈ V, ∃ z ∈ C, x ∈ C ∧ actionComponentKernel U μ x = actionComponentKernel U μ z ∧
    x' ∈ C ∧ (v.val⁻¹ * b * u.val) • z ∈ C ∧ actionComponentKernel U μ x' =
      actionComponentKernel U μ ((v.val⁻¹ * b * u.val) • z) := Iff.rfl

namespace IsComponentDomain

variable (h : IsComponentDomain U μ C)

include h

/-- Two points on one subgroup orbit in the domain have the same component law. -/
theorem actionComponentKernel_smul [MeasurableConstSMul U X] (hx : x ∈ C) (u : U)
    (hu : u • x ∈ C) :
    actionComponentKernel U μ (u • x) = actionComponentKernel U μ x := by
  symm
  have := h.smulInvariantMeasure_actionComponentKernel x hx
  exact (measurePreserving_smul u (actionComponentKernel U μ x)).map_eq.symm.trans
    (h.map_actionComponentKernel_eq x hx u.val (Subgroup.le_normalizer u.property) hu)

/-- Let `x, x' ∈ C`. If `b` takes the visit `r • x` to `s • x'` and both visits lie in `V • C`,
the pair matches. -/
theorem componentMatched_of_smul_mem_smul [MeasurableConstSMul U X]
    (hx : x ∈ C) (hx' : x' ∈ C) {r s : U}
    (hr : r • x ∈ V • C) (hs : s • x' ∈ V • C) (he : b • r • x = s • x') :
    ComponentMatched U μ C V x x' b := by
  obtain ⟨u, hu, z, hz, huz⟩ := mem_smul.mp hr
  obtain ⟨v, hv, w, hw, hvw⟩ := mem_smul.mp hs
  have hz' : (u⁻¹ * r) • x = z := by rw [mul_smul, ← huz, inv_smul_smul]
  have hw' : (v⁻¹ * s) • x' = w := by rw [mul_smul, ← hvw, inv_smul_smul]
  rw [← huz, ← hvw] at he
  have he' : (v.val⁻¹ * b * u.val) • z = w := by
    rw [mul_smul, mul_smul, inv_smul_eq_iff]
    exact he
  subst z w
  apply componentMatched_iff.mpr
  refine ⟨u, hu, v, hv, _, hz, hx, (h.actionComponentKernel_smul hx _ hz).symm,
    hx', he' ▸ hw, ?_⟩
  rw [he']
  exact (h.actionComponentKernel_smul hx' _ hw).symm

/-- For compact `V`, the triples `(x, x', b)` that match form a closed set in `X × X × G`. -/
theorem isClosed_setOf_componentMatched [TopologicalSpace G] [IsTopologicalGroup G]
    [ContinuousSMul G X]
    (hV : IsCompact V) :
    IsClosed {p : X × X × G | ComponentMatched U μ C V p.1 p.2.1 p.2.2} := by
  have : CompactSpace V := isCompact_iff_compactSpace.mp hV
  have : CompactSpace C := isCompact_iff_compactSpace.mp h.isCompact
  let f : (X × X × G) × V × V × C → X × X := fun p ↦ (p.1.1, p.2.2.2.val)
  let g : (X × X × G) × V × V × C → X × X := fun p ↦
    (p.1.2.1, (p.2.2.1.val.val⁻¹ * p.1.2.2 * p.2.1.val.val) • p.2.2.2.val)
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have hc := isClosedMap_fst_of_compactSpace _
    ((h.isClosed_setOf_actionComponentKernel_eq.preimage hf).inter
      (h.isClosed_setOf_actionComponentKernel_eq.preimage hg))
  convert hc using 1
  ext p
  rw [mem_ofPred_eq, componentMatched_iff]
  constructor
  · rintro ⟨u, hu, v, hv, z, hz, hx, he, hx', hm, he'⟩
    exact ⟨(p, ⟨u, hu⟩, ⟨v, hv⟩, ⟨z, hz⟩), ⟨⟨hx, hz, he⟩, hx', hm, he'⟩, rfl⟩
  · rintro ⟨⟨p, u, v, z⟩, ⟨⟨hx, hz, he⟩, hx', hm, he'⟩, rfl⟩
    exact ⟨u, u.property, v, v.property, z, hz, hx, he, hx', hm, he'⟩

/-- When the two starting points coincide, a match in the normalizer
gives a symmetry of that component. -/
theorem mem_smulStabilizer_of_componentMatched [MeasurableConstSMul G X]
    (hm : ComponentMatched U μ C V x x b)
    (hb : b ∈ Subgroup.normalizer (U : Set G)) :
    b ∈ (actionComponentKernel U μ x).smulStabilizer G := by
  obtain ⟨u, _, v, _, z, hz, hx, he, _, hy, he'⟩ := componentMatched_iff.mp hm
  let L := (actionComponentKernel U μ x).smulStabilizer G
  have hU : U ≤ L :=
    Measure.le_smulStabilizer_iff.mpr (h.smulInvariantMeasure_actionComponentKernel x hx)
  have hn := Subgroup.le_normalizer (H := U)
  have hm := h.map_actionComponentKernel_eq z hz _ (Subgroup.mul_mem _
    (Subgroup.mul_mem _ (Subgroup.inv_mem _ (hn v.property)) hb) (hn u.property)) hy
  rw [← he, ← he'] at hm
  exact (L.mul_mem_cancel_left (L.inv_mem (hU v.property))).mp
    ((L.mul_mem_cancel_right (hU u.property)).mp
      (Measure.mem_smulStabilizer_iff_map_eq.mpr hm))

end IsComponentDomain

end TauCeti
