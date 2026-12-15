/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Prod.Pairs
public import TauCeti.MeasureTheory.Group.Measure
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Pairs of orbit parameters with bounded relative displacement

A compact set in the ambient group bounds the volume of the reverse
fibers. A small neighborhood in the acting subgroup gives a lower bound
for the forward fibers. Both bounds are independent of the starting
displacement and of the averaging scale.
-/

public section

open MeasureTheory Set
open scoped ENNReal Pointwise Topology

namespace MeasureTheory

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  {U : Subgroup G}

private theorem locallyCompactSpace_and_isClosed_of_compact_nhds
    {B : Set U} (hb : IsCompact B) (hB : B ∈ 𝓝 1) :
    LocallyCompactSpace U ∧ IsClosed (U : Set G) := by
  have hl := hb.locallyCompactSpace_of_mem_nhds_of_group hB
  exact ⟨hl, U.isClosed_of_weaklyLocallyCompactSpace⟩

variable [MeasurableSpace U] [BorelSpace U] (m : Measure U)
  [m.IsMulRightInvariant]
  [IsFiniteMeasureOnCompacts m] [m.IsOpenPosMeasure]

variable [SecondCountableTopology U]

/-- A single compact enlargement of `W` works at all scales. The parameter
sets `S` and `T` need only satisfy the volume bound `m T ≤ L * m S` and
the stated displacement condition. -/
theorem exists_displacement_pairs
    {W : Set G} (hw : IsCompact W) {B : Set U} (hb : IsCompact B) (hB : B ∈ 𝓝 1) :
    ∃ K : Set G, IsCompact K ∧ ∀ L : ℝ≥0∞, L ≠ ∞ → ∃ r : ℝ≥0∞, 0 < r ∧
      ∀ (g : G) (S T A A' : Set U), MeasurableSet T →
        m S ≠ 0 → m S ≠ ∞ → m T ≤ L * m S →
        m A ≤ r * m T → m A' ≤ r * m T →
        (∀ u ∈ S, ∃ v : U, u.val * g * v.val⁻¹ ∈ W ∧ ∀ w ∈ B, w * v ∈ T) →
        ∃ u ∈ S, ∃ v ∈ T, u ∉ A ∧ v ∉ A' ∧ u.val * g * v.val⁻¹ ∈ K := by
  obtain ⟨hlc, hU⟩ := locallyCompactSpace_and_isClosed_of_compact_nhds hb hB
  let K := W * (Subtype.val '' B)⁻¹
  have hk : IsCompact K := hw.mul (hb.image continuous_subtypeVal).inv
  let P := (Subtype.val : U → G) ⁻¹' (K * K⁻¹)
  have hp : IsCompact P := hU.isClosedEmbedding_subtypeVal.isCompact_preimage (hk.mul hk.inv)
  refine ⟨K, hk, fun L hl ↦ ?_⟩
  obtain ⟨r, hr, htol⟩ := exists_pair_tolerance (m.measure_pos_of_mem_nhds hB).ne'
    hb.measure_lt_top.ne (hp.measure_lt_top (μ := m)).ne hl
  refine ⟨r, hr, fun g S T A A' ht hs0 hs' hratio hA hA' hmove ↦ ?_⟩
  let E : Set (U × U) := {p | p.2 ∈ T ∧ p.1.val * g * p.2.val⁻¹ ∈ K}
  have hc : Continuous (fun p : U × U ↦ p.1.val * g * p.2.val⁻¹) := by fun_prop
  have he : MeasurableSet E := (ht.preimage measurable_snd).inter
    (hk.isClosed.preimage hc).measurableSet
  have hf (u) (hu : u ∈ S) : m B ≤ m (Prod.mk u ⁻¹' E) := by
    obtain ⟨v, hv, ht⟩ := hmove u hu
    exact m.le_measure_mul_inv_mem_mul hv ht
  have hg (v) : m ((fun u ↦ (u, v)) ⁻¹' E) ≤ m P := by
    apply le_trans _ (m.measure_mul_mem_le_preimage_mul_inv K (g * v.val⁻¹))
    apply measure_mono
    intro u h
    rw [mem_ofPred_eq, ← mul_assoc]
    exact h.2
  obtain ⟨u, hu, v, ⟨hv, hm⟩, ha, ha'⟩ := exists_pair_of_fiber_bounds he hf hg
    (htol hs0 hs' hratio hA hA')
  exact ⟨u, hu, v, hv, ha, ha', hm⟩

end MeasureTheory
