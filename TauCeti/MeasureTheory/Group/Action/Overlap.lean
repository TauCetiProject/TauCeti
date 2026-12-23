/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.MeasureTheory.Measure.ContinuousPreimage

/-!
# Overlap with small translates

For a continuous action on an R₁ space that preserves a locally finite,
inner regular measure, each null measurable set of positive finite measure
overlaps all sufficiently small translates in positive measure.
-/

public section

open Filter
open scoped Topology symmDiff

namespace MeasureTheory

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace G]

variable [TopologicalSpace X] [ContinuousSMul G X] [R1Space X]
  [MeasurableSpace X] [BorelSpace X] {ν : Measure X}
  [IsLocallyFiniteMeasure ν] [ν.InnerRegularCompactLTTop] [SMulInvariantMeasure G X ν]

variable (G) in
/-- All sufficiently small translates of a set of positive finite measure overlap that set
in positive measure. -/
theorem eventually_measure_inter_preimage_ne_zero
    {S : Set X} (hS : NullMeasurableSet S ν) (hp : ν S ≠ 0) (hfin : ν S ≠ ⊤) :
    ∀ᶠ u : G in 𝓝 1, ν (S ∩ (fun x ↦ u • x) ⁻¹' S) ≠ 0 := by
  let F : C(G, C(X, X)) := (⟨fun p : G × X ↦ p.1 • p.2, continuous_smul⟩ : C(G × X, X)).curry
  have hf (g : G) : MeasurePreserving (F g) ν ν := measurePreserving_smul g ν
  have ht := tendsto_measure_symmDiff_preimage_nhds_zero (F.continuous.tendsto 1)
    (.of_forall hf) (hf 1) hS hfin
  filter_upwards [ht.eventually (gt_mem_nhds (pos_iff_ne_zero.mpr hp))] with g hg
  intro he
  apply hg.not_ge
  apply measure_mono_ae
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp he] with x hx hxS
  simp only [F, Set.mem_symmDiff, Set.mem_preimage, ContinuousMap.curry_apply,
    ContinuousMap.coe_mk, one_smul]
  exact Or.inr ⟨hxS, fun h ↦ hx ⟨hxS, h⟩⟩

end MeasureTheory
