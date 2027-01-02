/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.MeasureTheory.Measure.ContinuousPreimage
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Overlap with small translates

For a continuous action on an R₁ space that preserves a locally finite,
inner regular measure, each null measurable set of positive finite measure
overlaps all sufficiently small translates in positive measure.
For a null measurable set `A` of finite measure, `tendsto_measure_symmDiff_preimage_smul`
gives continuity in measure of the preimage `g ↦ (g • ·) ⁻¹' A` at every parameter.
For a group action, `NullMeasurableSet.continuous_measureReal_symmDiff_smul` deduces continuity
of `g ↦ μ.real (B ∆ (g • A))` for every set `B`.
-/

public section

open Filter
open scoped Pointwise Topology symmDiff

namespace MeasureTheory

section

variable {G X : Type*} [SMul G X] [TopologicalSpace G] [TopologicalSpace X]
  [ContinuousSMul G X] [R1Space X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [SMulInvariantMeasure G X μ] [μ.InnerRegularCompactLTTop]
  [IsLocallyFiniteMeasure μ]

/-- For a null measurable set of finite measure, the preimages under convergent
translations converge in measure to the preimage under the limit translation. -/
@[to_additive
  /-- For a null measurable set of finite measure, the preimages under convergent
  additive translations converge in measure to the preimage under the limit translation. -/]
theorem NullMeasurableSet.tendsto_measure_symmDiff_preimage_smul
    {A : Set X} (hA : NullMeasurableSet A μ) (hf : μ A ≠ ⊤) {ι : Type*} {l : Filter ι}
    {g : ι → G} {b : G} (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun i ↦ μ (((g i • ·) ⁻¹' A) ∆ ((b • ·) ⁻¹' A))) l (𝓝 0) := by
  exact tendsto_measure_symmDiff_preimage_nhds_zero (hg.smul_const (ContinuousMap.id X))
    (.of_forall fun i ↦ measurePreserving_smul (g i) μ) (measurePreserving_smul b μ) hA hf

end

section

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace G] [ContinuousInv G]
  [TopologicalSpace X] [ContinuousSMul G X] [R1Space X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [SMulInvariantMeasure G X μ] [μ.InnerRegularCompactLTTop]
  [IsLocallyFiniteMeasure μ]

/-- For a null measurable set `A` of finite measure and any set `B`, the real measure of the
symmetric difference of `B` and the translate `g • A` is a continuous function of `g`. -/
@[to_additive
  /-- For a null measurable set `A` of finite measure and any set `B`, the real measure of the
  symmetric difference of `B` and the translate `g +ᵥ A` is a continuous function of `g`. -/]
theorem NullMeasurableSet.continuous_measureReal_symmDiff_smul {A : Set X}
    (hA : NullMeasurableSet A μ) (hf : μ A ≠ ⊤) (B : Set X) :
    Continuous fun g : G ↦ μ.real (B ∆ (g • A)) := by
  have hg (g : G) : μ (g • A) ≠ ⊤ := by rwa [measure_smul]
  rcases eq_or_ne (μ B) ⊤ with hB | hB
  · simp only [measureReal_def, symmDiff_comm B, measure_symmDiff_eq_top (hg _) hB,
      continuous_const]
  refine continuous_iff_continuousAt.2 fun b ↦ tendsto_iff_dist_tendsto_zero.2 ?_
  have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (hA.tendsto_measure_symmDiff_preimage_smul hf (continuous_inv.tendsto b))
  simp only [Set.preimage_smul_inv, Function.comp_def, ENNReal.toReal_zero, ← measureReal_def] at ht
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun g ↦ ?_) ht
  rw [Real.dist_eq, abs_sub_le_iff]
  have h₁ := measureReal_symmDiff_le (μ := μ) (g • A) hB (hg b)
  have h₂ := measureReal_symmDiff_le (μ := μ) (b • A) hB (hg g)
  rw [symmDiff_comm (b • A)] at h₁
  constructor <;> linarith

end

variable {G X : Type*} [Monoid G] [MulAction G X] [TopologicalSpace G]

variable [TopologicalSpace X] [ContinuousSMul G X] [R1Space X]
  [MeasurableSpace X] [BorelSpace X] {ν : Measure X}
  [IsLocallyFiniteMeasure ν] [ν.InnerRegularCompactLTTop] [SMulInvariantMeasure G X ν]

variable (G) in
/-- All sufficiently small translates of a set of positive finite measure overlap that set
in positive measure. -/
@[to_additive
  /-- All sufficiently small additive translates of a set of positive finite measure overlap that
  set in positive measure. -/]
theorem eventually_measure_inter_preimage_smul_ne_zero
    {S : Set X} (hS : NullMeasurableSet S ν) (hp : ν S ≠ 0) (hfin : ν S ≠ ⊤) :
    ∀ᶠ u : G in 𝓝 1, ν (S ∩ (fun x ↦ u • x) ⁻¹' S) ≠ 0 := by
  have ht := hS.tendsto_measure_symmDiff_preimage_smul hfin (tendsto_id (x := 𝓝 (1 : G)))
  filter_upwards [ht.eventually (gt_mem_nhds (pos_iff_ne_zero.mpr hp))] with g hg
  intro he
  apply hg.not_ge
  apply measure_mono_ae
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp he] with x hx hxS
  simp only [Set.mem_symmDiff, Set.mem_preimage, one_smul]
  exact Or.inr ⟨hxS, fun h ↦ hx ⟨hxS, h⟩⟩

end MeasureTheory
