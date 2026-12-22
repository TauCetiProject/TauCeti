/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Defs
public import TauCeti.MeasureTheory.Group.TranslationStabilizer
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.MeasurableLIntegral
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Coding

/-!
# Measurable graphs of stabilizers of pointwise finite kernels

A group element preserves a finite measure if it preserves the masses of the
sets in a countable generating algebra. For a kernel, these tests are jointly
measurable in the group element and the parameter. A measurable embedding
of the group also preserves measurability of the graph.
-/

public section

open Set MeasureTheory MeasurableSpace TauCeti.MeasureTheory

namespace ProbabilityTheory.Kernel

variable {G X Ω : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace X]
  [CountablyGenerated X] [MulAction G X] [MeasurableSMul₂ G X]
  [MeasurableSpace Ω] (K : Kernel Ω X) [∀ ω, IsFiniteMeasure (K ω)]

/-- For a pointwise finite kernel, the stabilizers of its values have a measurable graph. -/
@[to_additive /-- For a pointwise finite kernel, the additive stabilizers of its values have
a measurable graph. -/]
theorem measurableSet_mem_smulStabilizer :
    MeasurableSet {p : G × Ω | p.1 ∈ (K p.2).smulStabilizer G} := by
  let κ := Kernel.prodMkLeft G K
  let S (A : ProbabilityMeasureCodeIndex X) :=
    {p : G × Ω | κ p ((p.1 • ·) ⁻¹' A.val) = κ p A.val}
  have hm (A : ProbabilityMeasureCodeIndex X) : MeasurableSet (S A) := by
    have ha := measurableSet_probabilityMeasureCodeIndex A
    have ht : MeasurableSet {p : (G × Ω) × X | p.1.1 • p.2 ∈ A.val} :=
      ha.preimage (measurable_fst.fst.smul measurable_snd)
    exact measurableSet_eq_fun (Kernel.measurable_kernel_prodMk_left_of_finite (κ := κ) ht
      (fun p ↦ inferInstanceAs (IsFiniteMeasure (K p.2))))
      (κ.measurable_coe ha)
  convert MeasurableSet.iInter hm using 1
  ext p
  have hκ : κ p = K p.2 := Kernel.prodMkLeft_apply K p
  rw [mem_iInter, mem_ofPred_eq, ← hκ]
  have : IsFiniteMeasure (κ p) := hκ.symm ▸ inferInstanceAs (IsFiniteMeasure (K p.2))
  constructor
  · intro hp A
    have h : MeasurePreserving (p.1 • ·) (κ p) (κ p) :=
      Measure.mem_smulStabilizer.mp hp
    exact h.measure_preimage
      (measurableSet_probabilityMeasureCodeIndex A).nullMeasurableSet
  · intro h
    have he : Measurable (p.1 • · : X → X) := measurable_const_smul _
    apply Measure.mem_smulStabilizer_iff_map_eq.mpr
    symm
    apply Measure.ext_of_probabilityMeasureCodeIndex
    intro A
    rw [Measure.map_apply he (measurableSet_probabilityMeasureCodeIndex A)]
    exact (h A).symm

/-- A measurable embedding of the group preserves measurability of the graph of
the stabilizers of a pointwise finite kernel. -/
@[to_additive /-- A measurable embedding of the group preserves measurability of the
graph of the additive stabilizers of a pointwise finite kernel. -/]
theorem measurableSet_mem_map_smulStabilizer {Y : Type*} [MeasurableSpace Y] [Group Y]
    {ρ : G →* Y} (hρ : MeasurableEmbedding ρ) :
    MeasurableSet {p : Y × Ω | p.1 ∈ ((K p.2).smulStabilizer G).map ρ} := by
  have he : MeasurableEmbedding (Prod.map ρ (id : Ω → Ω)) :=
    hρ.prodMap MeasurableEmbedding.id
  convert he.measurableSet_image.mpr (K.measurableSet_mem_smulStabilizer (G := G)) using 1
  ext ⟨y, x⟩
  simp [Subgroup.mem_map, Set.mem_image]

end ProbabilityTheory.Kernel
