/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.ConditionalLabelEntropy.CondExp
public import TauCeti.InformationTheory.ConditionalLabelEntropy.Monotonicity
public import TauCeti.InformationTheory.ConditionalLabelEntropy.FiniteObservation
public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Future
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Congr

/-!
# Entropy of increasing partitions

The future label reads the positive times of a countable observation.
Its translate adds exactly the current observation. The entropy of this
refinement equals the entropy rate of the observation. Every increasing
partition has conditional entropy at most the total entropy.

See Margulis and Tomanov, *Invariant measures for actions of unipotent
groups over local fields* (1994), Lemma 9.2 and Proposition 9.3.
-/

public section

open MeasureTheory MeasurableSpace Set Filter
open scoped ENNReal

namespace TauCeti

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  {μ : Measure X} {b : X → Z}

variable [StandardBorelSpace X] [IsProbabilityMeasure μ]

section Countable

variable [Nonempty Z] [Countable Z] [MeasurableSingletonClass Z]

/-- The entropy rate equals the entropy of the present observation given the future. -/
theorem partitionEntropyRate_eq_conditionalLabelEntropy_futureLabel {T : X → X}
    (hT : MeasurePreserving T μ μ) (hb : Measurable b)
    (hfin : TauCeti.countablePartitionEntropy μ b ≠ ∞) :
    TauCeti.partitionEntropyRate μ T b = conditionalLabelEntropy μ b (futureLabel T b) := by
  let := nonempty_of_isProbabilityMeasure μ
  rw [conditionalLabelEntropy_eq_condExpCountablePartitionEntropy hb
    (measurable_futureLabel hT.measurable hb),
    show futureLabel T b = (fun x (j : ℕ) ↦ (b ∘ T^[j + 1]) x) from
      funext fun x ↦ funext (futureLabel_apply T b x),
    MeasurableSpace.comap_process_pi (fun j : ℕ ↦ b ∘ T^[j + 1]),
    TauCeti.partitionEntropyRate_eq_condExpCountablePartitionEntropy_future hT hb hfin]

/-- The inverse translate adds the present observation. Its conditional entropy
given the future therefore equals the entropy rate. -/
theorem partitionEntropyRate_eq_conditionalLabelEntropy_futureLabel_comp_symm (T : X ≃ᵐ X)
    (hT : MeasurePreserving T μ μ) (hb : Measurable b)
    (hfin : TauCeti.countablePartitionEntropy μ b ≠ ∞) :
    TauCeti.partitionEntropyRate μ T b =
      conditionalLabelEntropy μ (futureLabel T b ∘ T.symm) (futureLabel T b) := by
  let := nonempty_of_isProbabilityMeasure μ
  rw [partitionEntropyRate_eq_conditionalLabelEntropy_futureLabel hT hb hfin]
  have hf := measurable_futureLabel hT.measurable hb
  apply conditionalLabelEntropy_congr_left_of_ae hf hb (hf.comp T.symm.measurable)
  filter_upwards [ae_ae_conditionalMeasure_eq hf μ] with x hx
  filter_upwards [hx] with y hy
  have h := Set.ext_iff.mp (preimage_futureLabel_comp_symm_singleton T b x) y
  simp only [mem_preimage, mem_singleton_iff, mem_inter_iff] at h
  exact (h.trans (and_iff_left hy)).symm

end Countable

variable [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] {a : X → Y}

/-- Conditional entropy of any increasing partition is bounded by total
entropy. The partition itself can have uncountably many atoms. -/
theorem conditionalLabelEntropy_le_measureEntropy (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ)
    (ha : Measurable a)
    (hinc : ∀ᵐ x ∂μ, (a ∘ T.symm) ⁻¹' {a (T.symm x)} ⊆ a ⁻¹' {a x}) :
    conditionalLabelEntropy μ (a ∘ T.symm) a ≤ TauCeti.measureEntropy μ T := by
  let s := {x | ∀ j : ℕ, (a ∘ T.symm) ⁻¹' {a (T.symm (T^[j] x))} ⊆ a ⁻¹' {a (T^[j] x)}}
  have hs : ∀ᵐ x ∂μ, x ∈ s := ae_all_iff.mpr fun j ↦
    (hT.iterate j).quasiMeasurePreserving.ae hinc
  have href (x : X) (hx : x ∈ s) (y : X) (h : a y = a x) (j : ℕ) :
      a (T^[j] y) = a (T^[j] x) := by
    induction j with
    | zero => exact h
    | succ j ih =>
      apply hx (j + 1)
      simp only [mem_preimage, mem_singleton_iff, Function.comp_apply, Function.iterate_succ_apply',
        T.symm_apply_apply, ih]
  apply conditionalLabelEntropy_le_of_forall_comp_le (ha.comp T.symm.measurable) ha
  intro n p hp
  let b := p ∘ (a ∘ T.symm)
  have hb : Measurable b := hp.comp (ha.comp T.symm.measurable)
  refine le_trans ?_ (TauCeti.partitionEntropyRate_le_measureEntropy_of_finite T hb)
  rw [partitionEntropyRate_eq_conditionalLabelEntropy_futureLabel hT hb
    (TauCeti.countablePartitionEntropy_ne_top μ b)]
  apply conditionalLabelEntropy_anti ha hb (measurable_futureLabel hT.measurable hb) hs
  intro x hx y _ hy
  funext j
  simp only [futureLabel_apply, b, Function.comp_apply, Function.iterate_succ_apply',
    T.symm_apply_apply, href x hx y hy j]

end TauCeti
