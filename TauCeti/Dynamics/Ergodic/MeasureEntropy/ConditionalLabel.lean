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

variable {X Y Z : Type*} [MeasurableSpace X] [mZ : MeasurableSpace Z]
  {μ : Measure X} {b : X → Z}

/-- The label at all positive times, with time zero omitted. -/
def futureLabel (T : X → X) (b : X → Z) (x : X) (n : ℕ) := b (T^[n + 1] x)

omit [MeasurableSpace X] [MeasurableSpace Z] in
@[simp] theorem futureLabel_apply (T : X → X) (b : X → Z) (x : X) (n : ℕ) :
    futureLabel T b x n = b (T^[n + 1] x) := (rfl)

omit [MeasurableSpace X] [MeasurableSpace Z] in
/-- Reading a coordinate of the future label gives the observation at that time. -/
theorem eval_comp_futureLabel (T : X → X) (b : X → Z) (j : ℕ) :
    (fun f : ℕ → Z ↦ f j) ∘ futureLabel T b = b ∘ T^[j + 1] :=
  funext fun x ↦ futureLabel_apply T b x j

/-- Measurability of the observations at each positive time gives a measurable label. -/
theorem measurable_futureLabel {T : X → X} (hT : Measurable T) (hb : Measurable b) :
    Measurable (futureLabel T b) := by
  refine measurable_pi_iff.mpr fun n ↦ ?_
  simp only [futureLabel_apply]
  exact hb.comp (hT.iterate (n + 1))

omit [MeasurableSpace X] in
/-- The future label generates the sigma algebra of all positive times. -/
theorem comap_futureLabel (T : X → X) (b : X → Z) :
    MeasurableSpace.comap (futureLabel T b) inferInstance =
      ⨆ j : ℕ, mZ.comap (b ∘ T^[j + 1]) := by
  rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  simp only [MeasurableSpace.comap_comp, eval_comp_futureLabel]

omit [MeasurableSpace Z] in
/-- Translating the future label adds the present observation. -/
theorem atom_futureLabel_comp (T : X ≃ᵐ X) (b : X → Z) (x : X) :
    (futureLabel T b ∘ T.symm) ⁻¹' {(futureLabel T b ∘ T.symm) x} =
      b ⁻¹' {b x} ∩ futureLabel T b ⁻¹' {futureLabel T b x} := by
  ext y
  simp only [mem_inter_iff, mem_preimage, mem_singleton_iff,
    Function.comp_apply, funext_iff, futureLabel_apply,
    Function.iterate_succ_apply, T.apply_symm_apply]
  exact ⟨fun h ↦ ⟨h 0, fun n ↦ h (n + 1)⟩, fun h n ↦ by cases n with
    | zero => exact h.1
    | succ n => exact h.2 n⟩

variable [StandardBorelSpace X] [IsProbabilityMeasure μ]

section Countable

variable [Nonempty Z] [Countable Z] [MeasurableSingletonClass Z]

/-- The entropy of the present observation given the future equals the rate. -/
theorem conditionalLabelEntropy_futureLabel {T : X → X} (hT : MeasurePreserving T μ μ)
    (hb : Measurable b) (hfin : TauCeti.countablePartitionEntropy μ b ≠ ∞) :
    conditionalLabelEntropy μ b (futureLabel T b) = TauCeti.partitionEntropyRate μ T b := by
  let := nonempty_of_isProbabilityMeasure μ
  rw [conditionalLabelEntropy_eq_condExpCountablePartitionEntropy hb
    (measurable_futureLabel hT.measurable hb), comap_futureLabel,
    TauCeti.partitionEntropyRate_eq_condExpCountablePartitionEntropy_future hT hb hfin]

/-- The translated label and the present observation have equal conditional
entropy given the future. Thus this refinement computes the entropy rate. -/
theorem conditionalLabelEntropy_futureLabel_comp (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ)
    (hb : Measurable b) (hfin : TauCeti.countablePartitionEntropy μ b ≠ ∞) :
    conditionalLabelEntropy μ (futureLabel T b ∘ T.symm) (futureLabel T b) =
      TauCeti.partitionEntropyRate μ T b := by
  let := nonempty_of_isProbabilityMeasure μ
  rw [← conditionalLabelEntropy_futureLabel hT hb hfin]
  have hf := measurable_futureLabel hT.measurable hb
  rw [conditionalLabelEntropy_eq_lintegral_mass hf (hf.comp T.symm.measurable),
    conditionalLabelEntropy_eq_lintegral_mass hf hb]
  apply lintegral_congr_ae
  filter_upwards [ae_ae_conditionalMeasure_eq hf μ] with x hx
  apply congrArg atomInformation
  rw [conditionalMass_def, conditionalMass_def, atom_futureLabel_comp]
  apply measure_congr
  filter_upwards [hx] with y hy
  exact and_iff_left hy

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
  rw [← conditionalLabelEntropy_futureLabel hT hb (TauCeti.countablePartitionEntropy_ne_top μ b)]
  apply conditionalLabelEntropy_anti ha hb (measurable_futureLabel hT.measurable hb) hs
  intro x hx y _ hy
  funext j
  simp only [futureLabel_apply, b, Function.comp_apply, Function.iterate_succ_apply',
    T.symm_apply_apply, href x hx y hy j]

end TauCeti
