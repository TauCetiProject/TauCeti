/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.ConditionalLabelEntropy
public import TauCeti.Dynamics.Ergodic.Action.Factor.Disintegration
public import TauCeti.Probability.Kernel.Composition.Invariance
import TauCeti.Probability.Kernel.Invariance

/-!
# Conditional measures and masses of labels

* `conditionalMeasure` evaluates the disintegration at the observed label.
* `MeasurePreserving.conditionalMeasure_equivariant` describes how an invariant partition
  transports its conditional laws.
* `conditionalMass` is the probability of the observed atom under this measure.
* `conditionalLabelEntropy_eq_lintegral_mass` computes conditional entropy as the mean
  information of that mass. It applies to labels with uncountably many values.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti

variable {X Y Z : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [MeasurableSpace Y] [MeasurableSpace Z]
  {μ : Measure X} [IsFiniteMeasure μ] {a : X → Y} {b : X → Z}

/-- The conditional distribution at the observed label. -/
noncomputable def conditionalMeasure (μ : Measure X) [IsFiniteMeasure μ]
    (a : X → Y) (x : X) : Measure X :=
  factorDisintegration a μ (a x)

theorem conditionalMeasure_def (μ : Measure X) [IsFiniteMeasure μ] (a : X → Y) (x : X) :
    conditionalMeasure μ a x = factorDisintegration a μ (a x) := (rfl)

instance (μ : Measure X) [IsFiniteMeasure μ] (a : X → Y) (x : X) :
    IsProbabilityMeasure (conditionalMeasure μ a x) := by
  rw [conditionalMeasure_def]
  infer_instance

/-- Points with the same label have the same conditional measure. -/
theorem conditionalMeasure_congr {x y : X} (h : a y = a x) :
    conditionalMeasure μ a y = conditionalMeasure μ a x := by
  rw [conditionalMeasure_def, conditionalMeasure_def, h]

/-- Averaging the conditional law of the point over its label recovers the measure. -/
theorem _root_.Measurable.bind_conditionalMeasure (ha : Measurable a) :
    μ.bind (conditionalMeasure μ a) = μ := by
  have h : MeasurePreserving a μ (μ.map a) := ⟨ha, rfl⟩
  have he : (μ.map a).bind (factorDisintegration a μ) = μ := factorDisintegration_comp h
  rw [Measure.bind_map ha.aemeasurable (factorDisintegration a μ).measurable.aemeasurable] at he
  simpa only [funext (conditionalMeasure_def μ a)] using he

/-- Integrating the conditional measures recovers the original integral. -/
theorem lintegral_conditionalMeasure (ha : Measurable a) {f : X → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x, ∫⁻ y, f y ∂conditionalMeasure μ a x ∂μ = ∫⁻ x, f x ∂μ := by
  have h : MeasurePreserving a μ (μ.map a) := ⟨ha, rfl⟩
  simp_rw [conditionalMeasure_def]
  rw [← lintegral_map (hf.lintegral_kernel (κ := factorDisintegration a μ)) ha,
    ← Measure.lintegral_bind (factorDisintegration a μ).measurable.aemeasurable hf.aemeasurable,
    factorDisintegration_comp h]

/-- Almost every conditional measure inherits each almost sure property. -/
theorem ae_ae_conditionalMeasure_of_ae (ha : Measurable a) {p : X → Prop}
    (hp : ∀ᵐ x ∂μ, p x) : ∀ᵐ x ∂μ, ∀ᵐ y ∂conditionalMeasure μ a x, p y := by
  have h : MeasurePreserving a μ (μ.map a) := ⟨ha, rfl⟩
  simp_rw [conditionalMeasure_def]
  exact ae_of_ae_map ha.aemeasurable (Measure.ae_ae_of_ae_comp
    (p := p) (κ := factorDisintegration a μ) (by rw [factorDisintegration_comp h]; exact hp))

/-- Almost every conditional measure gives full mass to its conditioning atom. -/
theorem ae_ae_conditionalMeasure_eq [MeasurableEq Y] (ha : Measurable a) (μ : Measure X)
    [IsFiniteMeasure μ] : ∀ᵐ x ∂μ, ∀ᵐ y ∂conditionalMeasure μ a x, a y = a x := by
  have h : MeasurePreserving a μ (μ.map a) := ⟨ha, rfl⟩
  simp_rw [conditionalMeasure_def]
  exact ae_of_ae_map ha.aemeasurable (ae_ae_factorDisintegration h)

/-- The kernel that samples a point with the observed label preserves the measure. -/
theorem _root_.Measurable.invariant_factorDisintegration_comap (ha : Measurable a)
    (μ : Measure X) [IsFiniteMeasure μ] : ((factorDisintegration a μ).comap a ha).Invariant μ := by
  have heq := Measurable.bind_conditionalMeasure (μ := μ) ha
  rw [funext (conditionalMeasure_def μ a)] at heq
  exact heq

section

variable [MeasurableEq Y] {T : X ≃ᵐ X}

/-- A conditional sample has almost surely the same label as the original point. -/
theorem _root_.Measurable.ae_ae_comap_label_eq (ha : Measurable a)
    (μ : Measure X) [IsFiniteMeasure μ] :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂(factorDisintegration a μ).comap a ha x, a y = a x := by
  simp only [Kernel.comap_apply, ← conditionalMeasure_def]
  exact ae_ae_conditionalMeasure_eq ha μ

/-- The conditional kernel has the same row at the original point and a conditional sample. -/
theorem _root_.Measurable.ae_ae_factorDisintegration_comap_eq (ha : Measurable a)
    (μ : Measure X) [IsFiniteMeasure μ] :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂(factorDisintegration a μ).comap a ha x,
      (factorDisintegration a μ).comap a ha y = (factorDisintegration a μ).comap a ha x := by
  filter_upwards [ha.ae_ae_comap_label_eq μ] with x hx
  filter_upwards [hx] with y hy using congrArg (factorDisintegration a μ) hy

/-- Conditional laws of an invariant partition commute with the dynamics. -/
theorem _root_.MeasureTheory.MeasurePreserving.conditionalMeasure_equivariant
    (hT : MeasurePreserving T μ μ) (ha : Measurable a)
    (hi : ∀ x y, a (T y) = a (T x) ↔ a y = a x) :
    ∀ᵐ x ∂μ, (conditionalMeasure μ a x).map T = conditionalMeasure μ a (T x) := by
  let κ := (factorDisintegration a μ).comap a ha
  let ρ := (κ.comap T.symm T.symm.measurable).map T
  have hκ : κ.Invariant μ := ha.invariant_factorDisintegration_comap μ
  have hr (x : X) : ρ x = (κ (T.symm x)).map T :=
    Kernel.map_apply _ T.measurable _
  have hρ : ρ.Invariant μ := by
    have hinv := Kernel.Invariant.map_of_map_apply (κ := κ) (η := ρ) (μ := μ) T.measurable
      (fun x ↦ by rw [hr, T.symm_apply_apply]) hκ
    rw [hT.map_eq] at hinv
    exact hinv
  have hmem := ha.ae_ae_comap_label_eq μ
  have he : κ =ᵐ[μ] ρ := by
    apply Kernel.ae_eq_of_invariant hκ hρ
    · filter_upwards [(MeasurePreserving.symm T hT).quasiMeasurePreserving.ae hmem] with x hx
      rw [hr]
      rw [T.measurableEmbedding.ae_map_iff]
      filter_upwards [hx] with y hy
      apply congrArg (factorDisintegration a μ)
      simpa only [T.apply_symm_apply] using (hi (T.symm x) y).mpr hy
    · filter_upwards [hmem] with x hx
      filter_upwards [hx] with y hy
      rw [hr, hr]
      apply congrArg (Measure.map T)
      apply congrArg (factorDisintegration a μ)
      apply (hi _ _).mp
      simpa only [T.apply_symm_apply] using hy
    · exact ha.ae_ae_factorDisintegration_comap_eq μ
  filter_upwards [hT.quasiMeasurePreserving.ae he] with x hx
  rw [hr, T.symm_apply_apply] at hx
  rw [conditionalMeasure_def, conditionalMeasure_def]
  exact hx.symm

end

/-- The probability of the observed atom of `b` given `a`. -/
noncomputable def conditionalMass (μ : Measure X) [IsFiniteMeasure μ] (b : X → Z)
    (a : X → Y) (x : X) : ℝ≥0∞ :=
  conditionalMeasure μ a x (b ⁻¹' {b x})

omit [MeasurableSpace Z] in
theorem conditionalMass_def (μ : Measure X) [IsFiniteMeasure μ] (b : X → Z) (a : X → Y)
    (x : X) : conditionalMass μ b a x = conditionalMeasure μ a x (b ⁻¹' {b x}) := (rfl)

omit [MeasurableSpace Z] in
@[simp] theorem conditionalMass_le_one (x : X) : conditionalMass μ b a x ≤ 1 := by
  rw [conditionalMass_def]
  exact prob_le_one

/-- The mass of the observed atom is a measurable function of the point. -/
theorem measurable_conditionalMass [MeasurableEq Z] (hb : Measurable b)
    (ha : Measurable a) : Measurable (conditionalMass μ b a) := by
  have hf (x : X) : Prod.mk x ⁻¹' {p : X × X | b p.2 = b p.1} = b ⁻¹' {b x} := by
    ext y
    simp
  have he : conditionalMass μ b a = fun x ↦
      (factorDisintegration a μ).comap a ha x (Prod.mk x ⁻¹' {p : X × X | b p.2 = b p.1}) := by
    funext x
    rw [conditionalMass_def, conditionalMeasure_def, Kernel.comap_apply, hf]
  rw [he]
  exact ((factorDisintegration a μ).comap a ha).measurable_kernel_prodMk_left
    (measurableSet_eq_fun (hb.comp measurable_snd) (hb.comp measurable_fst))

/-- Conditional entropy can be computed by measuring the fibers of the
observed label under the conditional law of the original point. -/
theorem conditionalLabelEntropy_eq_lintegral_mass [StandardBorelSpace Z] [Nonempty Z]
    (ha : Measurable a) (hb : Measurable b) :
    conditionalLabelEntropy μ b a = ∫⁻ x, atomInformation (conditionalMass μ b a x) ∂μ := by
  rw [conditionalLabelEntropy_def]
  have h := condDistrib_comp (μ := μ) ha.aemeasurable aemeasurable_id hb
  apply lintegral_congr_ae
  filter_upwards [ae_of_ae_map ha.aemeasurable h] with x hx
  -- Evaluate the kernel identity at the observed conditioning label.
  simp only [Function.comp_id] at hx
  rw [hx, Kernel.map_apply _ hb, Measure.map_apply hb (measurableSet_singleton _),
    conditionalMass_def, conditionalMeasure_def, factorDisintegration_def]

end TauCeti
