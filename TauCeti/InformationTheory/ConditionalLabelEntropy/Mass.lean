/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.ConditionalLabelEntropy
public import TauCeti.Dynamics.Ergodic.Action.Factor.Disintegration
public import TauCeti.Probability.Kernel.Invariance

/-!
# Conditional measures and masses of labels

* `conditionalMeasure` evaluates the disintegration at the observed label.
* `MeasurePreserving.conditionalMeasure_equivariant` describes how a measure-preserving map
  transports conditional laws when the source label and the target label pulled back to the
  source have the same atoms.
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

section

variable {X' Y' : Type*} [MeasurableSpace X'] [StandardBorelSpace X'] [Nonempty X']
  [MeasurableEq Y] [MeasurableSpace Y'] [MeasurableEq Y']
  {ν : Measure X'} [IsFiniteMeasure ν] {T : X → X'} {a' : X' → Y'}

/-- Let `T` preserve finite measures between standard Borel spaces. Suppose the measurable
labels `a` and `a'` take values in spaces with measurable diagonals. If `a` and `a' ∘ T` have
the same atoms, then `T` sends almost every conditional measure given `a` to the conditional
measure given `a'` at the image point. -/
theorem _root_.MeasureTheory.MeasurePreserving.conditionalMeasure_equivariant
    (hT : MeasurePreserving T μ ν) (ha : Measurable a) (ha' : Measurable a')
    (hi : ∀ x y, a' (T y) = a' (T x) ↔ a y = a x) :
    ∀ᵐ x ∂μ, (conditionalMeasure μ a x).map T = conditionalMeasure ν a' (T x) := by
  have hp := (ha'.measurePreserving ν).comp hT
  have hb := hp.measurable
  have he := factorDisintegration_map_ae_eq hp hT.measurable ha' rfl
  simp only [hT.map_eq] at he
  have hk := Kernel.Invariant.ae_eq (hb.invariant_factorDisintegration_comap μ)
    (ha.invariant_factorDisintegration_comap μ)
    (by
      filter_upwards [ae_ae_conditionalMeasure_eq ha μ] with x hx
      rw [conditionalMeasure_def] at hx
      simp only [Kernel.comap_apply]
      exact hx.mono fun y hy ↦ congrArg (factorDisintegration (a' ∘ T) μ) ((hi x y).mpr hy))
    (by
      filter_upwards [ae_ae_conditionalMeasure_eq hb μ] with x hx
      rw [conditionalMeasure_def] at hx
      simp only [Kernel.comap_apply]
      exact hx.mono fun y hy ↦ congrArg (factorDisintegration a μ) ((hi x y).mp hy))
    (hb.ae_ae_factorDisintegration_comap_eq μ)
  filter_upwards [hp.quasiMeasurePreserving.ae he, hk] with x hx hy
  simp only [Kernel.comap_apply] at hy
  simp only [Kernel.map_apply _ hT.measurable, hy] at hx
  simpa only [conditionalMeasure_def, Function.comp_apply] using hx.symm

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
