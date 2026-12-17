/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Lebesgue.FiberRatio
public import TauCeti.InformationTheory.AtomComparison
public import Mathlib.Probability.Kernel.CondDistrib

/-!
# Conditional entropy for labels with uncountably many values

Conditioning on the label `a` gives a probability on the atom of `a`
through the current point. The conditional entropy of `b` given `a`
integrates the information of the atom of `b` under that probability.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti

variable {X Y Z : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [MeasurableSpace Y] [MeasurableSpace Z]
  {μ : Measure X} [IsFiniteMeasure μ] {a : X → Y} {b : X → Z}

/-- The conditional distribution at the observed label. -/
noncomputable abbrev conditionalMeasure (μ : Measure X) [IsFiniteMeasure μ]
    (a : X → Y) (x : X) : Measure X :=
  condDistrib id a μ (a x)

/-- Disintegration into the conditional measures. -/
theorem lintegral_conditionalMeasure (ha : Measurable a) {f : X → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x, ∫⁻ y, f y ∂conditionalMeasure μ a x ∂μ = ∫⁻ x, f x ∂μ := by
  rw [← lintegral_map (hf.lintegral_kernel (κ := condDistrib id a μ)) ha,
    ← Measure.lintegral_bind (condDistrib id a μ).measurable.aemeasurable hf.aemeasurable,
    condDistrib_comp_map ha.aemeasurable aemeasurable_id, Measure.map_id]

/-- Almost every conditional law inherits each almost sure property. -/
theorem ae_conditionalMeasure (ha : Measurable a) {p : X → Prop}
    (hp : ∀ᵐ x ∂μ, p x) : ∀ᵐ x ∂μ, ∀ᵐ y ∂conditionalMeasure μ a x, p y := by
  have he := condDistrib_comp_map (μ := μ) ha.aemeasurable aemeasurable_id
  rw [Measure.map_id] at he
  exact ae_of_ae_map ha.aemeasurable (Measure.ae_ae_of_ae_comp
    (p := p) (κ := condDistrib id a μ) (by rw [he]; exact hp))

/-- The conditional measure gives full mass to the observed atom. -/
theorem ae_mem_atom [MeasurableEq Y] (ha : Measurable a) (μ : Measure X)
    [IsFiniteMeasure μ] : ∀ᵐ x ∂μ, ∀ᵐ y ∂conditionalMeasure μ a x, a y = a x := by
  have h : ∀ᵐ p ∂(μ.map a ⊗ₘ condDistrib id a μ), a p.2 = p.1 := by
    rw [compProd_map_condDistrib ha.aemeasurable aemeasurable_id]
    apply (ae_map_iff (ha.prodMk measurable_id).aemeasurable
      (measurableSet_eq_fun (ha.comp measurable_snd) measurable_fst)).mpr
    exact Filter.Eventually.of_forall fun _ ↦ rfl
  exact ae_of_ae_map ha.aemeasurable (Measure.ae_ae_of_ae_compProd h)

/-- The probability of the observed atom of `b` given `a`. -/
noncomputable def conditionalMass (μ : Measure X) [IsFiniteMeasure μ] (b : X → Z)
    (a : X → Y) (x : X) : ℝ≥0∞ :=
  conditionalMeasure μ a x (b ⁻¹' {b x})

omit [MeasurableSpace Z] in
theorem conditionalMass_le_one (x : X) : conditionalMass μ b a x ≤ 1 :=
  prob_le_one

theorem measurable_conditionalMass [MeasurableEq Z] (hb : Measurable b)
    (ha : Measurable a) : Measurable (conditionalMass μ b a) :=
  ((condDistrib id a μ).comap a ha).measurable_kernel_prodMk_left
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
  change condDistrib b a μ (a x) = _ at hx
  rw [hx, Kernel.map_apply _ hb, Measure.map_apply hb (measurableSet_singleton _)]
  rfl

variable [MeasurableEq Y] [MeasurableEq Z]

/-- The mean ratio estimate for comparison laws on the coarse atoms.
The comparison law only has to be constant along almost every coarse atom. -/
theorem lintegral_conditionalMass_ratio_le {ν : X → Measure X} (ha : Measurable a)
    (hb : Measurable b) (hν : ∀ᵐ x ∂μ, IsProbabilityMeasure (ν x))
    (hconst : ∀ᵐ x ∂μ, ∀ᵐ y ∂conditionalMeasure μ a x, ν y = ν x)
    (hm : Measurable (fun x ↦ ν x (b ⁻¹' {b x}))) :
    ∫⁻ x, ν x (b ⁻¹' {b x}) / conditionalMass μ b a x ∂μ ≤ μ univ := by
  have hdiv : Measurable (fun x ↦ ν x (b ⁻¹' {b x}) / conditionalMass μ b a x) :=
    hm.div (measurable_conditionalMass hb ha)
  rw [← lintegral_conditionalMeasure ha hdiv]
  calc
    _ ≤ ∫⁻ _x, (1 : ℝ≥0∞) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hν, hconst, ae_mem_atom ha μ] with x hx hc hmem
      have h := lintegral_measure_fiber_div_le (conditionalMeasure μ a x) (ν x) hb rfl
      rw [measure_univ] at h
      apply le_trans _ h
      apply lintegral_mono_ae
      filter_upwards [hc, hmem] with y hy hya
      rw [conditionalMass, show conditionalMeasure μ a y = conditionalMeasure μ a x from
        congrArg (condDistrib id a μ) hya, hy]
    _ = μ univ := by rw [lintegral_const, one_mul]

/-- Equality of the observed masses identifies almost every conditional
distribution of the fine label. -/
theorem conditionalMass_ae_eq_iff_map {ν : X → Measure X} (ha : Measurable a)
    (hb : Measurable b) (hν : ∀ᵐ x ∂μ, IsProbabilityMeasure (ν x))
    (hconst : ∀ᵐ x ∂μ, ∀ᵐ y ∂conditionalMeasure μ a x, ν y = ν x)
    (hne : ∀ᵐ x ∂μ, ν x (b ⁻¹' {b x}) ≠ 0) :
    (conditionalMass μ b a =ᵐ[μ] fun x ↦ ν x (b ⁻¹' {b x})) ↔
      ∀ᵐ x ∂μ, (conditionalMeasure μ a x).map b = (ν x).map b := by
  constructor
  · intro he
    filter_upwards [hν, hconst, ae_mem_atom ha μ, ae_conditionalMeasure ha hne,
      ae_conditionalMeasure ha he] with x hx hc hmem hn he'
    apply Measure.map_eq_of_measure_fiber_eq (by rw [measure_univ, measure_univ]) hb
    · filter_upwards [hc, hn] with y hy hyn
      rw [← hy]
      exact hyn
    filter_upwards [hc, hmem, he'] with y hy hya hye
    rw [← hy, ← show conditionalMeasure μ a y = conditionalMeasure μ a x from
        congrArg (condDistrib id a μ) hya]
    exact hye
  · intro he
    filter_upwards [he] with x hx
    have hs := measurableSet_singleton (b x)
    have he' := congrArg (fun ρ : Measure Z ↦ ρ {b x}) hx
    rw [Measure.map_apply hb hs, Measure.map_apply hb hs] at he'
    exact he'

omit [MeasurableEq Z] in
/-- Comparison with normalized leaf volumes. Equality identifies the entire
conditional law of the refined label on almost every coarse atom. -/
theorem conditionalLabelEntropy_bound_and_equality [StandardBorelSpace Z] [Nonempty Z]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} (hT : MeasurePreserving T μ μ) (ha : Measurable a) (hb : Measurable b)
    {ν : X → Measure X} (hν : ∀ᵐ x ∂μ, IsProbabilityMeasure (ν x))
    (hconst : ∀ᵐ x ∂μ, ∀ᵐ y ∂conditionalMeasure μ a x, ν y = ν x)
    (hm : Measurable (fun x ↦ ν x (b ⁻¹' {b x})))
    {w : X → ℝ≥0∞} (hw : Measurable w) (hw0 : ∀ᵐ x ∂μ, w x ≠ 0)
    (hwf : ∀ᵐ x ∂μ, w x ≠ ∞) {c : ℝ≥0∞} (hcf : c ≠ ∞)
    (he : ∀ᵐ x ∂μ, ν x (b ⁻¹' {b x}) = w (T x) / (c * w x)) :
    conditionalLabelEntropy μ b a ≤ ENNReal.ofReal (Real.log c.toReal) ∧
    (conditionalLabelEntropy μ b a = ENNReal.ofReal (Real.log c.toReal) ↔
      ∀ᵐ x ∂μ, (conditionalMeasure μ a x).map b = (ν x).map b) := by
  have hQ1 : ∀ᵐ x ∂μ, ν x (b ⁻¹' {b x}) ≤ 1 := by
    filter_upwards [hν] with x hx using prob_le_one
  obtain ⟨hne, hmean⟩ := hT.information_of_volume_ratio (Q := fun x ↦ ν x (b ⁻¹' {b x}))
    hw.aemeasurable hw0 hwf hcf he hQ1
  have hratio := lintegral_conditionalMass_ratio_le ha hb hν hconst hm
  rw [measure_univ] at hratio
  rw [conditionalLabelEntropy_eq_lintegral_mass ha hb, ← hmean,
    ← conditionalMass_ae_eq_iff_map ha hb hν hconst hne]
  exact AEMeasurable.information_bound_and_equality
    (measurable_conditionalMass hb ha).aemeasurable hm.aemeasurable
    (Filter.Eventually.of_forall conditionalMass_le_one) hratio
    (hmean.symm ▸ ENNReal.ofReal_ne_top)

end TauCeti
