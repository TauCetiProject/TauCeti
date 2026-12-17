/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Lebesgue.FiberRatio
public import TauCeti.InformationTheory.AtomComparison
public import TauCeti.Probability.Kernel.CondDistrib

/-!
# Conditional entropy for labels with uncountably many values

Compare the conditional mass of an observed label with a second law
that is constant on almost every conditioning atom. A bound on the mean
ratio gives an upper bound on entropy. Equality identifies the two label
laws almost everywhere. When the comparison masses are ratios of weights
along a measure preserving transformation, the bound is the logarithm of
the scale factor.

* `lintegral_conditionalMass_ratio_le` bounds the integral of the mass ratio.
* `conditionalMass_ae_eq_iff_map` identifies equality of label laws from the masses.
* `conditionalLabelEntropy_bound_and_equality` gives the bound and its equality case.

The comparison follows G. A. Margulis and G. M. Tomanov,
*Invariant measures for actions of unipotent groups over local fields on homogeneous spaces*,
Invent. Math. 116 (1994), §9.3 and Proposition 9.6, pp. 381–385.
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
  condDistrib id a μ (a x)

theorem conditionalMeasure_def (μ : Measure X) [IsFiniteMeasure μ] (a : X → Y) (x : X) :
    conditionalMeasure μ a x = condDistrib id a μ (a x) := (rfl)

instance (μ : Measure X) [IsFiniteMeasure μ] (a : X → Y) (x : X) :
    IsProbabilityMeasure (conditionalMeasure μ a x) := by
  rw [conditionalMeasure_def]
  infer_instance

theorem conditionalMeasure_congr {x y : X} (h : a y = a x) :
    conditionalMeasure μ a y = conditionalMeasure μ a x := by
  rw [conditionalMeasure_def, conditionalMeasure_def, h]

theorem lintegral_conditionalMeasure (ha : Measurable a) {f : X → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x, ∫⁻ y, f y ∂conditionalMeasure μ a x ∂μ = ∫⁻ x, f x ∂μ :=
  lintegral_condDistrib_id ha hf

theorem ae_conditionalMeasure (ha : Measurable a) {p : X → Prop}
    (hp : ∀ᵐ x ∂μ, p x) : ∀ᵐ x ∂μ, ∀ᵐ y ∂conditionalMeasure μ a x, p y :=
  ae_ae_condDistrib_id ha hp

theorem ae_ae_conditionalMeasure_eq [MeasurableEq Y] (ha : Measurable a) (μ : Measure X)
    [IsFiniteMeasure μ] : ∀ᵐ x ∂μ, ∀ᵐ y ∂conditionalMeasure μ a x, a y = a x :=
  ae_ae_condDistrib_id_eq ha μ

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
  -- Evaluate the kernel identity at the observed conditioning label.
  change condDistrib b a μ (a x) = _ at hx
  rw [hx, Kernel.map_apply _ hb, Measure.map_apply hb (measurableSet_singleton _),
    conditionalMass_def, conditionalMeasure_def]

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
      filter_upwards [hν, hconst, ae_ae_conditionalMeasure_eq ha μ] with x hx hc hmem
      have h := lintegral_measure_fiber_div_le (conditionalMeasure μ a x) (ν x) hb rfl
      rw [measure_univ] at h
      apply le_trans _ h
      apply lintegral_mono_ae
      filter_upwards [hc, hmem] with y hy hya
      rw [conditionalMass_def, conditionalMeasure_congr hya, hy]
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
    filter_upwards [hν, hconst, ae_ae_conditionalMeasure_eq ha μ, ae_conditionalMeasure ha hne,
      ae_conditionalMeasure ha he] with x hx hc hmem hn he'
    apply Measure.map_eq_of_measure_fiber_eq (by rw [measure_univ, measure_univ]) hb
    · filter_upwards [hc, hn] with y hy hyn
      rw [← hy]
      exact hyn
    filter_upwards [hc, hmem, he'] with y hy hya hye
    rw [← hy, ← conditionalMeasure_congr (μ := μ) hya]
    rw [conditionalMass_def] at hye
    exact hye
  · intro he
    filter_upwards [he] with x hx
    have hs := measurableSet_singleton (b x)
    have he' := congrArg (fun ρ : Measure Z ↦ ρ {b x}) hx
    rw [Measure.map_apply hb hs, Measure.map_apply hb hs] at he'
    rwa [conditionalMass_def]

omit [MeasurableEq Z] in
/-- Conditional entropy is at most the mean information under a comparison
law that is constant on almost every conditioning atom. When this mean
is finite, equality holds exactly when the two label laws agree almost everywhere. -/
theorem conditionalLabelEntropy_le_and_eq_iff [StandardBorelSpace Z] [Nonempty Z]
    {μ : Measure X} [IsProbabilityMeasure μ] (ha : Measurable a) (hb : Measurable b)
    {ν : X → Measure X} (hν : ∀ᵐ x ∂μ, IsProbabilityMeasure (ν x))
    (hconst : ∀ᵐ x ∂μ, ∀ᵐ y ∂conditionalMeasure μ a x, ν y = ν x)
    (hm : Measurable (fun x ↦ ν x (b ⁻¹' {b x})))
    (hfin : (∫⁻ x, atomInformation (ν x (b ⁻¹' {b x})) ∂μ) ≠ ∞) :
    conditionalLabelEntropy μ b a ≤ ∫⁻ x, atomInformation (ν x (b ⁻¹' {b x})) ∂μ ∧
    (conditionalLabelEntropy μ b a = (∫⁻ x, atomInformation (ν x (b ⁻¹' {b x})) ∂μ) ↔
      ∀ᵐ x ∂μ, (conditionalMeasure μ a x).map b = (ν x).map b) := by
  have hne : ∀ᵐ x ∂μ, ν x (b ⁻¹' {b x}) ≠ 0 := by
    filter_upwards [ae_lt_top' (measurable_atomInformation.comp hm).aemeasurable hfin] with x hx
    exact mt atomInformation_eq_top_iff.mpr hx.ne
  have hratio := lintegral_conditionalMass_ratio_le ha hb hν hconst hm
  rw [measure_univ] at hratio
  rw [conditionalLabelEntropy_eq_lintegral_mass ha hb,
    ← conditionalMass_ae_eq_iff_map ha hb hν hconst hne]
  exact lintegral_atomInformation_le_and_eq_iff
    (measurable_conditionalMass hb ha).aemeasurable hm.aemeasurable
    (Filter.Eventually.of_forall conditionalMass_le_one) hratio hfin

omit [MeasurableEq Z] in
/-- If the comparison masses are w(T x) / (c * w(x)), then H(b | a) ≤ log c.
Equality holds exactly when the conditional distribution of b agrees almost everywhere
with the image of the comparison law under b. -/
theorem conditionalLabelEntropy_bound_and_equality [StandardBorelSpace Z] [Nonempty Z]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} (hT : MeasurePreserving T μ μ) (ha : Measurable a) (hb : Measurable b)
    {ν : X → Measure X} (hν : ∀ᵐ x ∂μ, IsProbabilityMeasure (ν x))
    (hconst : ∀ᵐ x ∂μ, ∀ᵐ y ∂conditionalMeasure μ a x, ν y = ν x)
    (hm : Measurable (fun x ↦ ν x (b ⁻¹' {b x})))
    {w : X → ℝ≥0∞} (hw : AEMeasurable w μ) (hw0 : ∀ᵐ x ∂μ, w x ≠ 0)
    (hwf : ∀ᵐ x ∂μ, w x ≠ ∞) {c : ℝ≥0∞} (hcf : c ≠ ∞)
    (he : ∀ᵐ x ∂μ, ν x (b ⁻¹' {b x}) = w (T x) / (c * w x)) :
    conditionalLabelEntropy μ b a ≤ ENNReal.ofReal (Real.log c.toReal) ∧
    (conditionalLabelEntropy μ b a = ENNReal.ofReal (Real.log c.toReal) ↔
      ∀ᵐ x ∂μ, (conditionalMeasure μ a x).map b = (ν x).map b) := by
  have hQ1 : ∀ᵐ x ∂μ, ν x (b ⁻¹' {b x}) ≤ 1 := by
    filter_upwards [hν] with x hx using prob_le_one
  obtain ⟨-, hmean⟩ := lintegral_atomInformation_eq_of_volume_ratio hT
    (Q := fun x ↦ ν x (b ⁻¹' {b x})) hw hw0 hwf hcf he hQ1
  rw [← hmean]
  exact conditionalLabelEntropy_le_and_eq_iff ha hb hν hconst hm
    (hmean.symm ▸ ENNReal.ofReal_ne_top)

end TauCeti
