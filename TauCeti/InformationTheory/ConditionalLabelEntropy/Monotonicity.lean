/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.ConditionalLabelEntropy.Comparison

/-!
# Comparing measurable labels up to null sets

Refining the conditioning label can only reduce the conditional entropy.
It is enough to have the refinement on a set of full measure. In particular,
two labels with the same atoms there give the same conditional entropy.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace TauCeti

variable {X Y Z W R : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace Y] [MeasurableEq Y] [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
  [MeasurableSpace W] [MeasurableEq W]
  {μ : Measure X} [IsProbabilityMeasure μ] {s : Set X}
  {a : X → Y} {b : X → Z} {c : X → W} {d : X → R}

omit [MeasurableEq W] in
/-- If the conditional law on `a` stays in the same `c`-atom, then the
conditional entropy given `a` is at most that given `c`. -/
theorem conditionalLabelEntropy_anti_of_ae
    (ha : Measurable a) (hb : Measurable b)
    (hc : Measurable c)
    (h : letI := nonempty_of_isProbabilityMeasure μ
      ∀ᵐ x ∂μ, ∀ᵐ y ∂conditionalMeasure μ a x, c y = c x) :
    conditionalLabelEntropy μ b a ≤ conditionalLabelEntropy μ b c := by
  let := nonempty_of_isProbabilityMeasure μ
  rw [conditionalLabelEntropy_eq_lintegral_mass hc hb]
  by_cases htop : (∫⁻ x, atomInformation (conditionalMass μ b c x) ∂μ) = ∞
  · exact htop.symm ▸ le_top
  have hconst : ∀ᵐ x ∂μ, ∀ᵐ y ∂conditionalMeasure μ a x,
      conditionalMeasure μ c y = conditionalMeasure μ c x := by
    filter_upwards [h] with x hx
    filter_upwards [hx] with y hy using conditionalMeasure_congr hy
  simp_rw [conditionalMass_def] at htop ⊢
  have hm : Measurable (fun x ↦ conditionalMeasure μ c x (b ⁻¹' {b x})) := by
    simp_rw [← conditionalMass_def]
    exact measurable_conditionalMass hb hc
  exact (conditionalLabelEntropy_le_and_eq_iff (ν := conditionalMeasure μ c) ha hb
    (Eventually.of_forall fun _ ↦ inferInstance) hconst hm htop).1

omit [MeasurableEq W] in
/-- Refinement on a set of full measure suffices. -/
theorem conditionalLabelEntropy_anti (ha : Measurable a) (hb : Measurable b)
    (hc : Measurable c) (hs : ∀ᵐ x ∂μ, x ∈ s)
    (h : ∀ x ∈ s, ∀ y ∈ s, a y = a x → c y = c x) :
    conditionalLabelEntropy μ b a ≤ conditionalLabelEntropy μ b c := by
  apply conditionalLabelEntropy_anti_of_ae ha hb hc
  -- The two disintegration lemmas below also need an inhabitant of the source.
  let := nonempty_of_isProbabilityMeasure μ
  filter_upwards [hs, ae_ae_conditionalMeasure_of_ae ha hs, ae_ae_conditionalMeasure_eq ha μ]
      with x hx hys hm
  filter_upwards [hys, hm] with y hy hya using h x hx y hy hya

variable [MeasurableSpace R] [StandardBorelSpace R] [Nonempty R]

omit [MeasurableEq Y] in
/-- Two observed labels give the same conditional entropy if their atoms agree
almost everywhere under almost every conditional measure. -/
theorem conditionalLabelEntropy_congr_left_of_ae {μ : Measure X} [IsFiniteMeasure μ]
    [Nonempty X] (ha : Measurable a) (hb : Measurable b) (hd : Measurable d)
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂conditionalMeasure μ a x, b y = b x ↔ d y = d x) :
    conditionalLabelEntropy μ b a = conditionalLabelEntropy μ d a := by
  rw [conditionalLabelEntropy_eq_lintegral_mass ha hb,
    conditionalLabelEntropy_eq_lintegral_mass ha hd]
  apply lintegral_congr_ae
  filter_upwards [h] with x hx
  apply congrArg atomInformation
  rw [conditionalMass_def, conditionalMass_def]
  apply measure_congr
  simpa only [eventuallyEqSet_iff, mem_preimage, mem_singleton_iff] using hx

omit [MeasurableEq Y] in
/-- Observed atoms that agree on a set of full measure have equal information. -/
theorem conditionalLabelEntropy_congr_left {μ : Measure X} [IsFiniteMeasure μ]
    (ha : Measurable a)
    (hb : Measurable b) (hd : Measurable d) (hs : ∀ᵐ x ∂μ, x ∈ s)
    (h : ∀ x ∈ s, ∀ y ∈ s, b y = b x ↔ d y = d x) :
    conditionalLabelEntropy μ b a = conditionalLabelEntropy μ d a := by
  rcases isEmpty_or_nonempty X with hX | hX
  · simp
  apply conditionalLabelEntropy_congr_left_of_ae ha hb hd
  filter_upwards [hs, ae_ae_conditionalMeasure_of_ae ha hs] with x hx hys
  filter_upwards [hys] with y hy using h x hx y hy

/-- Conditional entropy is unchanged when both partitions agree on a
set of full measure. The label spaces can be different. -/
theorem conditionalLabelEntropy_congr_of_atoms (ha : Measurable a) (hb : Measurable b)
    (hc : Measurable c) (hd : Measurable d) (hs : ∀ᵐ x ∂μ, x ∈ s)
    (hac : ∀ x ∈ s, ∀ y ∈ s, a y = a x ↔ c y = c x)
    (hbd : ∀ x ∈ s, ∀ y ∈ s, b y = b x ↔ d y = d x) :
    conditionalLabelEntropy μ b a = conditionalLabelEntropy μ d c := by
  rw [← conditionalLabelEntropy_congr_left hc hb hd hs hbd]
  exact le_antisymm
    (conditionalLabelEntropy_anti ha hb hc hs fun x hx y hy ↦ (hac x hx y hy).mp)
    (conditionalLabelEntropy_anti hc hb ha hs fun x hx y hy ↦ (hac x hx y hy).mpr)

end TauCeti
