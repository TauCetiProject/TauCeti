/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.VectorMeasure.BoundedVariation.Gaps
public import TauCeti.MeasureTheory.VectorMeasure.IntervalIntegral
import TauCeti.MeasureTheory.VectorMeasure.Integral

/-!
# Derivative vector measures of Stieltjes functions

For a right-continuous monotone function of bounded variation, the Stieltjes vector measure
agrees with the positive Stieltjes measure viewed as a signed measure. This holds on orders which
may have gaps; on a dense order it compares Mathlib's two constructions. This identifies
the classical derivative measure of a distribution function, including its atoms and singular
continuous part, with the measure whose distribution function it is.

The comparison uses the existing interval formulas for both constructions and uniqueness of
vector measures from their values on the intervals `(a, b]` and on a bottom element.

The variation of the Stieltjes vector measure of a BV integrator `g` has no atom at a point where
`g.rightLim` does not jump. Consequently, if `g.rightLim` has no jumps on `(a, b]`, indefinite
Stieltjes integrals of L¹ integrands against `g` are continuous on the finite horizon `[a, b]`. On
an order with gaps, not jumping is stronger than continuity: a continuous path may have a nonzero
increment across a gap, and then the variation measure has an atom there.

The derivative vector measure of a difference is the difference of the derivative vector measures
(`BoundedVariationOn.vectorMeasure_sub`). The variation on `(a, b]` of the derivative vector measure
of a function which is right-continuous at `b` is at most the variation of the function
(`BoundedVariationOn.variation_vectorMeasure_Ioc_le_eVariationOn`). Consequently, when the
integrators converge in variation, so do the Stieltjes integrals of a bounded function which is
integrable against the limiting integrator and eventually against the approximating ones
(`BoundedVariationOn.tendsto_setIntegral_vectorMeasure_of_tendsto_eVariationOn`).

## Provenance

`BoundedVariationOn.tendsto_setIntegral_vectorMeasure_of_tendsto_eVariationOn` is adapted from
brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/Ito/SecondOrder.lean`, declaration
`tendsto_stieltjesIntegral_of_tendsto_eVariationOn`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

/-- For a Stieltjes function of bounded variation, the Stieltjes vector measure is its positive
Stieltjes measure, viewed as a signed measure. The order may have gaps, and neither measure charges
a bottom element. -/
theorem StieltjesFunction.stieltjesMeasure_eq_toSignedMeasure
    {α : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α]
    [SecondCountableTopology α] [CompactIccSpace α] [MeasurableSpace α] [BorelSpace α]
    (f : StieltjesFunction α) [IsFiniteMeasure f.toMeasure] (hf : BoundedVariationOn f univ) :
    hf.stieltjesMeasure = f.toMeasure.toSignedMeasure := by
  refine (hf.eq_stieltjesMeasure_of_apply_Ioc (fun a b hab ↦ ?_) fun a ha ↦ ?_).symm
  · rw [Measure.toSignedMeasure_apply_measurable measurableSet_Ioc, measureReal_def,
      f.toMeasure_Ioc, f.rightLim_eq, f.rightLim_eq,
      ENNReal.toReal_ofReal (sub_nonneg.2 (f.mono hab))]
  · rw [Measure.toSignedMeasure_apply_measurable (measurableSet_singleton a), measureReal_def,
      ← botSet_eq_singleton_of_isBot ha, f.toMeasure_botSet, f.rightLim_eq, ENNReal.toReal_zero,
      sub_self]

/-- For a Stieltjes function of bounded variation, the classical derivative vector measure
is its positive Stieltjes measure, viewed as a signed measure. In particular this comparison
retains both the jump atoms and any singular continuous part. -/
theorem StieltjesFunction.vectorMeasure_eq_toSignedMeasure
    {α : Type*} [LinearOrder α] [DenselyOrdered α] [TopologicalSpace α] [OrderTopology α]
    [SecondCountableTopology α] [CompactIccSpace α] [MeasurableSpace α] [BorelSpace α]
    (f : StieltjesFunction α) [IsFiniteMeasure f.measure] (hf : BoundedVariationOn f univ) :
    hf.vectorMeasure = f.measure.toSignedMeasure := by
  have : IsFiniteMeasure f.toMeasure := by rwa [f.toMeasure_eq_measure]
  rw [← hf.stieltjesMeasure_eq_vectorMeasure, f.stieltjesMeasure_eq_toSignedMeasure hf]
  exact Measure.toSignedMeasure_congr f.toMeasure_eq_measure

namespace BoundedVariationOn

variable {α F : Type*} [LinearOrder α] [TopologicalSpace α]
  [OrderTopology α] [SecondCountableTopology α] [CompactIccSpace α]
  [MeasurableSpace α] [BorelSpace α] [NormedAddCommGroup F] [CompleteSpace F]
  {g : α → F}

/-- The variation of the Stieltjes vector measure of a BV function `g` has no atom at `t` if
`g.rightLim` does not jump there: `g.leftLim t = g.rightLim t` when `t` has no predecessor, and
`g.rightLim s = g.rightLim t` when `s ⋖ t`. At a bottom element, the first condition says that
`g t = g.rightLim t`. -/
theorem variation_stieltjesMeasure_singleton_eq_zero (hg : BoundedVariationOn g univ) {t : α}
    (hleft : (∀ s, ¬ s ⋖ t) → g.leftLim t = g.rightLim t)
    (hcov : ∀ s, s ⋖ t → g.rightLim s = g.rightLim t) :
    hg.stieltjesMeasure.variation {t} = 0 := by
  rw [VectorMeasure.variation_apply_singleton, eNorm_eq_zero]
  by_cases h : ∃ s, s ⋖ t
  · obtain ⟨s, hs⟩ := h
    rw [hg.stieltjesMeasure_singleton_of_covBy hs, hcov s hs, sub_self]
  · push Not at h
    rw [hg.stieltjesMeasure_singleton_of_forall_not_covBy h, hleft h, sub_self]

/-- The variation of the Stieltjes vector measure of a BV function `g` has no atoms if `g.rightLim`
has no jumps. -/
theorem nullSingletonClass_variation_stieltjesMeasure (hg : BoundedVariationOn g univ)
    (hleft : ∀ t, (∀ s, ¬ s ⋖ t) → g.leftLim t = g.rightLim t)
    (hcov : ∀ s t, s ⋖ t → g.rightLim s = g.rightLim t) :
    NullSingletonClass hg.stieltjesMeasure.variation :=
  ⟨fun t ↦ hg.variation_stieltjesMeasure_singleton_eq_zero (hleft t) fun s ↦ hcov s t⟩

/-- An L¹ Stieltjes integrand against a BV path `g`, such that `g.rightLim` does not jump at the
points of `(a,b]`, has a continuous accumulated integral on the whole closed horizon. Jumps at `a`
or outside the horizon are allowed. The integrand need only be integrable on `(a,b]`, and need not
be continuous or bounded. The pairing can in particular be real scalar multiplication. On an order
with gaps, the accumulated integral also takes the same value at `s` and `t` when `s ⋖ t` and the
variation has no atom at `t`, which continuity does not express: see
`MeasureTheory.VectorMeasure.setIntegral_Ioc_eq_of_covBy`. -/
theorem continuousOn_Icc_primitive_Ioc_stieltjesMeasure [NormedSpace ℝ F]
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hg : BoundedVariationOn g univ) {a b : α}
    (hleft : ∀ t ∈ Ioc a b, (∀ s, ¬ s ⋖ t) → g.leftLim t = g.rightLim t)
    (hcov : ∀ t ∈ Ioc a b, ∀ s, s ⋖ t → g.rightLim s = g.rightLim t)
    {f : α → E} (hf : hg.stieltjesMeasure.IntegrableOn f (Ioc a b))
    (B : E →L[ℝ] F →L[ℝ] G) :
    ContinuousOn (fun t ↦ ∫ᵛ x in Ioc a t, f x ∂[B; hg.stieltjesMeasure]) (Icc a b) :=
  hf.continuousOn_Icc_primitive_Ioc fun t ht ↦
    hg.variation_stieltjesMeasure_singleton_eq_zero (hleft t ht) (hcov t ht)

variable [DenselyOrdered α]

/-- The derivative vector measure of a difference of functions of bounded variation is the
difference of their derivative vector measures. -/
theorem vectorMeasure_sub {h : α → F} (hg : BoundedVariationOn g univ)
    (hh : BoundedVariationOn h univ) :
    (hg.sub hh).vectorMeasure = hg.vectorMeasure - hh.vectorMeasure := by
  simpa only [stieltjesMeasure_eq_vectorMeasure] using hg.stieltjesMeasure_sub hh

/-- The variation on `(a, b]` of the derivative vector measure of a function of bounded variation
which is right-continuous at `b` is at most the variation of the function on `(a, b]`. Right
discontinuities inside `(a, b)` are allowed. -/
theorem variation_vectorMeasure_Ioc_le_eVariationOn (hg : BoundedVariationOn g univ) {a b : α}
    (hb : ContinuousWithinAt g (Ici b) b) :
    hg.vectorMeasure.variation (Ioc a b) ≤ eVariationOn g (Ioc a b) := by
  rcases le_or_gt b a with hab | hab
  · simp [hab]
  have hbot : (𝓝[<] b).NeBot := nhdsLT_neBot_of_exists_lt ⟨a, hab⟩
  have hnhds : 𝓝[Ioc a b ∩ Iio b] b = 𝓝[<] b := nhdsWithin_inter_of_mem (Ioc_mem_nhdsLT hab)
  have h := eVariationOn.eVariationOn_on_inter_Iic_eq_Iio_add_edist (f := g) (s := Ioc a b)
    (a := b) (l := g.leftLim b) (by rwa [hnhds]) (right_mem_Ioc.2 hab)
    (by rw [hnhds]; exact hg.tendsto_leftLim b)
  rw [show Ioc a b ∩ Iic b = Ioc a b by grind, show Ioc a b ∩ Iio b = Ioo a b by grind,
    eDist_eq_eNorm_sub] at h
  simpa only [h, hb.rightLim_eq] using hg.variation_vectorMeasure_Ioc_le (a := a) (b := b)

/-- **Stieltjes integrals against integrators converging in variation.** Let `h i` and `g` have
bounded variation, with `h i - g` eventually right-continuous at `b`, and let `f` be bounded on
`(a, b]` and integrable there against `g` and eventually against `h i`. If the variation of
`h i - g` on `(a, b]` tends to `0`, then the Stieltjes integrals of `f` on `(a, b]` against `h i`
converge to its integral against `g`. -/
theorem tendsto_setIntegral_vectorMeasure_of_tendsto_eVariationOn [NormedSpace ℝ F]
    {ι E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {l : Filter ι} {h : ι → α → F} {f : α → E} {a b : α}
    {C : ℝ} (hg : BoundedVariationOn g univ) (hh : ∀ i, BoundedVariationOn (h i) univ)
    (hb : ∀ᶠ i in l, ContinuousWithinAt (h i - g) (Ici b) b)
    (hC : ∀ x ∈ Ioc a b, ‖f x‖ ≤ C) (hfg : hg.vectorMeasure.IntegrableOn f (Ioc a b))
    (hfh : ∀ᶠ i in l, (hh i).vectorMeasure.IntegrableOn f (Ioc a b))
    (hlim : Tendsto (fun i ↦ eVariationOn (h i - g) (Ioc a b)) l (𝓝 0))
    (B : E →L[ℝ] F →L[ℝ] G) :
    Tendsto (fun i ↦ ∫ᵛ x in Ioc a b, f x ∂[B; (hh i).vectorMeasure]) l
      (𝓝 (∫ᵛ x in Ioc a b, f x ∂[B; hg.vectorMeasure])) := by
  refine VectorMeasure.tendsto_setIntegral_of_tendsto_variation_sub B hC hfg hfh
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (.of_forall fun _ ↦ zero_le) ?_)
  filter_upwards [hb] with i hi
  rw [← vectorMeasure_sub]
  exact ((hh i).sub hg).variation_vectorMeasure_Ioc_le_eVariationOn hi

end BoundedVariationOn
