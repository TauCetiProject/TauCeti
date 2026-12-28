/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.VectorMeasure.BoundedVariation.Gaps
public import TauCeti.MeasureTheory.VectorMeasure.IntervalIntegral

/-!
# Derivative vector measures of Stieltjes functions

For a right-continuous monotone function of bounded variation, the Stieltjes vector measure
agrees with the positive Stieltjes measure viewed as a signed measure. This holds on orders which
may have gaps; on a dense order it compares Mathlib's two constructions. This identifies
the classical derivative measure of a distribution function, including its atoms and singular
continuous part, with the measure whose distribution function it is.

The comparison uses the existing interval formulas for both constructions and uniqueness of
vector measures from their values on the intervals `(a, b]` and on a bottom element.

On a dense order, the variation measure of a continuous BV integrator is atomless. Consequently,
indefinite Stieltjes integrals of L¹ integrands against it are continuous, including the endpoints
of a finite horizon. On an order with gaps the variation measure of a continuous path may have
atoms, since the path may have a nonzero increment across a gap.
-/

public section

open MeasureTheory Set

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

variable {α F : Type*} [LinearOrder α] [DenselyOrdered α] [TopologicalSpace α]
  [OrderTopology α] [SecondCountableTopology α] [CompactIccSpace α]
  [MeasurableSpace α] [BorelSpace α] [NormedAddCommGroup F] [CompleteSpace F]
  {g : α → F}

/-- The variation of a BV function's Stieltjes vector measure has no atom at a point where
that function is continuous. -/
theorem variation_vectorMeasure_singleton_eq_zero_of_continuousAt
    (hg : BoundedVariationOn g univ) {t : α} (hcont : ContinuousAt g t) :
    hg.vectorMeasure.variation {t} = 0 := by
  rw [hg.variation_vectorMeasure_singleton,
    hcont.continuousWithinAt.rightLim_eq, hcont.continuousWithinAt.leftLim_eq]
  simp

/-- The variation of the Stieltjes vector measure of a continuous BV function has no atoms. -/
theorem nullSingletonClass_variation_vectorMeasure (hg : BoundedVariationOn g univ)
    (hcont : Continuous g) : NullSingletonClass hg.vectorMeasure.variation :=
  ⟨fun _ ↦ hg.variation_vectorMeasure_singleton_eq_zero_of_continuousAt hcont.continuousAt⟩

/-- An L¹ Stieltjes integrand against a BV path continuous at every point of `(a,b]` has a
continuous accumulated integral on the whole closed horizon. Jumps at `a` or outside the horizon
are allowed. The integrand need only be integrable on `(a,b]`, and need not be continuous or
bounded. The pairing can in particular be real scalar multiplication. -/
theorem continuousOn_Icc_primitive_Ioc_vectorMeasure [NormedSpace ℝ F]
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hg : BoundedVariationOn g univ) {a b : α} (hcont : ∀ t ∈ Ioc a b, ContinuousAt g t)
    {f : α → E} (hf : hg.vectorMeasure.IntegrableOn f (Ioc a b))
    (B : E →L[ℝ] F →L[ℝ] G) :
    ContinuousOn (fun t ↦ ∫ᵛ x in Ioc a t, f x ∂[B; hg.vectorMeasure]) (Icc a b) := by
  exact hf.continuousOn_Icc_primitive_Ioc fun t ht ↦
    hg.variation_vectorMeasure_singleton_eq_zero_of_continuousAt (hcont t ht)

end BoundedVariationOn
