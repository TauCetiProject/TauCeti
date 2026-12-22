/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.VectorMeasure.BoundedVariation
public import TauCeti.MeasureTheory.VectorMeasure.IntervalIntegral
public import TauCeti.Topology.EMetricSpace.BoundedVariation
import Mathlib.MeasureTheory.VectorMeasure.IntegrationByParts
import TauCeti.MeasureTheory.VectorMeasure.Integral

/-!
# Derivative vector measures of Stieltjes functions

For a right-continuous monotone function of bounded variation, Mathlib's derivative vector
measure agrees with the positive Stieltjes measure viewed as a signed measure. This identifies
the classical derivative measure of a distribution function, including its atoms and singular
continuous part, with the measure whose distribution function it is.

The comparison uses the existing interval formulas for both constructions and uniqueness of
vector measures from their values on closed intervals.

For continuous BV integrators the variation measure is atomless. Consequently, indefinite
Stieltjes integrals of L¹ integrands are continuous, including the endpoints of a finite horizon.

The derivative vector measure of a difference is the difference of the derivative vector measures
(`BoundedVariationOn.vectorMeasure_sub`). Consequently, Stieltjes integrals of a bounded function
converge when the integrators converge in variation
(`BoundedVariationOn.tendsto_setIntegral_vectorMeasure_of_tendsto_eVariationOn`).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

/-- For a Stieltjes function of bounded variation, the classical derivative vector measure
is its positive Stieltjes measure, viewed as a signed measure. In particular this comparison
retains both the jump atoms and any singular continuous part. -/
theorem StieltjesFunction.vectorMeasure_eq_toSignedMeasure
    {α : Type*} [LinearOrder α] [DenselyOrdered α] [TopologicalSpace α] [OrderTopology α]
    [SecondCountableTopology α] [CompactIccSpace α] [MeasurableSpace α] [BorelSpace α]
    (f : StieltjesFunction α) [IsFiniteMeasure f.measure] (hf : BoundedVariationOn f univ) :
    hf.vectorMeasure = f.measure.toSignedMeasure := by
  apply VectorMeasure.ext_of_Icc
  intro a b hab
  rw [hf.vectorMeasure_Icc hab, f.rightLim_eq,
    Measure.toSignedMeasure_apply_measurable measurableSet_Icc, measureReal_def,
    f.measure_Icc, ENNReal.toReal_ofReal]
  exact sub_nonneg.mpr (f.mono.leftLim_le hab)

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

/-- The derivative vector measure of a difference of functions of bounded variation is the
difference of their derivative vector measures. -/
theorem vectorMeasure_sub {h : α → F} (hg : BoundedVariationOn g univ)
    (hh : BoundedVariationOn h univ) :
    (hg.sub hh).vectorMeasure = hg.vectorMeasure - hh.vectorMeasure := by
  refine VectorMeasure.ext_of_Icc _ _ fun a b hab ↦ ?_
  rw [_root_.sub_apply, vectorMeasure_Icc _ hab, vectorMeasure_Icc _ hab,
    vectorMeasure_Icc _ hab, rightLim_sub hg hh, leftLim_sub hg hh, sub_sub_sub_comm]

/-- **Stieltjes integrals against integrators converging in variation.** Let `h i` and `g` have
bounded variation and be right-continuous on `(a, b]`. If the variation of `h i - g` on `(a, b]`
tends to `0`, then the Stieltjes integrals on `(a, b]` against `h i` of a function bounded on
`(a, b]` converge to its integral against `g`. -/
theorem tendsto_setIntegral_vectorMeasure_of_tendsto_eVariationOn [NormedSpace ℝ F]
    {ι E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {l : Filter ι} {h : ι → α → F} {f : α → E} {a b : α}
    {C : ℝ} (hg : BoundedVariationOn g univ) (hh : ∀ i, BoundedVariationOn (h i) univ)
    (hgr : ∀ x ∈ Ioc a b, ContinuousWithinAt g (Ici x) x)
    (hhr : ∀ i, ∀ x ∈ Ioc a b, ContinuousWithinAt (h i) (Ici x) x)
    (hC : ∀ x ∈ Ioc a b, ‖f x‖ ≤ C) (hfg : hg.vectorMeasure.IntegrableOn f (Ioc a b))
    (hfh : ∀ i, (hh i).vectorMeasure.IntegrableOn f (Ioc a b))
    (hlim : Tendsto (fun i ↦ eVariationOn (h i - g) (Ioc a b)) l (𝓝 0))
    (B : E →L[ℝ] F →L[ℝ] G) :
    Tendsto (fun i ↦ ∫ᵛ x in Ioc a b, f x ∂[B; (hh i).vectorMeasure]) l
      (𝓝 (∫ᵛ x in Ioc a b, f x ∂[B; hg.vectorMeasure])) := by
  refine VectorMeasure.tendsto_setIntegral_of_tendsto_variation_sub B hC hfg (.of_forall hfh)
    (hlim.congr fun i ↦ ?_)
  rw [← vectorMeasure_sub, variation_vectorMeasure_Ioc]
  exact eVariationOn.congr fun x hx ↦ ((hhr i x hx).sub (hgr x hx)).rightLim_eq.symm

end BoundedVariationOn
