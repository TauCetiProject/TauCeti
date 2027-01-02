/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Integration against Dirac measures and sums of Dirac measures

For any nonnegative extended-real function `f` without measurability assumptions, the lower
Lebesgue integral against `Measure.dirac a` is bounded above by `f a`. Moreover, a nonnegative
measurable function integrates against a finite sum of point masses by summing its values at the
corresponding points, with multiplicities retained. When singletons are measurable, any function
integrates over a measurable set against an arbitrary weighted sum of point masses by summing its
weighted values at the points in the set. If the weights have countable support, the set need not be
measurable.

Over any set, a function that is finite at `a` has a finite integral against a finite multiple of
`Measure.dirac a`, and additional mass at `a`, even infinite, does not change the integral of a
function vanishing at `a`. Neither fact needs measurability.
-/

public section

open scoped ENNReal

namespace MeasureTheory

/-- For any function `f : X → ℝ≥0∞` without measurability assumptions, the lower Lebesgue
integral against `Measure.dirac a` is at most `f a`. -/
theorem lintegral_dirac_le {X : Type*} [MeasurableSpace X] (a : X) (f : X → ℝ≥0∞) :
    ∫⁻ y, f y ∂Measure.dirac a ≤ f a := by
  rw [lintegral_def]
  refine iSup₂_le fun s hs => ?_
  rw [← s.lintegral_eq_lintegral, lintegral_dirac' _ s.measurable]
  exact hs a

-- Not a simp lemma: `lintegral_finsetSum_measure` already simplifies its left-hand side.
/-- Integrating against a finite sum of Dirac measures sums the values at their points.
No measurability of singletons or distinctness of the points is required. -/
theorem lintegral_finsetSum_dirac {ι X : Type*} [MeasurableSpace X]
    (s : Finset ι) (x : ι → X) {f : X → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, f y ∂(∑ i ∈ s, Measure.dirac (x i))) = ∑ i ∈ s, f (x i) := by
  simp [lintegral_finsetSum_measure, lintegral_dirac' _ hf]

/-- Integrating over a measurable set `A` against a weighted sum of Dirac measures, over any index
type, sums the weighted values at the points in `A`. -/
theorem setLIntegral_sum_smul_dirac {ι X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (c : ι → ℝ≥0∞) (x : ι → X) (f : X → ℝ≥0∞) {A : Set X} (hA : MeasurableSet A) :
    ∫⁻ y in A, f y ∂(Measure.sum fun i ↦ c i • Measure.dirac (x i)) =
      ∑' i : x ⁻¹' A, c i * f (x i) := by
  classical
  rw [Measure.restrict_sum _ hA, lintegral_sum_measure,
    tsum_subtype (x ⁻¹' A) fun i ↦ c i * f (x i)]
  refine tsum_congr fun i ↦ ?_
  by_cases hi : x i ∈ A <;> simp [setLIntegral_dirac, hi]

/-- Integrating over any set `A` against a weighted sum of Dirac measures whose weights have
countable support sums the weighted values at the points in `A`. Neither the function nor the set
need be measurable. -/
theorem setLIntegral_sum_smul_dirac_of_countable_support {ι X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {c : ι → ℝ≥0∞} (hc : (Function.support c).Countable) (x : ι → X)
    (f : X → ℝ≥0∞) (A : Set X) :
    ∫⁻ y in A, f y ∂(Measure.sum fun i ↦ c i • Measure.dirac (x i)) =
      ∑' i : x ⁻¹' A, c i * f (x i) := by
  set μ := Measure.sum fun i ↦ c i • Measure.dirac (x i) with hμ
  -- The measure is concentrated on the countably many points of positive weight.
  set D : Set X := x '' Function.support c
  have hD : D.Countable := hc.image x
  have hae : ∀ᵐ y ∂μ, y ∈ D := by
    refine (Measure.ae_sum_iff' hD.measurableSet).2 fun i ↦ ?_
    by_cases hi : c i = 0
    · simp [hi]
    · exact Measure.ae_smul_measure
        ((ae_dirac_iff hD.measurableSet).2 (Set.mem_image_of_mem x hi)) _
  have hA : (A ∩ D : Set X) =ᵐ[μ] A := by
    filter_upwards [hae] with y hy
    exact and_iff_left (a := y ∈ A) hy
  have h (s : Set ι) : ∑' i : s, c i * f (x i) =
      ∑' i : (s \ (Function.support c)ᶜ : Set ι), c i * f (x i) :=
    tsum_setElem_eq_tsum_setElem_sdiff (f := fun i ↦ c i * f (x i)) s (Function.support c)ᶜ
      fun i hi ↦ by simp [Function.notMem_support.1 hi]
  have hset : x ⁻¹' (A ∩ D) \ (Function.support c)ᶜ = x ⁻¹' A \ (Function.support c)ᶜ := by
    rw [Set.sdiff_compl, Set.sdiff_compl]
    ext i
    exact and_congr_left fun hi ↦ and_iff_left (Set.mem_image_of_mem x hi)
  rw [← Measure.restrict_congr_set hA, hμ,
    setLIntegral_sum_smul_dirac _ _ _ (hD.mono Set.inter_subset_right).measurableSet, h,
    h (x ⁻¹' A), hset]

/-- A function which is finite at `a` has a finite integral over every set against a finite multiple
of `Measure.dirac a`. Neither the function nor the set need be measurable. -/
theorem setLIntegral_smul_dirac_lt_top {X : Type*} [MeasurableSpace X] {a : X} {c : ℝ≥0∞}
    {f : X → ℝ≥0∞} (hc : c ≠ ∞) (hf : f a ≠ ∞) (s : Set X) :
    ∫⁻ x in s, f x ∂(c • Measure.dirac a) < ∞ := by
  refine (setLIntegral_le_lintegral _ _).trans_lt ?_
  rw [lintegral_smul_measure]
  exact ENNReal.mul_lt_top hc.lt_top ((lintegral_dirac_le a f).trans_lt hf.lt_top)

/-- Additional mass `c ≤ ∞` at a point `a` does not change the integral over a set `s` of a function
vanishing at `a`. Neither the function nor the set need be measurable. -/
theorem setLIntegral_add_smul_dirac_of_eq_zero {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a : X} {f : X → ℝ≥0∞} (c : ℝ≥0∞) (hf : f a = 0) (s : Set X) :
    ∫⁻ x in s, f x ∂(μ + c • Measure.dirac a) = ∫⁻ x in s, f x ∂μ := by
  have h : ∫⁻ x in s, f x ∂Measure.dirac a = 0 :=
    le_antisymm ((setLIntegral_le_lintegral _ _).trans ((lintegral_dirac_le a f).trans hf.le))
      bot_le
  rw [Measure.restrict_add, lintegral_add_measure, Measure.restrict_smul, lintegral_smul_measure, h,
    smul_zero, add_zero]

end MeasureTheory
