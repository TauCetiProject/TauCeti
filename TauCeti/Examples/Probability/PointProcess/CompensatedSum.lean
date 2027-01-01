/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Poisson.Compensated.Sum
import Mathlib.Analysis.Real.Cardinality
import TauCeti.MeasureTheory.MeasurableSpace.Card
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Examples: compensated sums against a Poisson random measure

Let `N` be a Poisson random measure on `ℝ≥0 × E` of intensity `ds ⊗ ν` relative to a filtration `ℱ`.
The compensated sum of a predictable integrand `h` is the process
`t ↦ ∫_{(0, t] × E} h dN - ∫_{(0, t] × E} h ds dν`.

* If `ν` is finite and `h = 1`, it is the centred number of points `N((0, t] × E) - t ν(E)`, and
  this is a martingale if `ℱ` is complete.
* **A compensated sum which is not adapted.** If `ℱ` is not complete, the compensated sum of a
  bounded predictable integrand need not be adapted, so it need not be a martingale: on a null event
  `N` may be an arbitrary measure, and if it is not σ-finite there, the integral
  `∫_{(0, t] × E} h dN` can depend on the sample point in a non-measurable way. We give an example
  with `ν = 0`. Then `N` vanishes almost surely, but at the sample points `ω` of a null event it is
  the sum of the Dirac masses at the points `(1, x)` with `x` in a fixed non-measurable set `V`. For
  `h(s, ω, z) = 1_{z = ω}`, the compensated sum at the time `1` is the indicator of `V` on this
  event.
-/

public section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal

namespace TauCeti.Examples.PoissonCompensatedSum

/-- For finite `ν`, the centred number of points `N((0, t] × E) - t ν(E)` is a martingale. -/
example {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E] {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {N : Ω → Measure (ℝ≥0 × E)} {ν : Measure E} [IsFiniteMeasure ν]
    [ℱ.IsComplete P] (hN : IsFilteredPoissonRandomMeasure ℱ P N ν) :
    Martingale (fun (t : ℝ≥0) ω ↦ (N ω).real (Ioc 0 t ×ˢ univ) - t * ν.real univ) ℱ P := by
  have := hN.isProbabilityMeasure
  have h := hN.martingale_setIntegral_sub_setIntegral (h := fun _ _ _ ↦ (1 : ℝ))
    stronglyMeasurable_const fun t ↦ by
      simp only [eNorm_one, lintegral_const, Measure.restrict_apply_univ, one_mul, measure_univ,
        mul_one, Measure.nnvolume_prod_Ioc]
      finiteness
  simpa [measureReal_def, Measure.nnvolume_prod_Ioc] using h

/-! ### A compensated sum which is not adapted -/

section NotAdapted

/-- The random measure on `ℝ≥0 × ℝ`, for the sample space `ℝ`, which is `0` at the sample point `0`
and the sum of the Dirac masses at the points `(1, x)` with `x ∈ V` at the other sample points. -/
noncomputable def exceptionalMeasure (V : Set ℝ) : ℝ → Measure (ℝ≥0 × ℝ) :=
  ({0}ᶜ : Set ℝ).indicator fun _ ↦ .sum fun x : V ↦ .dirac (1, (x : ℝ))

/-- The exceptional random measure is `0` at the sample point `0`. -/
@[simp]
theorem exceptionalMeasure_zero (V : Set ℝ) : exceptionalMeasure V 0 = 0 := by
  simp [exceptionalMeasure]

/-- The exceptional random measure away from the sample point `0`. -/
theorem exceptionalMeasure_of_ne_zero (V : Set ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    exceptionalMeasure V ω = .sum fun x : V ↦ .dirac (1, (x : ℝ)) := by
  simp [exceptionalMeasure, hω]

/-- Under the Dirac mass at `0`, the exceptional random measure is a Poisson random measure of
intensity `0`, relative to the constant filtration of the Borel sets. -/
theorem isFilteredPoissonRandomMeasure_exceptionalMeasure (V : Set ℝ) :
    IsFilteredPoissonRandomMeasure (.const ℝ≥0 inferInstance le_rfl) (Measure.dirac (0 : ℝ))
      (exceptionalMeasure V) (0 : Measure ℝ) := by
  have hm : Measurable (exceptionalMeasure V) :=
    measurable_const.indicator (measurableSet_singleton 0).compl
  have h0 : ∀ᵐ ω ∂Measure.dirac (0 : ℝ), exceptionalMeasure V ω = 0 := by
    simp [ae_dirac_eq]
  refine ⟨?_, fun t ↦ (Measure.measurable_restrict (measurableSet_Iic.prod .univ)).comp hm,
    fun t ↦ ?_⟩
  · rw [Measure.prod_zero, isPoissonRandomMeasure_zero_iff]
    exact ⟨hm, h0⟩
  · -- The points after the time `t` are almost surely the zero measure.
    have h : IndepFun (fun ω ↦ (exceptionalMeasure V ω).restrict (Ioi t ×ˢ univ)) id
        (Measure.dirac (0 : ℝ)) :=
      (indepFun_const_left (0 : Measure (ℝ≥0 × ℝ)) id).congr
        (h0.mono fun ω hω ↦ by simp [hω]) .rfl
    rw [IndepFun_iff_Indep, MeasurableSpace.comap_id] at h
    exact h

/-- The integrand `h(s, ω, z) = 1_{z = ω}` is predictable for the constant filtration of the Borel
sets. -/
theorem stronglyMeasurable_predictable_indicator_singleton :
    StronglyMeasurable[(Filtration.const ℝ≥0 (inferInstance : MeasurableSpace ℝ)
      le_rfl).predictable.prod inferInstance]
        fun p : (ℝ≥0 × ℝ) × ℝ ↦ ({p.1.2} : Set ℝ).indicator (1 : ℝ → ℝ) p.2 := by
  set ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace ℝ) := .const ℝ≥0 inferInstance le_rfl
  have hω : Measurable[ℱ.predictable.prod inferInstance] fun p : (ℝ≥0 × ℝ) × ℝ ↦ p.1.2 :=
    ℱ.measurable_snd_predictable.comp measurable_fst
  have hD : MeasurableSet[ℱ.predictable.prod inferInstance] {p : (ℝ≥0 × ℝ) × ℝ | p.2 = p.1.2} :=
    (measurable_snd.prodMk hω) (measurableSet_eq_fun measurable_fst measurable_snd)
  -- The integrand is the indicator of the diagonal `{z = ω}`.
  have h : (fun p : (ℝ≥0 × ℝ) × ℝ ↦ ({p.1.2} : Set ℝ).indicator (1 : ℝ → ℝ) p.2) =
      {p : (ℝ≥0 × ℝ) × ℝ | p.2 = p.1.2}.indicator 1 := by
    classical
    ext p
    simp [indicator_apply]
  rw [h]
  exact stronglyMeasurable_one.indicator hD

/-- For `h(s, ω, z) = 1_{z = ω}`, the integral `∫_{(0, 1] × ℝ} h dN` against the exceptional random
measure is the indicator of `V \ {0}`. -/
theorem setIntegral_exceptionalMeasure (V : Set ℝ) (ω : ℝ) :
    ∫ p in Ioc 0 1 ×ˢ univ, ({ω} : Set ℝ).indicator (1 : ℝ → ℝ) p.2 ∂exceptionalMeasure V ω =
      (V \ {0}).indicator 1 ω := by
  classical
  rcases eq_or_ne ω 0 with rfl | hω
  · simp
  have hD : MeasurableSet (univ ×ˢ {ω} : Set (ℝ≥0 × ℝ)) := .prod .univ (measurableSet_singleton ω)
  have h1 : (fun p : ℝ≥0 × ℝ ↦ ({ω} : Set ℝ).indicator (1 : ℝ → ℝ) p.2) =
      (univ ×ˢ {ω} : Set (ℝ≥0 × ℝ)).indicator 1 := by
    ext p
    simp [indicator_apply]
  rw [h1, integral_indicator_one hD, measureReal_restrict_apply hD, measureReal_def,
    exceptionalMeasure_of_ne_zero V hω,
    Measure.sum_apply _ (hD.inter (measurableSet_Ioc.prod .univ))]
  by_cases hV : ω ∈ V
  · rw [tsum_eq_single ⟨ω, hV⟩ fun x hx ↦ by simp [Subtype.ext_iff.not.1 hx]]
    simp [hV, hω]
  · have (x : V) : (x : ℝ) ≠ ω := fun h ↦ hV (h ▸ x.property)
    simp [hV, this]

/-- **A compensated sum need not be adapted.** There are a filtration `ℱ`, a Poisson random measure
`N` relative to `ℱ` with mark measure `0`, and a predictable integrand `h` with values `0` and `1`,
such that the process `∫_{(0, t] × E} h dN - ∫_{(0, t] × E} h ds dν` is not adapted to `ℱ`. In
particular it is not a martingale. So the completeness of the filtration cannot be left out in
`IsFilteredPoissonRandomMeasure.martingale_setIntegral_sub_setIntegral`. -/
theorem exists_not_stronglyAdapted_setIntegral_sub_setIntegral :
    ∃ (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace ℝ)) (P : Measure ℝ)
      (N : ℝ → Measure (ℝ≥0 × ℝ)) (h : ℝ≥0 → ℝ → ℝ → ℝ),
      IsFilteredPoissonRandomMeasure ℱ P N 0 ∧
      StronglyMeasurable[ℱ.predictable.prod inferInstance]
        (fun p : (ℝ≥0 × ℝ) × ℝ ↦ h p.1.1 p.1.2 p.2) ∧
      (∀ s ω z, h s ω z = 0 ∨ h s ω z = 1) ∧
      ¬ StronglyAdapted ℱ (fun (t : ℝ≥0) ω ↦ ∫ p in Ioc 0 t ×ˢ univ, h p.1 ω p.2 ∂N ω -
        ∫ p in Ioc 0 t ×ˢ univ, h p.1 ω p.2 ∂nnvolume.prod 0) := by
  obtain ⟨V, hV⟩ := exists_not_measurableSet_of_continuum_lt_two_power (X := ℝ)
    (Cardinal.mk_real ▸ Cardinal.cantor _)
  refine ⟨_, _, exceptionalMeasure V, fun _ ω ↦ ({ω} : Set ℝ).indicator 1,
    isFilteredPoissonRandomMeasure_exceptionalMeasure V,
    stronglyMeasurable_predictable_indicator_singleton,
    fun _ _ _ ↦ indicator_eq_zero_or_self _ _ _, fun hX ↦ hV ?_⟩
  have h1 := (hX 1).measurable
  simp only [setIntegral_exceptionalMeasure, Measure.prod_zero, Measure.restrict_zero,
    integral_zero_measure, sub_zero] at h1
  have hV0 : MeasurableSet (V \ {0}) := (measurable_indicator_const_iff (1 : ℝ)).1 h1
  rw [← measurableSet_insert (a := (0 : ℝ)), insert_sdiff_singleton] at hV0
  exact measurableSet_insert.1 hV0

end NotAdapted

end TauCeti.Examples.PoissonCompensatedSum
