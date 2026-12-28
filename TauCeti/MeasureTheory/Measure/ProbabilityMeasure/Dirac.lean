/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.DiracProba

/-!
# Point masses as probability measures

Mathlib's `MeasureTheory.diracProba_toMeasure_apply'` evaluates the measure underlying the point
mass `diracProba x` on a measurable set. This file evaluates the `ℝ≥0`-valued point mass itself,
computes its push-forward along a measurable map, and characterizes weak convergence to a point
mass.

## Main declarations

* `MeasureTheory.diracProba_toMeasure`: the underlying measure of `diracProba x` is
  `Measure.dirac x`.
* `MeasureTheory.Measure.toProbabilityMeasure_dirac`: the probability measure bundling
  `Measure.dirac x` is `diracProba x`.
* `MeasureTheory.diracProba_apply'`: the mass of a measurable set under a point mass.
* `MeasureTheory.ProbabilityMeasure.map_diracProba`: the push-forward of a point mass is the
  point mass at the image point.
* `MeasureTheory.ProbabilityMeasure.tendsto_diracProba_of_forall_isOpen`: probability measures
  converge weakly to a point mass if the masses of the open sets containing the atom tend to `1`.
* `MeasureTheory.ProbabilityMeasure.tendsto_diracProba_iff`: in a completely regular space, this
  condition is also necessary.
-/

public section

open Filter Set
open scoped BoundedContinuousFunction NNReal Topology

namespace MeasureTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The underlying measure of `diracProba x` is `Measure.dirac x`. -/
@[simp]
theorem diracProba_toMeasure (x : X) :
    (diracProba x : Measure X) = Measure.dirac x := (rfl)

/-- Bundling `Measure.dirac x` as a probability measure gives `diracProba x`. -/
@[simp]
theorem Measure.toProbabilityMeasure_dirac (x : X) :
    (Measure.dirac x).toProbabilityMeasure = diracProba x := (rfl)

/-- The point mass at `x` gives a measurable set `A` mass `1` if `x ∈ A`, and `0` otherwise. -/
@[simp]
theorem diracProba_apply' (x : X) {A : Set X} (hA : MeasurableSet A) :
    diracProba x A = A.indicator 1 x := by
  rw [← ENNReal.coe_inj, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    diracProba_toMeasure_apply' x hA]
  by_cases hx : x ∈ A <;> simp [hx]

/-- The push-forward of the point mass at `x` along a measurable map `f` is the point mass at
`f x`. -/
@[simp]
theorem ProbabilityMeasure.map_diracProba {f : X → Y} (hf : Measurable f) (x : X) :
    (diracProba x).map f = diracProba (f x) :=
  toMeasure_injective (Measure.map_dirac' hf x)

/-- **Weak convergence to a point mass.** If the mass of every open set containing `x` tends to `1`
under probability measures `μ i`, along any filter, then `μ i` converges weakly to the point mass at
`x`. -/
theorem ProbabilityMeasure.tendsto_diracProba_of_forall_isOpen {ι : Type*} [TopologicalSpace X]
    [OpensMeasurableSpace X] {l : Filter ι} {μ : ι → ProbabilityMeasure X} {x : X}
    (h : ∀ U : Set X, IsOpen U → x ∈ U → Tendsto (fun i ↦ (μ i : Measure X) U) l (𝓝 1)) :
    Tendsto μ l (𝓝 (diracProba x)) := by
  obtain rfl | _ := l.eq_or_neBot
  · exact tendsto_bot
  refine tendsto_iff_forall_integral_tendsto.2 <|
    BoundedContinuousFunction.tendsto_integral_of_forall_integral_le_liminf_integral fun f hf ↦ ?_
  rw [diracProba_toMeasure, integral_dirac' _ _ f.continuous.stronglyMeasurable]
  have hbdd : IsBoundedUnder (· ≤ ·) l fun i ↦ ∫ y, f y ∂(μ i : Measure X) :=
    isBoundedUnder_of ⟨‖f‖, fun i ↦ (le_abs_self _).trans (f.norm_integral_le_norm _)⟩
  -- for `c < f x`, the integral of `f` is at least `c` times the mass of `{c ≤ f}`, which contains
  -- the open set `{c < f}`
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
  have hc' : Tendsto (fun i ↦ (μ i : Measure X).real {y | c ≤ f y}) l (𝓝 1) :=
    (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        (h _ (isOpen_lt continuous_const f.continuous) hc) tendsto_const_nhds
        (fun i ↦ measure_mono fun y (hy : c < f y) ↦ hy.le) fun i ↦ prob_le_one
  have hlim := hc'.const_mul c
  rw [mul_one] at hlim
  rw [← hlim.liminf_eq]
  exact liminf_le_liminf (.of_forall fun i ↦ mul_meas_ge_le_integral_of_nonneg
    (.of_forall hf) (f.integrable _) c) hlim.isBoundedUnder_ge hbdd.isCoboundedUnder_ge

/-- **Weak convergence to a point mass** in a completely regular space, for instance a metric space:
along any filter, `μ i` converges weakly to the point mass at `x` exactly when the mass of every
open set containing `x` tends to `1`. -/
theorem ProbabilityMeasure.tendsto_diracProba_iff {ι : Type*} [TopologicalSpace X]
    [OpensMeasurableSpace X] [CompletelyRegularSpace X] {l : Filter ι}
    {μ : ι → ProbabilityMeasure X} {x : X} :
    Tendsto μ l (𝓝 (diracProba x)) ↔
      ∀ U : Set X, IsOpen U → x ∈ U → Tendsto (fun i ↦ (μ i : Measure X) U) l (𝓝 1) := by
  refine ⟨fun h U hU hx ↦ ?_, tendsto_diracProba_of_forall_isOpen⟩
  -- `g` is continuous with values in `[0, 1]`, equal to `1` at `x` and to `0` off `U`
  obtain ⟨f, hfx, hf⟩ := CompletelyRegularSpace.exists_BCNN hU.isClosed_compl (by simpa using hx)
  obtain ⟨g, hg⟩ : ∃ g : X →ᵇ ℝ≥0, ∀ y, g y = min (f y) 1 :=
    ⟨.mkOfBound ⟨fun y ↦ min (f y) 1, by fun_prop⟩ 1 fun y z ↦
      abs_sub_le_of_nonneg_of_le NNReal.zero_le_coe (by simp) NNReal.zero_le_coe (by simp),
      fun _ ↦ rfl⟩
  have hlim := ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.1 h g
  rw [diracProba_toMeasure, lintegral_dirac' _ (by fun_prop), hg, hfx, min_self] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds
    (fun i ↦ ?_) fun i ↦ prob_le_one
  rw [← lintegral_indicator_one hU.measurableSet]
  refine lintegral_mono fun y ↦ ?_
  by_cases hy : y ∈ U
  · simp [hg, hy]
  · simp [hg, hy, hf y hy]

end MeasureTheory
