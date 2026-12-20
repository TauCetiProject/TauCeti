/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Probability.PointProcess.Poisson.PointProcess
public import TauCeti.Probability.RandomMeasure.Intensity

import TauCeti.Probability.PointProcess.Poisson.Intensity
import TauCeti.Probability.PointProcess.Poisson.Laplace
import TauCeti.Probability.PointProcess.Poisson.LinearStatistic

/-!
# The empty-space, nearest-neighbour and `J`-functions

Three functions of a distance `r` describe how the points of a point process `N` lie relative to a
fixed location and to each other.

* The empty-space function `F(r)` is the probability that `N` has a point within distance `r` of
  the origin.
* The nearest-neighbour function `G(r)` is the proportion of the points of `N` in the unit cube
  `[0, 1)^d` that have a further point of `N` within distance `r`: the mean number of such points
  divided by the mean number of points in the cube. Points are counted with multiplicity, and the
  second occurrence at a multiple point is a further point.
* The `J`-function is `J(r) = (1 - G(r)) / (1 - F(r))`.

Distances are measured with closed balls, so all three are constant for `r < 0`: `F = G = 0` and
`J = 1`. For a homogeneous Poisson process `G = F` and `J = 1`: the neighbourhood of a point of the
process looks like the neighbourhood of a fixed location.

## Main definitions

* `TauCeti.emptySpaceFunction P N r`: the empty-space function `F(r)`.
* `TauCeti.nearestNeighbourFunction P N r`: the nearest-neighbour function `G(r)`.
* `TauCeti.jFunction P N r`: the function `J(r)`. Where `F(r) = 1` it has the value `0`, by the
  convention for division by zero.

## Main results

* `TauCeti.emptySpaceFunction_nonneg`, `TauCeti.emptySpaceFunction_le_one`,
  `TauCeti.emptySpaceFunction_mono`, `TauCeti.emptySpaceFunction_of_neg`, and the same four
  statements for `TauCeti.nearestNeighbourFunction`.
* `TauCeti.one_sub_emptySpaceFunction`: `1 - F(r)` is the probability of an empty ball.
* `TauCeti.jFunction_of_neg`: `J(r) = 1` for `r < 0`.
* `TauCeti.Probability.IsPoissonPointProcess.one_sub_emptySpaceFunction`:
  `1 - F(r) = exp(-Λ(B(0, r)))` for a Poisson process with intensity `Λ`.
* `TauCeti.Probability.IsPoissonPointProcess.lintegral_setLIntegral_two_le_count_closedBall`: the
  mean number of points of a Poisson process in `B` that have a further point within distance `r`.
* `TauCeti.Probability.IsPoissonPointProcess.nearestNeighbourFunction_eq_emptySpaceFunction`,
  `TauCeti.Probability.IsPoissonPointProcess.jFunction_eq_one`: `G = F` and `J = 1` for a
  homogeneous Poisson process.

## References

* J. Møller and R. P. Waagepetersen, *Statistical Inference and Simulation for Spatial Point
  Processes*, Chapman & Hall/CRC, 2004, Definition 4.7, (4.8)-(4.10).
* M. N. M. van Lieshout, *Markov Point Processes and their Applications*, Imperial College Press,
  2000, (1.13), p. 36, (1.14), p. 37, and Example 1.21, p. 37.
-/

public section

noncomputable section

open MeasureTheory MeasureTheory.Measure Metric Set
open scoped ENNReal NNReal

namespace TauCeti

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {r s : ℝ}

/-! ### The empty-space function -/

section EmptySpace

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [Zero X] {N : Ω → PointMeasure X}

/-- The **empty-space function** `F(r) = P(N(B(0, r)) ≠ 0)` of a point process `N`, where `B(0, r)`
is the closed ball. -/
def emptySpaceFunction (P : Measure Ω) (N : Ω → PointMeasure X) (r : ℝ) : ℝ :=
  P.real {ω | (N ω).count (closedBall 0 r) ≠ 0}

theorem emptySpaceFunction_def (P : Measure Ω) (N : Ω → PointMeasure X) (r : ℝ) :
    emptySpaceFunction P N r = P.real {ω | (N ω).count (closedBall 0 r) ≠ 0} :=
  (rfl)

/-- The empty-space function is nonnegative. -/
theorem emptySpaceFunction_nonneg : 0 ≤ emptySpaceFunction P N r := by
  rw [emptySpaceFunction_def]
  exact measureReal_nonneg

/-- The empty-space function is at most one. -/
theorem emptySpaceFunction_le_one [IsZeroOrProbabilityMeasure P] :
    emptySpaceFunction P N r ≤ 1 := by
  rw [emptySpaceFunction_def]
  exact measureReal_le_one

/-- The empty-space function is monotone in the distance. -/
theorem emptySpaceFunction_mono [IsFiniteMeasure P] (N : Ω → PointMeasure X) :
    Monotone (emptySpaceFunction P N) := by
  intro r s hrs
  simp only [emptySpaceFunction_def]
  exact measureReal_mono fun ω hω h0 ↦
    hω (nonpos_iff_eq_zero.1 (((N ω).count_mono (closedBall_subset_closedBall hrs)).trans_eq h0))

/-- The empty-space function vanishes at negative distances, where the closed ball is empty. -/
@[simp]
theorem emptySpaceFunction_of_neg (hr : r < 0) : emptySpaceFunction P N r = 0 := by
  simp [emptySpaceFunction_def, closedBall_eq_empty.2 hr]

/-- For a measurable point process on a probability space, `1 - F(r)` is the probability that the
closed ball of radius `r` about the origin contains no point. -/
theorem one_sub_emptySpaceFunction [OpensMeasurableSpace X] [IsProbabilityMeasure P]
    (hN : AEMeasurable N P) (r : ℝ) :
    1 - emptySpaceFunction P N r = P.real {ω | (N ω).count (closedBall 0 r) = 0} := by
  have hm : NullMeasurableSet {ω | (N ω).count (closedBall 0 r) = 0} P :=
    ((PointMeasure.measurable_count measurableSet_closedBall).comp_aemeasurable hN).nullMeasurable
      (measurableSet_singleton 0)
  rw [emptySpaceFunction_def, ← compl_ofPred, probReal_compl_eq_one_sub₀ hm, sub_sub_cancel]

end EmptySpace

/-! ### The nearest-neighbour function and the `J`-function -/

section NearestNeighbour

variable {ι : Type*} [Fintype ι] {N : Ω → PointMeasure (EuclideanSpace ℝ ι)}

/-- The **nearest-neighbour function** of a point process `N` on a Euclidean space: the mean number
of points `x` of `N` in the unit cube `[0, 1)^ι` whose closed ball `B(x, r)` has count at least two,
divided by the mean number of points in the cube. The count of `B(x, r)` includes the point `x`.
If the mean number of points in the cube is `0` or `∞`, the value is `0`. -/
def nearestNeighbourFunction (P : Measure Ω) (N : Ω → PointMeasure (EuclideanSpace ℝ ι))
    (r : ℝ) : ℝ :=
  ((∫⁻ ω, ∫⁻ x in {x | ∀ i, x i ∈ Ico (0 : ℝ) 1},
      {x | 2 ≤ (N ω).count (closedBall x r)}.indicator 1 x ∂(N ω).toMeasure ∂P) /
    intensity P (fun ω ↦ (N ω).toMeasure) {x | ∀ i, x i ∈ Ico (0 : ℝ) 1}).toReal

theorem nearestNeighbourFunction_def (P : Measure Ω) (N : Ω → PointMeasure (EuclideanSpace ℝ ι))
    (r : ℝ) :
    nearestNeighbourFunction P N r =
      ((∫⁻ ω, ∫⁻ x in {x | ∀ i, x i ∈ Ico (0 : ℝ) 1},
          {x | 2 ≤ (N ω).count (closedBall x r)}.indicator 1 x ∂(N ω).toMeasure ∂P) /
        intensity P (fun ω ↦ (N ω).toMeasure) {x | ∀ i, x i ∈ Ico (0 : ℝ) 1}).toReal :=
  (rfl)

/-- The nearest-neighbour function is nonnegative. -/
theorem nearestNeighbourFunction_nonneg : 0 ≤ nearestNeighbourFunction P N r := by
  rw [nearestNeighbourFunction_def]
  exact ENNReal.toReal_nonneg

omit [Fintype ι] in
/-- The unit cube `[0, 1)^ι` is measurable. -/
private theorem measurableSet_forall_mem_Ico [Countable ι] :
    MeasurableSet {x : EuclideanSpace ℝ ι | ∀ i, x i ∈ Ico (0 : ℝ) 1} := by
  simp only [ofPred_forall]
  exact .iInter fun i ↦ measurableSet_Ico.preimage (by fun_prop)

/-- The unit cube `[0, 1)^ι` has volume `1`. -/
private theorem volume_forall_mem_Ico :
    volume {x : EuclideanSpace ℝ ι | ∀ i, x i ∈ Ico (0 : ℝ) 1} = 1 := by
  have h : {x : EuclideanSpace ℝ ι | ∀ i, x i ∈ Ico (0 : ℝ) 1} =
      WithLp.ofLp ⁻¹' univ.pi fun _ ↦ Ico (0 : ℝ) 1 := by
    ext x
    simp
  rw [h, (PiLp.volume_preserving_ofLp ι).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).nullMeasurableSet, Real.volume_pi_Ico]
  simp

/-- The ratio defining the nearest-neighbour function is at most one. -/
private theorem nearestNeighbour_ratio_le_one (hN : AEMeasurable N P) (r : ℝ) :
    (∫⁻ ω, ∫⁻ x in {x | ∀ i, x i ∈ Ico (0 : ℝ) 1},
      {x | 2 ≤ (N ω).count (closedBall x r)}.indicator 1 x ∂(N ω).toMeasure ∂P) /
    intensity P (fun ω ↦ (N ω).toMeasure) {x | ∀ i, x i ∈ Ico (0 : ℝ) 1} ≤ 1 := by
  refine ENNReal.div_le_of_le_mul ?_
  have hN' : AEMeasurable (fun ω ↦ (N ω).toMeasure) P :=
    PointMeasure.measurable_toMeasure.comp_aemeasurable hN
  rw [one_mul, intensity_apply hN' measurableSet_forall_mem_Ico]
  refine lintegral_mono fun ω ↦ ?_
  rw [← setLIntegral_one]
  exact lintegral_mono (indicator_le_self' fun _ _ ↦ zero_le_one)

/-- The nearest-neighbour function of a measurable point process is at most one. -/
theorem nearestNeighbourFunction_le_one (hN : AEMeasurable N P) :
    nearestNeighbourFunction P N r ≤ 1 := by
  rw [nearestNeighbourFunction_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa using nearestNeighbour_ratio_le_one hN r)

/-- The nearest-neighbour function of a measurable point process is monotone in the distance. -/
theorem nearestNeighbourFunction_mono (hN : AEMeasurable N P) :
    Monotone (nearestNeighbourFunction P N) := by
  intro r s hrs
  simp only [nearestNeighbourFunction_def]
  refine ENNReal.toReal_mono
    ((nearestNeighbour_ratio_le_one hN s).trans_lt ENNReal.one_lt_top).ne ?_
  gcongr

/-- The nearest-neighbour function vanishes at negative distances, where all closed balls are
empty. -/
@[simp]
theorem nearestNeighbourFunction_of_neg (hr : r < 0) : nearestNeighbourFunction P N r = 0 := by
  simp [nearestNeighbourFunction_def, closedBall_eq_empty.2 hr]

/-- The **`J`-function** `J(r) = (1 - G(r)) / (1 - F(r))` of a point process on a Euclidean space,
where `G` is the nearest-neighbour function and `F` the empty-space function. Where `F(r) = 1` its
value is `0`. -/
def jFunction (P : Measure Ω) (N : Ω → PointMeasure (EuclideanSpace ℝ ι)) (r : ℝ) : ℝ :=
  (1 - nearestNeighbourFunction P N r) / (1 - emptySpaceFunction P N r)

theorem jFunction_def (P : Measure Ω) (N : Ω → PointMeasure (EuclideanSpace ℝ ι)) (r : ℝ) :
    jFunction P N r = (1 - nearestNeighbourFunction P N r) / (1 - emptySpaceFunction P N r) :=
  (rfl)

/-- The `J`-function is one at negative distances. -/
@[simp]
theorem jFunction_of_neg (hr : r < 0) : jFunction P N r = 1 := by
  simp [jFunction_def, hr]

end NearestNeighbour

/-! ### Poisson processes -/

namespace Probability

/-- **Empty space of a Poisson process**: `1 - F(r) = exp(-Λ(B(0, r)))` for a Poisson process with
intensity `Λ`, if the closed ball `B(0, r)` has finite intensity. -/
theorem IsPoissonPointProcess.one_sub_emptySpaceFunction {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [Zero X] {N : Ω → PointMeasure X} {Λ : Measure X}
    (h : IsPoissonPointProcess P N Λ) (hfin : Λ (closedBall 0 r) ≠ ∞) :
    1 - emptySpaceFunction P N r = Real.exp (-(Λ (closedBall 0 r)).toReal) := by
  have := IsPoissonRandomMeasure.isProbabilityMeasure h
  rw [TauCeti.one_sub_emptySpaceFunction h.measurable.aemeasurable]
  simpa only [PointMeasure.count_eq_zero_iff] using
    IsPoissonRandomMeasure.measureReal_apply_eq_zero_eq_exp h measurableSet_closedBall hfin

/-- The mean number of points of a Poisson process in `B` that have a further point within distance
`r` is the integral over `B`, against the intensity, of the probability that the process has a point
in the closed ball `B(x, r)`. -/
theorem IsPoissonPointProcess.lintegral_setLIntegral_two_le_count_closedBall {X : Type*}
    [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {N : Ω → PointMeasure X} {Λ : Measure X} [SigmaFinite Λ] (h : IsPoissonPointProcess P N Λ)
    {B : Set X} (hB : MeasurableSet B) (r : ℝ) :
    ∫⁻ ω, ∫⁻ x in B, {x | 2 ≤ (N ω).count (closedBall x r)}.indicator 1 x ∂(N ω : Measure X) ∂P =
      ∫⁻ x in B, P {ω | (N ω).count (closedBall x r) ≠ 0} ∂Λ := by
  classical
  rcases lt_or_ge r 0 with hr | hr
  · simp [closedBall_eq_empty.2 hr]
  -- The Mecke equation for `F(x, t) = 1[x ∈ B, 2 ≤ t]` and the statistic `N(B(x, r))`.
  let g (x : X) : X → ℝ≥0∞ := (closedBall x r).indicator 1
  have hg : Measurable (Function.uncurry g) :=
    (measurable_one.indicator (measurableSet_le (measurable_snd.dist measurable_fst)
      measurable_const) : Measurable ({p : X × X | dist p.2 p.1 ≤ r}.indicator 1))
  have hgint (x : X) (ξ : PointMeasure X) :
      ∫⁻ y, g x y ∂(ξ : Measure X) = ξ.count (closedBall x r) := by
    rw [lintegral_indicator_one measurableSet_closedBall, PointMeasure.coe_count]
  let F (x : X) (t : ℝ≥0∞) : ℝ≥0∞ := (B ×ˢ Ici 2).indicator 1 (x, t)
  have hF : Measurable (Function.uncurry F) := measurable_one.indicator (hB.prod measurableSet_Ici)
  have hcount (ξ : PointMeasure X) (A : Set X) : 2 ≤ (ξ : Measure X) A ↔ 2 ≤ ξ.count A := by
    rw [← PointMeasure.coe_count, ← ENat.toENNReal_ofNat, ENat.toENNReal_le]
  have hmecke := IsPoissonRandomMeasure.lintegral_mecke_lintegral h hg hF
  simp only [hgint] at hmecke
  refine Eq.trans (lintegral_congr fun ω ↦ ?_) (hmecke.trans ?_)
  · rw [← lintegral_indicator hB]
    refine lintegral_congr fun x ↦ ?_
    simp [F, indicator_apply, hcount, ite_and]
  · rw [← lintegral_indicator hB]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ B
    · have hm : MeasurableSet {ω | (N ω).count (closedBall x r) ≠ 0} :=
        (PointMeasure.measurable_count measurableSet_closedBall).comp h.measurable
          (measurableSet_singleton 0).compl
      rw [indicator_of_mem hx, ← lintegral_indicator_one hm]
      refine lintegral_congr fun ω ↦ ?_
      -- Adding the point `x` raises the count of `B(x, r)` by one.
      have hadd : 2 ≤ (N ω : Measure X) (closedBall x r) + 1 ↔
          (N ω : Measure X) (closedBall x r) ≠ 0 := by
        rw [← PointMeasure.coe_count, ← one_add_one_eq_two,
          ENNReal.add_le_add_iff_right ENNReal.one_ne_top, ← ENat.toENNReal_one,
          ENat.toENNReal_le, Order.one_le_iff_ne_zero, ne_eq, ne_eq, ENat.toENNReal_eq_zero]
      simp [F, g, indicator_apply, hx, hr, hadd]
    · simp [F, indicator_apply, hx]

/-- **Nearest neighbours of a homogeneous Poisson process**: the nearest-neighbour function equals
the empty-space function. At rate `0` both vanish. -/
theorem IsPoissonPointProcess.nearestNeighbourFunction_eq_emptySpaceFunction {ι : Type*}
    [Fintype ι] {N : Ω → PointMeasure (EuclideanSpace ℝ ι)} {lam : ℝ≥0}
    (h : IsPoissonPointProcess P N ((lam : ℝ≥0∞) • volume)) (r : ℝ) :
    nearestNeighbourFunction P N r = emptySpaceFunction P N r := by
  have := IsPoissonRandomMeasure.isProbabilityMeasure h
  rcases eq_or_ne lam 0 with rfl | hlam
  · -- Without points both functions vanish, the left side by the convention `0 / 0 = 0`.
    have hF := h.one_sub_emptySpaceFunction (r := r)
    simp only [ENNReal.coe_zero, zero_smul, zero_apply, ENNReal.toReal_zero, neg_zero,
      Real.exp_zero, sub_eq_self] at hF
    rw [hF ENNReal.zero_ne_top, nearestNeighbourFunction_def,
      IsPoissonRandomMeasure.intensity_eq h, h.lintegral_setLIntegral_two_le_count_closedBall
        measurableSet_forall_mem_Ico r]
    simp
  have hvoid (x : EuclideanSpace ℝ ι) : P {ω | (N ω).count (closedBall x r) ≠ 0} =
      P {ω | (N ω).count (closedBall 0 r) ≠ 0} := by
    have hm (y : EuclideanSpace ℝ ι) : MeasurableSet {ω | (N ω).toMeasure (closedBall y r) = 0} :=
      (Measure.measurable_coe measurableSet_closedBall).comp
        (IsPoissonRandomMeasure.measurable h) (measurableSet_singleton 0)
    simp only [ne_eq, PointMeasure.count_eq_zero_iff, ← compl_ofPred, prob_compl_eq_one_sub (hm _),
      IsPoissonRandomMeasure.measure_apply_eq_zero_eq_expNeg h measurableSet_closedBall,
      smul_apply, addHaar_closedBall_center]
  rw [nearestNeighbourFunction_def, emptySpaceFunction_def, measureReal_def,
    h.lintegral_setLIntegral_two_le_count_closedBall measurableSet_forall_mem_Ico r,
    IsPoissonRandomMeasure.intensity_eq h]
  simp only [hvoid, setLIntegral_const, smul_apply, volume_forall_mem_Ico, smul_eq_mul, mul_one]
  rw [ENNReal.mul_div_cancel_right (by simpa using hlam) ENNReal.coe_ne_top]

/-- The `J`-function of a homogeneous Poisson process is identically one. -/
theorem IsPoissonPointProcess.jFunction_eq_one {ι : Type*} [Fintype ι]
    {N : Ω → PointMeasure (EuclideanSpace ℝ ι)} {lam : ℝ≥0}
    (h : IsPoissonPointProcess P N ((lam : ℝ≥0∞) • volume)) (r : ℝ) : jFunction P N r = 1 := by
  have hF : 1 - emptySpaceFunction P N r ≠ 0 := by
    rw [h.one_sub_emptySpaceFunction
      (ENNReal.mul_ne_top ENNReal.coe_ne_top measure_closedBall_lt_top.ne)]
    exact Real.exp_ne_zero _
  rw [jFunction_def, h.nearestNeighbourFunction_eq_emptySpaceFunction, div_self hF]

end Probability

end TauCeti
