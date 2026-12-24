/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Stable.Classification
public import TauCeti.Probability.Distributions.Stable.PDF
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.CentralLimitTheorem
import TauCeti.Probability.Distributions.Cauchy.Basic
import TauCeti.Probability.Distributions.Gaussian.CharFun
import TauCeti.Probability.Distributions.Stable.Operations
import TauCeti.Probability.InfinitelyDivisible.Uniqueness

/-!
# Limit laws of normalized sums as concrete stable laws

These examples find the parameters of the stable law in
`ProbabilityTheory.iIndepFun.exists_eq_stableMeasure_of_tendstoInDistribution` for some summands,
and check its hypotheses.

* For summands with variance `v ≠ 0` the limit is `N(0, v)`, the law
  `stableMeasure 2 0 √(v / 2) 0`, and the limit density is the normal density.
* For standard Cauchy summands `S n / n` is standard Cauchy, the limit is `stableMeasure 1 0 1 0`,
  and the limit density at `0` is `1 / π`.
* The totally skewed laws of index `1 / 2` are the Lévy law and its reflection. The characteristic
  function `exp (-|t| ^ (1 / 2) (1 + i sgn t))` has skewness `-1` and scale `1`, and no law
  `stableMeasure (1 / 2) 1 1 m` has it.
* The limit must not be a point mass: `S n / n → 0` for constant summands `0`, and `δ₀` is not a
  stable law of positive scale. Its inversion density is `0`.
-/

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Filter
open scoped NNReal

namespace TauCeti.Examples.StableClassification

/-! ### Summands with finite variance -/

/-- The normal law `N(0, v)` is `stableMeasure 2 0 √(v / 2) 0`. For `v > 0` it is a stable law of
shape `2` with scale `√(v / 2) > 0`. For `v = 0` both sides are the point mass `δ₀`, which is not a
stable law. -/
example (v : ℝ≥0) : gaussianReal 0 v = stableMeasure 2 0 (NNReal.sqrt (v / 2)) 0 := by
  rw [stableMeasure_two (by simp), NNReal.sq_sqrt, mul_div_cancel₀ _ two_ne_zero]

/-- For `v > 0` the density of the limit is the normal density. For `v = 0` the law is `δ₀`, which
has no density, and both functions are `0`. -/
example (v : ℝ≥0) : stablePDFReal 2 0 (NNReal.sqrt (v / 2)) 0 = gaussianPDFReal 0 v := by
  ext x
  rw [stablePDFReal_def, stableMeasure_two (by simp), charFunDensity_gaussianReal, NNReal.sq_sqrt,
    mul_div_cancel₀ _ two_ne_zero]

/-- For square-integrable summands with mean `m` and variance `v`, `(S n - n m) / √n` converges in
distribution to `N(0, v)`, which is `stableMeasure 2 0 √(v / 2) 0`. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hX : MemLp (X 0) 2 P) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (∑ i ∈ Finset.range n, X i ω - n * P[X 0]) / √n) atTop id (fun _ ↦ P)
      (gaussianReal 0 Var[X 0; P].toNNReal) := by
  simpa only [div_eq_inv_mul] using
    tendstoInDistribution_inv_sqrt_mul_sum_sub HasLaw.id hX hindep hident

/-! ### Cauchy summands -/

/-- The standard Cauchy law is stable of shape `1`, with skewness `0`, scale `1` and location
`0`. -/
example : cauchyMeasure 0 1 = stableMeasure 1 0 1 0 :=
  (stableMeasure_one_zero 1 0).symm

/-- For independent standard Cauchy summands, `S n / n` converges in distribution to the standard
Cauchy law. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (cauchyMeasure 0 1) P) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (∑ i ∈ Finset.range n, X i ω - 0) / n) atTop id
      (fun _ ↦ P) (cauchyMeasure 0 1) := by
  have hX (i : ℕ) : AEMeasurable (X i) P := (hlaw i).aemeasurable
  refine (tendstoInDistribution_iff_tendsto_charFun (fun _ ↦ by fun_prop) aemeasurable_id).2
    fun t ↦ tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
  -- The average of `n ≥ 1` summands has the law of one summand.
  have : NeZero n := ⟨hn.ne'⟩
  have h := (hindep.precomp Fin.val_injective).hasLaw_average_cauchyMeasure
    (fun i : Fin n ↦ hlaw i)
  simp only [Fintype.card_fin] at h
  simp only [Measure.map_id, sub_zero, Finset.sum_range, div_eq_inv_mul, h.map_eq]

/-- The standard Cauchy density at `0` is `1 / π`. -/
example : stablePDFReal 1 0 1 0 0 = 1 / Real.pi := by
  have h2 (t : ℝ) : Complex.exp (-(t * (0 : ℝ) * Complex.I)) * charFun (cauchyMeasure 0 1) t =
      (Real.exp (-(1 * |t|)) : ℂ) := by
    simp [charFun_cauchyMeasure]
  rw [stablePDFReal_def, stableMeasure_one_zero, Measure.charFunDensity_def]
  simp_rw [h2]
  rw [integral_complex_ofReal, integral_exp_neg_mul_abs one_pos, Complex.ofReal_re]
  field_simp

/-! ### Totally skewed laws of index one half -/

/-- The law with characteristic function `exp (-|t| ^ (1 / 2) (1 + i sgn t))` has skewness `-1`. -/
example (t : ℝ) : charFun (stableMeasure (1 / 2) (-1) 1 (-1)) t =
    Complex.exp (-(|t| ^ (1 / 2 : ℝ) : ℝ) * (1 + Real.sign t * Complex.I)) := by
  rw [charFun_stableMeasure ⟨by norm_num, by norm_num⟩ (by simp),
    stableCharacteristicExponent_add_location_eq_s1_of_ne_one (by norm_num) (by norm_num),
    stableS1Location_of_ne_one (by norm_num)]
  have h : Real.tan (Real.pi * (1 / 2) / 2) = 1 := by
    rw [show Real.pi * (1 / 2) / 2 = Real.pi / 4 by ring, Real.tan_pi_div_four]
  rw [h]
  congr 1
  simp only [NNReal.coe_one, one_mul]
  push_cast
  ring

/-- Control for the sign of the skewness: the Lévy measures of the two totally skewed laws of index
`1 / 2` are carried by opposite half-lines, so no choice of the location makes them equal. -/
example (m m' : ℝ) : stableMeasure (1 / 2) (-1) 1 m ≠ stableMeasure (1 / 2) 1 1 m' := by
  intro h
  have hα : (1 / 2 : ℝ) ∈ Set.Ioo 0 2 := ⟨by norm_num, by norm_num⟩
  have hT := (h ▸ hasLevyTriplet_stableMeasure hα (by simp) one_ne_zero m).unique
    (hasLevyTriplet_stableMeasure hα (by simp) one_ne_zero m')
  have hν : stableLevyMeasure (1 / 2) (-1) = stableLevyMeasure (1 / 2) 1 := by
    simpa using congrArg LevyTriplet.levyMeasure hT
  have h1 := congrArg (· (Set.Ioi 1)) hν
  simp only [stableLevyMeasure_Ioi hα (by simp : |(-1 : ℝ)| ≤ 1) one_pos,
    stableLevyMeasure_Ioi hα (by simp : |(1 : ℝ)| ≤ 1) one_pos] at h1
  have h2 := stableLevyDensity_coefficient_pos hα
  rw [add_neg_cancel, mul_zero, zero_div, ENNReal.ofReal_zero, eq_comm,
    ENNReal.ofReal_eq_zero] at h1
  exact h1.not_gt (by positivity)

/-! ### Degenerate limits -/

/-- A point mass is not a stable law of positive scale. -/
example (c α β m : ℝ) {s : ℝ≥0} (hs : 0 < s) : Measure.dirac c ≠ stableMeasure α β s m :=
  fun h ↦ not_isDegenerate_stableMeasure hs m (h ▸ isDegenerate_dirac c)

/-- The normalized sums of constant summands `0` converge to `δ₀`, so the limit in the theorem has
to be assumed not to be a point mass. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] :
    TendstoInDistribution (fun (n : ℕ) (_ : Ω) ↦ ((∑ _i ∈ Finset.range n, (0 : ℝ)) - 0) / n) atTop
      id (fun _ ↦ P) (Measure.dirac 0) :=
  (tendstoInDistribution_iff_tendsto_charFun (fun _ ↦ by fun_prop) aemeasurable_id).2 fun t ↦ by
    simp

/-- The inversion density of `δ₀` is `0`, since its characteristic function is not integrable. -/
example (x : ℝ) : (Measure.dirac (0 : ℝ)).charFunDensity x = 0 := by
  simp

end TauCeti.Examples.StableClassification
