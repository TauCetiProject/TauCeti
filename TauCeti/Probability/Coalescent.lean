/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Harmonic.Defs
public import TauCeti.Probability.Distributions.Hypoexponential.Basic
public import TauCeti.Probability.Distributions.Hypoexponential.Transforms
import TauCeti.Probability.Distributions.Hypoexponential.Cdf

/-!
# Height and total branch length in Kingman's coalescent

With `k` lineages the next merger occurs at rate `k (k - 1) / 2`. Under the product law of
these waiting times, the height is their sum and the total branch length is the sum after
multiplying each waiting time by the number of lineages. Both sums are hypoexponential.

* `TauCeti.Probability.integral_treeHeight` and `TauCeti.Probability.variance_treeHeight`
  give the mean and variance of the height.
* `TauCeti.Probability.integral_treeLength` gives twice the harmonic number `H_{n-1}`.
* `TauCeti.Probability.variance_treeLength` gives four times the sum of inverse squares.
* `TauCeti.Probability.measureReal_treeLength_le` gives the distribution function of the
  maximum of `n - 1` independent exponential variables of rate `1 / 2`.

For samples of size zero or one, both statistics are empty sums and have law `δ₀`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset

namespace TauCeti.Probability

/-- Merger rate with `k` lineages. -/
def coalescentRate (k : ℕ) : ℝ := (k : ℝ) * (k - 1 : ℝ) / 2

theorem coalescentRate_def (k : ℕ) : coalescentRate k = (k : ℝ) * (k - 1 : ℝ) / 2 := (rfl)

/-- The rate at a waiting-time coordinate, indexed starting from zero. -/
theorem coalescentRate_add_two (j : ℕ) :
    coalescentRate (j + 2) = (j + 2 : ℝ) * (j + 1 : ℝ) / 2 := by
  rw [coalescentRate_def]
  push_cast
  ring

/-- Merger rates are positive from two lineages onwards. -/
theorem coalescentRate_add_two_pos (j : ℕ) : 0 < coalescentRate (j + 2) := by
  rw [coalescentRate_add_two]
  positivity

/-- Independent holding times, with coordinate `j` representing the wait with `j + 2` lineages. -/
def coalescentTimes (n : ℕ) : Measure (Fin (n - 1) → ℝ) :=
  Measure.pi fun j ↦ expMeasure (coalescentRate (j.val + 2))

theorem coalescentTimes_def (n : ℕ) :
    coalescentTimes n = Measure.pi fun j ↦ expMeasure (coalescentRate (j.val + 2)) := (rfl)

instance (n : ℕ) : IsProbabilityMeasure (coalescentTimes n) := by
  let _ (j : Fin (n - 1)) := isProbabilityMeasure_expMeasure (coalescentRate_add_two_pos j.val)
  rw [coalescentTimes_def]
  infer_instance

/-- The time until a single lineage remains. -/
def treeHeight {n : ℕ} (x : Fin (n - 1) → ℝ) : ℝ := ∑ j, x j

theorem treeHeight_def {n : ℕ} (x : Fin (n - 1) → ℝ) : treeHeight x = ∑ j, x j := (rfl)

/-- Total time summed over all branches. -/
def treeLength {n : ℕ} (x : Fin (n - 1) → ℝ) : ℝ := ∑ j, ((j.val : ℝ) + 2) * x j

theorem treeLength_def {n : ℕ} (x : Fin (n - 1) → ℝ) :
    treeLength x = ∑ j, ((j.val : ℝ) + 2) * x j := (rfl)

/-- Tree height is a sum of independent exponentials with the merger rates. -/
theorem hasLaw_treeHeight (n : ℕ) :
    HasLaw treeHeight (hypoexponentialMeasure fun j : Fin (n - 1) ↦
      coalescentRate (j.val + 2)) (coalescentTimes n) := by
  refine ⟨by unfold treeHeight; fun_prop, ?_⟩
  rw [hypoexponentialMeasure_eq_map
      (fun j : Fin (n - 1) ↦ coalescentRate_add_two_pos j.val)]
  rfl

/-- The expected height of a nonempty sample is `2 (1 - 1 / n)`. -/
theorem integral_treeHeight {n : ℕ} (hn : 1 ≤ n) :
    ∫ x, treeHeight x ∂coalescentTimes n = 2 * (1 - 1 / (n : ℝ)) := by
  rw [(hasLaw_treeHeight n).integral_eq,
    integral_id_hypoexponentialMeasure
      (fun j : Fin (n - 1) ↦ coalescentRate_add_two_pos j.val),
    Fin.sum_univ_eq_sum_range (fun j ↦ (coalescentRate (j + 2))⁻¹)]
  have hterm (j : ℕ) : (coalescentRate (j + 2))⁻¹ =
      2 / ((j : ℝ) + 1) - 2 / (((j + 1 : ℕ) : ℝ) + 1) := by
    rw [coalescentRate_add_two, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  simp_rw [hterm]
  rw [sum_range_sub' (fun j : ℕ ↦ 2 / ((j : ℝ) + 1)), Nat.cast_sub hn, Nat.cast_one,
    Nat.cast_zero]
  ring

/-- The variance is the sum of the squared reciprocal merger rates. -/
theorem variance_treeHeight (n : ℕ) :
    Var[treeHeight; coalescentTimes n] =
      ∑ j ∈ range (n - 1), 4 / (((j : ℝ) + 2) ^ 2 * ((j : ℝ) + 1) ^ 2) := by
  rw [(hasLaw_treeHeight n).variance_eq,
    variance_id_hypoexponentialMeasure
      (fun j : Fin (n - 1) ↦ coalescentRate_add_two_pos j.val),
    Fin.sum_univ_eq_sum_range (fun j ↦ (coalescentRate (j + 2) ^ 2)⁻¹)]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [coalescentRate_add_two, div_pow, inv_div, mul_pow]
  norm_num

/-- The holding time at index `j`, scaled by the number of branches, has rate `(j+1)/2`. -/
theorem hasLaw_mul_coalescentTime {n : ℕ} (j : Fin (n - 1)) :
    HasLaw (fun x ↦ ((j.val : ℝ) + 2) * x j)
      (expMeasure (((j.val : ℝ) + 1) * (1 / 2))) (coalescentTimes n) := by
  let μ := fun j : Fin (n - 1) ↦ expMeasure (coalescentRate (j.val + 2))
  let _ (j : Fin (n - 1)) : IsProbabilityMeasure (μ j) :=
    isProbabilityMeasure_expMeasure (coalescentRate_add_two_pos j.val)
  have hr : coalescentRate (j.val + 2) / ((j.val : ℝ) + 2) = ((j.val : ℝ) + 1) * (1 / 2) := by
    rw [coalescentRate_add_two]
    field_simp
  rw [← hr]
  exact (measurePreserving_eval μ j).hasLaw.const_mul_expMeasure (by positivity)

/-- Weighting each waiting time by its number of branches makes the rates `1/2, 2/2, …`. -/
theorem hasLaw_treeLength (n : ℕ) :
    HasLaw treeLength (hypoexponentialMeasure fun j : Fin (n - 1) ↦
      ((j.val : ℝ) + 1) * (1 / 2)) (coalescentTimes n) := by
  let μ := fun j : Fin (n - 1) ↦ expMeasure (coalescentRate (j.val + 2))
  let _ (j : Fin (n - 1)) : IsProbabilityMeasure (μ j) :=
    isProbabilityMeasure_expMeasure (coalescentRate_add_two_pos j.val)
  refine (iIndepFun_pi (μ := μ) (X := fun j x ↦ ((j.val : ℝ) + 2) * x)
    (fun _ ↦ by fun_prop)).hasLaw_sum_hypoexponentialMeasure ?_
  exact hasLaw_mul_coalescentTime

/-- Expected total branch length for a sample of size `n`. -/
theorem integral_treeLength (n : ℕ) :
    ∫ x, treeLength x ∂coalescentTimes n = 2 * (harmonic (n - 1) : ℝ) := by
  rw [(hasLaw_treeLength n).integral_eq, integral_id_hypoexponentialMeasure (fun _ ↦ by positivity),
    Fin.sum_univ_eq_sum_range (fun j ↦ (((j : ℝ) + 1) * (1 / 2))⁻¹), harmonic,
    Rat.cast_sum, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  push_cast
  field_simp

/-- The variance of total branch length is four times the sum of inverse squares. -/
theorem variance_treeLength (n : ℕ) :
    Var[treeLength; coalescentTimes n] =
      4 * ∑ j ∈ range (n - 1), 1 / ((j : ℝ) + 1) ^ 2 := by
  rw [(hasLaw_treeLength n).variance_eq, variance_id_hypoexponentialMeasure (fun _ ↦ by positivity),
    Fin.sum_univ_eq_sum_range (fun j ↦ ((((j : ℝ) + 1) * (1 / 2)) ^ 2)⁻¹), mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [mul_pow, mul_inv]
  norm_num
  ring

/-- The distribution function of total branch length on the nonnegative half-line. -/
theorem measureReal_treeLength_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (coalescentTimes n).real {x | treeLength x ≤ t} = (1 - Real.exp (-(t / 2))) ^ (n - 1) := by
  have h := hasLaw_treeLength n
  have := h.isProbabilityMeasure_iff.mp inferInstance
  rw [h.measureReal_eq (p := fun x ↦ x ≤ t) measurableSet_Iic]
  have hc := cdf_hypoexponentialMeasure_succ_mul (n - 1) (r := 1 / 2) (by norm_num) ht
  rw [cdf_eq_real, show (1 / 2 : ℝ) * t = t / 2 by ring] at hc
  exact hc

end TauCeti.Probability
