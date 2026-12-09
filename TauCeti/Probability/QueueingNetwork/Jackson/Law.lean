/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.QueueingNetwork.Jackson.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# The product-form law of an open migration process

The product-form law of an open migration process (an open Jackson network) is the measure on
the states `Fin J → ℕ` that gives the state `n` the mass `jacksonWeight α φ n / ∑_m
jacksonWeight α φ m`. It is the zero measure when the sum of the weights is infinite.

## Main definitions

* `TauCeti.Probability.jacksonLaw α φ`: the product-form law.

## Main statements

* `TauCeti.Probability.tsum_jacksonWeight`: the sum of the product weights is the product of the
  station sums `∑_r nodeWeight α φ j r`.
* `TauCeti.Probability.jacksonLaw_singleton`: the mass of `n` factors as
  `∏_j nodeWeight α φ j (n j) / ∑_r nodeWeight α φ j r`. If every station sum is finite, the law
  is a probability measure and, under it, the station counts are independent, each with the law of
  an isolated station. A network whose state has this law at a given time has independent station
  counts at that time.
* `TauCeti.Probability.isProbabilityMeasure_jacksonLaw`: if every station sum is finite, the law
  is a probability measure.
* `TauCeti.Probability.isBalanced_jacksonLaw`: **Jackson's theorem**, part (b): under the
  hypotheses of `TauCeti.Probability.isBalanced_jacksonWeight`, the point masses of the law are
  balanced for the rates of the network.

## References

* F. P. Kelly, *Reversibility and Stochastic Networks*, Wiley, 1979, Theorem 2.4, p. 49, with
  its proof on p. 50.
-/

public section

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {J : ℕ}

/-- The **product-form law** of an open migration process: the product weights divided by
their sum, as a measure on the states. -/
noncomputable def jacksonLaw (α : Fin J → ℝ≥0) (φ : Fin J → ℕ → ℝ≥0) :
    Measure (Fin J → ℕ) :=
  Measure.sum fun n ↦ (jacksonWeight α φ n / ∑' m, jacksonWeight α φ m) • Measure.dirac n

/-- The defining formula of `jacksonLaw`. -/
theorem jacksonLaw_def (α : Fin J → ℝ≥0) (φ : Fin J → ℕ → ℝ≥0) :
    jacksonLaw α φ =
      Measure.sum fun n ↦ (jacksonWeight α φ n / ∑' m, jacksonWeight α φ m) • Measure.dirac n :=
  (rfl)

/-- The product-form law gives a state its weight divided by the sum of the weights. -/
theorem jacksonLaw_singleton_eq_div (α : Fin J → ℝ≥0) (φ : Fin J → ℕ → ℝ≥0)
    (n : Fin J → ℕ) :
    jacksonLaw α φ {n} = jacksonWeight α φ n / ∑' m, jacksonWeight α φ m := by
  rw [jacksonLaw_def, Measure.sum_apply _ (measurableSet_singleton n),
    tsum_eq_single n fun m hm ↦ by simp [hm]]
  simp

/-- The sum of the product weights is the product of the station sums. -/
theorem tsum_jacksonWeight (α : Fin J → ℝ≥0) (φ : Fin J → ℕ → ℝ≥0) :
    ∑' n, jacksonWeight α φ n = ∏ j, ∑' r, nodeWeight α φ j r := by
  simp only [jacksonWeight_def]
  exact (ENNReal.prod_tsum fun j r ↦ nodeWeight α φ j r).symm

/-- Each station sum is at least `1`, the weight of the empty station. -/
theorem one_le_tsum_nodeWeight (α : Fin J → ℝ≥0) (φ : Fin J → ℕ → ℝ≥0) (j : Fin J) :
    1 ≤ ∑' r, nodeWeight α φ j r := by
  simpa using le_tsum (nodeWeight α φ j) 0

/-- **The singleton masses factor over the stations**: the product-form law gives `n` the mass
`∏_j nodeWeight α φ j (n j) / ∑_r nodeWeight α φ j r`. When a station sum is infinite, both
sides are `0`. When every station sum is finite, the law is a probability measure
(`isProbabilityMeasure_jacksonLaw`) and this factorization makes the station counts independent
under it. -/
theorem jacksonLaw_singleton (α : Fin J → ℝ≥0) (φ : Fin J → ℕ → ℝ≥0) (n : Fin J → ℕ) :
    jacksonLaw α φ {n} = ∏ j, nodeWeight α φ j (n j) / ∑' r, nodeWeight α φ j r := by
  rw [jacksonLaw_singleton_eq_div, tsum_jacksonWeight, jacksonWeight_def, div_eq_mul_inv,
    ENNReal.prod_inv_distrib fun i _ _ _ _ ↦
      Or.inl (zero_lt_one.trans_le (one_le_tsum_nodeWeight α φ i)).ne', ← prod_mul_distrib]
  simp only [div_eq_mul_inv]

/-- If every station sum is finite, the product-form law is a probability measure. -/
theorem isProbabilityMeasure_jacksonLaw {α : Fin J → ℝ≥0} {φ : Fin J → ℕ → ℝ≥0}
    (hfin : ∀ j, ∑' r, nodeWeight α φ j r ≠ ⊤) : IsProbabilityMeasure (jacksonLaw α φ) := by
  have h0 : ∑' m, jacksonWeight α φ m ≠ 0 := by
    rw [tsum_jacksonWeight]
    exact prod_ne_zero_iff.2 fun j _ ↦ (zero_lt_one.trans_le (one_le_tsum_nodeWeight α φ j)).ne'
  have htop : ∑' m, jacksonWeight α φ m ≠ ⊤ := by
    rw [tsum_jacksonWeight]
    exact ENNReal.prod_ne_top fun j _ ↦ hfin j
  constructor
  rw [jacksonLaw_def, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one, div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right, ENNReal.mul_inv_cancel h0 htop]

/-- **Jackson's theorem for open migration processes**, part (b). Let `φ j r ≠ 0` for `r ≥ 1`
at every station with `α j ≠ 0`, and let `α` solve the traffic equations. Then the point masses
of the product-form law are balanced for the rates of the network. If a station sum
`∑_r nodeWeight α φ j r` is infinite, every point mass is `0` and the statement is trivial. -/
theorem isBalanced_jacksonLaw {lam : Fin J → Fin J → ℝ≥0} {μ ν : Fin J → ℝ≥0}
    {φ : Fin J → ℕ → ℝ≥0} {α : Fin J → ℝ≥0} (hφ : ∀ j r, 1 ≤ r → α j ≠ 0 → φ j r ≠ 0)
    (htraffic : ∀ j, α j * (μ j + ∑ k ∈ univ.erase j, lam j k) =
      ν j + ∑ k ∈ univ.erase j, α k * lam k j) :
    IsBalanced (jacksonRate lam μ ν φ) fun n ↦ jacksonLaw α φ {n} := by
  simpa only [jacksonLaw_singleton_eq_div, div_eq_mul_inv,
    mul_comm _ (∑' m, jacksonWeight α φ m)⁻¹] using
    (isBalanced_jacksonWeight hφ htraffic).const_mul (∑' m, jacksonWeight α φ m)⁻¹

end TauCeti.Probability
