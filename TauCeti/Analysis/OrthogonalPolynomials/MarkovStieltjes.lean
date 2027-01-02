/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.GaussQuadrature
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Algebra.Polynomial.StepInterpolation

/-!
# The Markov–Stieltjes inequalities

Let `μ` be an orthogonality measure with zeros `x_0 < ⋯ < x_{n-1}` of the monic orthogonal
polynomial `p_n` and Christoffel numbers `w_i`. For every node `x_j`, the inequalities give
`Σ_{i<j} w_i ≤ μ((-∞, x_j))` and `μ((-∞, x_j]) ≤ Σ_{i≤j} w_i`. No bounded support is needed.

## Main results

* `TauCeti.OrthogonalPolynomials.markov_stieltjes`: the Markov–Stieltjes inequalities.
* `TauCeti.OrthogonalPolynomials.christoffelNumber_le_measureReal`: a Christoffel number is at most
  the mass of the interval between the neighbouring zeros.

## Implementation notes

For the inequalities, the polynomials of degree at most `2n - 2` that interpolate the indicators
of `(-∞, x_j)` and `(-∞, x_j]` at the nodes and lie below, respectively above, them on all of `ℝ`
(`Polynomial.exists_step_minorant`, `Polynomial.exists_step_majorant`) are integrated exactly by
the Gauss rule.

The argument follows B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>),
`DLMF/OrthogonalPolynomials/QuadratureAndKernels.lean` (`markov_stieltjes_inequalities`).

## References

* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, Cambridge University Press, 1999,
  Theorem 5.4.4, p. 254.
-/

public section

open MeasureTheory Polynomial Finset

namespace TauCeti.OrthogonalPolynomials

variable {μ : Measure ℝ}

/-- **The Markov–Stieltjes inequalities** (Andrews–Askey–Roy, Theorem 5.4.4). For an
orthogonality measure `μ`, the zeros `x_i` of `monic μ n` and the Christoffel numbers `w_i`,
`Σ_{i<j} w_i ≤ μ((-∞, x_j))` and `μ((-∞, x_j]) ≤ Σ_{i≤j} w_i` for every node `x_j`. -/
theorem markov_stieltjes (hμ : IsOrthogonalityMeasure μ) (n : ℕ) (j : Fin n) :
    ∑ i ∈ univ.filter (· < j), christoffelNumber μ n i ≤ μ.real (Set.Iio (zeros μ n j)) ∧
      μ.real (Set.Iic (zeros μ n j)) ≤ ∑ i ∈ univ.filter (· ≤ j), christoffelNumber μ n i := by
  have := hμ.isFiniteMeasure
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero j.pos.ne'
  have hx := hμ.zeros_strictMono (m + 1)
  obtain ⟨p, hpdeg, hpv, hp⟩ := exists_step_minorant hx j
  obtain ⟨q, hqdeg, hqv, hq⟩ := exists_step_majorant hx j
  constructor
  · rw [← hμ.integral_eq_sum_filter_christoffelNumber (by omega) _ hpv,
      ← integral_indicator_one measurableSet_Iio]
    refine integral_mono (hμ.integrable_eval p) ((integrable_const 1).indicator measurableSet_Iio)
      fun t => ?_
    simpa only [Set.indicator_apply, Set.mem_Iio, Pi.one_apply] using hp t
  · rw [← hμ.integral_eq_sum_filter_christoffelNumber (by omega) _ hqv,
      ← integral_indicator_one measurableSet_Iic]
    refine integral_mono ((integrable_const 1).indicator measurableSet_Iic) (hμ.integrable_eval q)
      fun t => ?_
    simpa only [Set.indicator_apply, Set.mem_Iic, Pi.one_apply] using hq t

/-- The Christoffel numbers up to `x_j` add up to at most the mass to the left of the next zero. -/
private theorem sum_filter_le_christoffelNumber_le (hμ : IsOrthogonalityMeasure μ) (n : ℕ)
    (j : Fin n) :
    ∑ i ∈ univ.filter (· ≤ j), christoffelNumber μ n i ≤ μ.real {x | ∀ i > j, x < zeros μ n i} := by
  by_cases hj : (j : ℕ) + 1 < n
  · -- The next zero `x_{j+1}` exists.
    have hk : ∀ i : Fin n, i > j ↔ ⟨j + 1, hj⟩ ≤ i := fun i ↦ Nat.succ_le_iff.symm
    have hset : {x | ∀ i > j, x < zeros μ n i} = Set.Iio (zeros μ n ⟨j + 1, hj⟩) :=
      Set.ext fun x ↦ ⟨fun h ↦ h _ ((hk _).2 le_rfl),
        fun h i hi ↦ h.trans_le ((hμ.zeros_strictMono n).monotone ((hk i).1 hi))⟩
    have hs : univ.filter (· ≤ j) = univ.filter (· < (⟨j + 1, hj⟩ : Fin n)) :=
      filter_congr fun i _ ↦ Nat.lt_succ_iff.symm
    rw [hset, hs]
    exact (markov_stieltjes hμ n _).1
  · -- `x_j` is the last zero.
    have hi (i : Fin n) : i ≤ j := Fin.le_def.2 (by omega)
    have hset : {x | ∀ i > j, x < zeros μ n i} = Set.univ :=
      Set.eq_univ_of_forall fun x i h ↦ absurd h (hi i).not_gt
    rw [hset, filter_true_of_mem fun i _ ↦ hi i, sum_christoffelNumber hμ j.pos]

/-- The Christoffel numbers before `x_j` add up to at least the mass up to the previous zero. -/
private theorem measureReal_le_sum_filter_lt_christoffelNumber (hμ : IsOrthogonalityMeasure μ)
    (n : ℕ) (j : Fin n) :
    μ.real {x | ∃ i < j, x ≤ zeros μ n i} ≤ ∑ i ∈ univ.filter (· < j), christoffelNumber μ n i := by
  by_cases hj : (j : ℕ) = 0
  · -- `x_j` is the first zero.
    have hset : {x | ∃ i < j, x ≤ zeros μ n i} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x ⟨i, hi, _⟩ ↦ by
        rw [Fin.lt_def] at hi
        omega
    rw [hset, measureReal_empty]
    exact sum_nonneg fun i _ ↦ (hμ.christoffelNumber_pos n i).le
  · -- The previous zero `x_{j-1}` exists.
    have hk : ∀ i : Fin n, i < j ↔ i ≤ ⟨j - 1, by omega⟩ := fun i ↦ by
      simp only [Fin.lt_def, Fin.le_def]
      omega
    have hset : {x | ∃ i < j, x ≤ zeros μ n i} = Set.Iic (zeros μ n ⟨j - 1, by omega⟩) :=
      Set.ext fun x ↦ ⟨fun ⟨i, hi, hx⟩ ↦ hx.trans ((hμ.zeros_strictMono n).monotone ((hk i).1 hi)),
        fun h ↦ ⟨_, (hk _).2 le_rfl, h⟩⟩
    rw [hset, filter_congr fun i _ ↦ hk i]
    exact (markov_stieltjes hμ n _).2

/-- **A Christoffel number is at most the mass between the neighbouring zeros**: for an
orthogonality measure `μ`, `w_j ≤ μ((x_{j-1}, x_{j+1}))`, where `x_{-1} = -∞` and `x_n = ∞`. -/
theorem christoffelNumber_le_measureReal (hμ : IsOrthogonalityMeasure μ) (n : ℕ) (j : Fin n) :
    christoffelNumber μ n j ≤
      μ.real {x | (∀ i < j, zeros μ n i < x) ∧ ∀ i > j, x < zeros μ n i} := by
  have := hμ.isFiniteMeasure
  have hsum : ∑ i ∈ univ.filter (· ≤ j), christoffelNumber μ n i =
      christoffelNumber μ n j + ∑ i ∈ univ.filter (· < j), christoffelNumber μ n i := by
    rw [← sum_insert (by simp)]
    congr 1
    ext i; simp [le_iff_eq_or_lt]
  have hdiff : {x | (∀ i < j, zeros μ n i < x) ∧ ∀ i > j, x < zeros μ n i} =
      {x | ∀ i > j, x < zeros μ n i} \ {x | ∃ i < j, x ≤ zeros μ n i} := by
    ext x; simp [and_comm]
  have hsub : {x | ∃ i < j, x ≤ zeros μ n i} ⊆ {x | ∀ i > j, x < zeros μ n i} :=
    fun x ⟨i, hi, hx⟩ k hk ↦ hx.trans_lt (hμ.zeros_strictMono n (hi.trans hk))
  have hmeas : MeasurableSet {x | ∃ i < j, x ≤ zeros μ n i} := by measurability
  rw [hdiff, measureReal_sdiff hsub hmeas]
  linarith [sum_filter_le_christoffelNumber_le hμ n j,
    measureReal_le_sum_filter_lt_christoffelNumber hμ n j]

end TauCeti.OrthogonalPolynomials
