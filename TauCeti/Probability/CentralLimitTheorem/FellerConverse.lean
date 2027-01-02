/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Analysis.SpecialFunctions.Complex.Log.SumNearOne
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.TruncatedMoment
import TauCeti.Probability.CentralLimitTheorem.Lindeberg

/-!
# Feller's converse to Lindeberg's theorem

Let `X n i`, for `n : ℕ` and `i : ι n` with `ι n` finite, be real random variables, the `n`th row
living on a probability space `(Ω n, P n)`. Suppose that each row is independent, that each `X n i`
is centred and square integrable, that the row variances `∑ i, Var[X n i; P n]` converge to
`v : ℝ≥0`, and that `max_i Var[X n i; P n] → 0`. If the row sums `∑ i, X n i` converge in
distribution to `gaussianReal 0 v`, then the Lindeberg condition holds: for every `ε > 0`,
`∑ i, E[X n i ^ 2; ε < |X n i|] → 0`. Together with Lindeberg's theorem
(`ProbabilityTheory.HasLaw.tendstoInDistribution_sum_of_lindeberg`), the Lindeberg condition is
equivalent to convergence in distribution to `gaussianReal 0 v` for such arrays.

## Main results

* `ProbabilityTheory.HasLaw.tendstoInDistribution_sum_iff_lindeberg`: for arrays with
  `max_i Var[X n i; P n] → 0`, the row sums converge to the Gaussian law iff the Lindeberg condition
  holds.
* `ProbabilityTheory.HasLaw.lindeberg_of_tendstoInDistribution`: Feller's converse, with the
  truncated second moments written as integrals over `{ε < |X n i|}`.

## Implementation notes

Write `φᵢ` for the characteristic functions of the variables of one row at a fixed `t`. The bound
`‖φᵢ - 1‖ ≤ (3 / 2) t² Var[X n i]` and the vanishing maximum variance give `‖φᵢ - 1‖ ≤ 1 / 2`
uniformly in `i` for all sufficiently large rows. In this range,
`|log ‖φᵢ‖ + (1 - Re φᵢ)| ≤ ‖φᵢ - 1‖²`, so the convergence
`∏ᵢ ‖φᵢ‖ → exp (-t² v / 2)` gives `∑ᵢ (1 - Re φᵢ) → t² v / 2`. The elementary bound
`x² 1{ε ≤ |x|} ≤ t² x² / 2 - (1 - cos (t x))`, for `t² = 2 + 4 / ε²`, then bounds the Lindeberg sum
by a sequence with limit `0`.

The proof is adapted from B. Braams, `lean-CKMA`
(<https://github.com/bjbraams/lean-CKMA>, `CKMA/Probability/LimitTheorems/LindebergFeller.lean`).

## References

* W. Feller, Über den zentralen Grenzwertsatz der Wahrscheinlichkeitsrechnung,
  *Mathematische Zeitschrift* 40 (1935), 521–559.
* P. Billingsley, *Probability and Measure*, 3rd ed., Wiley, 1995, Section 27.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021, Theorem 6.13, p. 135.
* V. V. Petrov, *Sums of Independent Random Variables*, Springer, 1975, Theorem IV.22, p. 99.

## Tags

central limit theorem, Lindeberg condition, Feller condition, triangular array
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

variable {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)]
  {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {Y : Ω' → ℝ}
  {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {X : ∀ n, ι n → Ω n → ℝ} {v : ℝ≥0}

/-- **The Lindeberg–Feller theorem.** Let `X n i`, `i : ι n`, be a triangular array of real random
variables, the `n`th row on its own probability space `(Ω n, P n)`. Suppose the rows are
independent, centred and square integrable, with row variances converging to `v : ℝ≥0` and with
`max_i Var[X n i] → 0`. Then the row sums converge in distribution to a random variable with law
`gaussianReal 0 v` iff the Lindeberg condition `∑ i, E[X n i ^ 2; ε ≤ |X n i|] → 0` holds for every
`ε > 0`. -/
theorem ProbabilityTheory.HasLaw.tendstoInDistribution_sum_iff_lindeberg
    (hY : HasLaw Y (gaussianReal 0 v) P')
    (hindep : ∀ n, iIndepFun (X n) (P n)) (hL2 : ∀ n i, MemLp (X n i) 2 (P n))
    (h0 : ∀ n i, (P n)[X n i] = 0)
    (hvar : Tendsto (fun n ↦ ∑ i, Var[X n i; P n]) atTop (𝓝 (v : ℝ)))
    (hmax : Tendsto (fun n ↦ ⨆ i, Var[X n i; P n]) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω ↦ ∑ i, X n i ω) atTop Y P P' ↔
      ∀ ε > 0, Tendsto
        (fun n ↦ ∑ i, (P n)[{ω | ε ≤ |X n i ω|}.indicator (fun ω ↦ X n i ω ^ 2)]) atTop (𝓝 0) := by
  refine ⟨fun h ε hε ↦ ?_, hY.tendstoInDistribution_sum_of_lindeberg hindep hL2 h0 hvar⟩
  have hm n i : AEMeasurable (X n i) (P n) := (hL2 n i).aestronglyMeasurable.aemeasurable
  have hσ n i : Var[X n i; P n] = ∫ ω, X n i ω ^ 2 ∂P n :=
    variance_of_integral_eq_zero (hm n i) (h0 n i)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t ^ 2 = 2 + 4 / ε ^ 2 := ⟨_, Real.sq_sqrt (by positivity)⟩
  have hle n i : ‖charFun ((P n).map (X n i)) t - 1‖ ≤ 3 / 2 * t ^ 2 * Var[X n i; P n] :=
    hσ n i ▸ (hL2 n i).norm_charFun_sub_one_le (h0 n i) t
  -- the real parts of `1 - φ` have row sums with limit `t ^ 2 / 2 * v`
  have hre : Tendsto (fun n ↦ ∑ i, (1 - (charFun ((P n).map (X n i)) t).re)) atTop
      (𝓝 (t ^ 2 / 2 * v)) := by
    refine Tendsto.sum_one_sub_re_of_prod (M := 3 / 2 * t ^ 2 * (v + 1))
      ?_ ?_ (fun δ hδ ↦ ?_)
    · have hchar := h.tendsto_charFun t
      simp only [(hindep _).charFun_map_fun_sum_eq_prod (hm _), Finset.prod_apply, hY.map_eq,
        charFun_gaussianReal] at hchar
      rw [← Real.norm_of_nonneg (Real.exp_pos _).le, ← Complex.norm_real]
      convert hchar.norm using 3
      push_cast
      ring_nf
    · filter_upwards [hvar.eventually_le_const (lt_add_one (v : ℝ))] with n hn
      refine (Finset.sum_le_sum fun i _ ↦ hle n i).trans ?_
      rw [← Finset.mul_sum]
      gcongr
    · have hlim := hmax.const_mul (3 / 2 * t ^ 2)
      rw [mul_zero] at hlim
      filter_upwards [hlim.eventually_le_const hδ] with n hn i
      refine (hle n i).trans (le_trans ?_ hn)
      gcongr
      exact le_ciSup (f := fun i ↦ Var[X n i; P n]) (Set.finite_range _).bddAbove i
  have hlim := (hvar.const_mul (t ^ 2 / 2)).sub hre
  rw [sub_self] at hlim
  refine squeeze_zero (fun n ↦ Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦
    Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _) (fun n ↦ ?_) hlim
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [hσ]
  exact (hL2 n i).integral_indicator_sq_le_sub_one_sub_re_charFun hε ht.ge

/-- **Feller's converse to Lindeberg's theorem.** Let the rows of the triangular array `X n i`,
`i : ι n`, be independent, centred and square integrable, with `∑ i, Var[X n i] → v` and
`max_i Var[X n i] → 0`. If the row sums converge in distribution to a random variable with law
`gaussianReal 0 v`, then `∑ i, E[X n i ^ 2; ε < |X n i|] → 0` for every `ε > 0`. -/
theorem ProbabilityTheory.HasLaw.lindeberg_of_tendstoInDistribution
    (hY : HasLaw Y (gaussianReal 0 v) P')
    (hindep : ∀ n, iIndepFun (X n) (P n)) (hL2 : ∀ n i, MemLp (X n i) 2 (P n))
    (h0 : ∀ n i, (P n)[X n i] = 0)
    (hvar : Tendsto (fun n ↦ ∑ i, Var[X n i; P n]) atTop (𝓝 (v : ℝ)))
    (hmax : Tendsto (fun n ↦ ⨆ i, Var[X n i; P n]) atTop (𝓝 0))
    (h : TendstoInDistribution (fun n ω ↦ ∑ i, X n i ω) atTop Y P P') {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ ∑ i, ∫ ω in {ω | ε < |X n i ω|}, X n i ω ^ 2 ∂P n) atTop (𝓝 0) := by
  refine squeeze_zero (fun n ↦ Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ sq_nonneg _)
    (fun n ↦ Finset.sum_le_sum fun i _ ↦ ?_)
    ((hY.tendstoInDistribution_sum_iff_lindeberg hindep hL2 h0 hvar hmax).1 h ε hε)
  have hm : AEMeasurable (X n i) (P n) := (hL2 n i).aestronglyMeasurable.aemeasurable
  rw [integral_indicator₀ (nullMeasurableSet_le aemeasurable_const (by fun_prop))]
  exact setIntegral_mono_set (hL2 n i).integrable_sq.integrableOn
    (ae_of_all _ fun ω ↦ sq_nonneg _) (ae_of_all _ fun _ hω ↦ le_of_lt hω)
