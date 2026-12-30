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
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.Truncation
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
* `TauCeti.lindeberg_of_tendstoInDistribution`: Feller's converse, with the truncated second moments
  written as integrals over `{ε < |X n i|}`.

## Implementation notes

Write `φᵢ` for the characteristic functions of the variables of one row at a fixed `t`. Since
`‖φᵢ - 1‖ ≤ (3 / 2) t² Var[X n i]` and `|log ‖φᵢ‖ + (1 - Re φᵢ)| ≤ ‖φᵢ - 1‖²`, the convergence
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

namespace TauCeti

/-- If the factors `φ n i` tend to `1` uniformly in `i` and `∑ i, ‖φ n i - 1‖` is bounded, then
`∏ i, φ n i → exp (-c)` implies `∑ i, (1 - Re (φ n i)) → c`. -/
private theorem tendsto_sum_one_sub_re_of_tendsto_prod {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {φ : ∀ n, ι n → ℂ} {M c : ℝ} (hM : ∀ᶠ n in atTop, ∑ i, ‖φ n i - 1‖ ≤ M)
    (hsup : ∀ δ > 0, ∀ᶠ n in atTop, ∀ i, ‖φ n i - 1‖ ≤ δ)
    (hprod : Tendsto (fun n ↦ ∏ i, φ n i) atTop (𝓝 (Real.exp (-c) : ℂ))) :
    Tendsto (fun n ↦ ∑ i, (1 - (φ n i).re)) atTop (𝓝 c) := by
  -- `log ‖z‖ = Re (log z)` differs from `Re z - 1` by at most `‖z - 1‖ ^ 2`
  have hlog {z : ℂ} (hz : ‖z - 1‖ ≤ 1 / 2) : |Real.log ‖z‖ + (1 - z.re)| ≤ ‖z - 1‖ ^ 2 := by
    have h := Complex.norm_log_one_add_sub_self_le (hz.trans_lt one_half_lt_one)
    rw [add_sub_cancel] at h
    calc |Real.log ‖z‖ + (1 - z.re)| = |(Complex.log z - (z - 1)).re| := by
          rw [Complex.sub_re, Complex.log_re, Complex.sub_re, Complex.one_re]
          ring_nf
      _ ≤ ‖z - 1‖ ^ 2 * (1 - ‖z - 1‖)⁻¹ / 2 := (Complex.abs_re_le_norm _).trans h
      _ ≤ ‖z - 1‖ ^ 2 * 2 / 2 := by
          gcongr
          exact inv_le_of_inv_le₀ two_pos (by linarith)
      _ = ‖z - 1‖ ^ 2 := by ring
  have hdiff : Tendsto (fun n ↦ ∑ i, (Real.log ‖φ n i‖ + (1 - (φ n i).re))) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun η hη ↦ ?_
    have hδ : 0 < min (1 / 2) (η / (|M| + 1)) := by positivity
    filter_upwards [hM, hsup _ hδ] with n hMn hn
    rw [Real.dist_0_eq_abs]
    calc |∑ i, (Real.log ‖φ n i‖ + (1 - (φ n i).re))|
        ≤ ∑ i, η / (|M| + 1) * ‖φ n i - 1‖ := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          refine (hlog ((hn i).trans (min_le_left _ _))).trans ?_
          rw [sq]
          gcongr
          exact (hn i).trans (min_le_right _ _)
      _ ≤ η / (|M| + 1) * |M| := by
          rw [← Finset.mul_sum]
          gcongr
          exact hMn.trans (le_abs_self M)
      _ < η := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          linarith
  have hnorm := hprod.norm
  rw [Complex.norm_real, Real.norm_eq_abs, Real.abs_exp] at hnorm
  have hlim := hdiff.sub (hnorm.log (Real.exp_pos _).ne')
  rw [Real.log_exp, zero_sub, neg_neg] at hlim
  refine hlim.congr' ?_
  filter_upwards [hsup (1 / 2) one_half_pos] with n hn
  have hne i : ‖φ n i‖ ≠ 0 := fun h0 ↦ by
    have := hn i
    rw [norm_eq_zero.1 h0, zero_sub, norm_neg, norm_one] at this
    linarith
  rw [norm_prod, Real.log_prod fun i _ ↦ hne i, Finset.sum_add_distrib, add_sub_cancel_left]

section Variable

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}

/-- The characteristic function of a centred square-integrable variable is within
`(3 / 2) t² E[X²]` of `1`. -/
private theorem norm_charFun_sub_one_le (hX : MemLp X 2 P) (h0 : P[X] = 0) (t : ℝ) :
    ‖charFun (P.map X) t - 1‖ ≤ 3 / 2 * t ^ 2 * ∫ ω, X ω ^ 2 ∂P := by
  have h := hX.norm_charFun_sub_one_sub_le h0 t le_rfl
  simp only [abs_nonneg, Set.ofPred_true, Set.indicator_univ, mul_zero, zero_div, zero_mul,
    zero_add] at h
  have hq : ‖(t : ℂ) ^ 2 * ((∫ ω, X ω ^ 2 ∂P : ℝ) : ℂ) / 2‖ = t ^ 2 * (∫ ω, X ω ^ 2 ∂P) / 2 := by
    have : 0 ≤ ∫ ω, X ω ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have htri := norm_add_le
    (charFun (P.map X) t - (1 - (t : ℂ) ^ 2 * ((∫ ω, X ω ^ 2 ∂P : ℝ) : ℂ) / 2))
    (-((t : ℂ) ^ 2 * ((∫ ω, X ω ^ 2 ∂P : ℝ) : ℂ) / 2))
  rw [norm_neg, hq] at htri
  calc _ = _ := by congr 1; ring
    _ ≤ _ := htri
    _ ≤ _ := by linarith

/-- For `t² = 2 + 4 / ε²`, the truncated second moment `E[X²; ε ≤ |X|]` is at most
`t² / 2 * E[X²] - (1 - Re φ(t))`, where `φ` is the characteristic function of `X`. -/
private theorem integral_indicator_sq_le (hX : MemLp X 2 P) {ε t : ℝ} (hε : 0 < ε)
    (ht : t ^ 2 = 2 + 4 / ε ^ 2) :
    ∫ ω, {ω | ε ≤ |X ω|}.indicator (fun ω ↦ X ω ^ 2) ω ∂P ≤
      t ^ 2 / 2 * ∫ ω, X ω ^ 2 ∂P - (1 - (charFun (P.map X) t).re) := by
  have hm : AEMeasurable X P := hX.aestronglyMeasurable.aemeasurable
  have hcos : Integrable (fun ω ↦ Real.cos (t * X ω)) P :=
    (integrable_cos_mul (μ := P.map X) t).comp_aemeasurable hm
  have hre : (charFun (P.map X) t).re = ∫ ω, Real.cos (t * X ω) ∂P := by
    rw [← integral_cos_mul_eq_re_charFun, integral_map hm (by fun_prop)]
  have hone : ∫ ω, (1 - Real.cos (t * X ω)) ∂P = 1 - ∫ ω, Real.cos (t * X ω) ∂P := by
    rw [integral_sub (integrable_const 1) hcos, integral_const, probReal_univ, one_smul]
  have hsq := hX.integrable_sq.const_mul (t ^ 2 / 2)
  have hcos' : Integrable (fun ω ↦ 1 - Real.cos (t * X ω)) P := (integrable_const 1).sub hcos
  rw [hre, ← hone, ← integral_const_mul, ← integral_sub hsq hcos']
  refine integral_mono (hX.integrable_indicator_sq ε) (hsq.sub hcos') fun ω ↦ ?_
  by_cases hω : ε ≤ |X ω|
  · rw [Set.indicator_of_mem (s := {ω | ε ≤ |X ω|}) hω]
    have hsqle : ε ^ 2 ≤ X ω ^ 2 := by
      rw [← sq_abs (X ω)]
      gcongr
    have h2 : 2 ≤ 2 / ε ^ 2 * X ω ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    have := Real.neg_one_le_cos (t * X ω)
    have hsplit : t ^ 2 / 2 * X ω ^ 2 = X ω ^ 2 + 2 / ε ^ 2 * X ω ^ 2 := by rw [ht]; ring
    linarith
  · rw [Set.indicator_of_notMem (s := {ω | ε ≤ |X ω|}) hω]
    have := Real.one_sub_sq_div_two_le_cos (x := t * X ω)
    linarith [mul_pow t (X ω) 2]

end Variable

end TauCeti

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
    hσ n i ▸ TauCeti.norm_charFun_sub_one_le (hL2 n i) (h0 n i) t
  -- the real parts of `1 - φ` have row sums with limit `t ^ 2 / 2 * v`
  have hre : Tendsto (fun n ↦ ∑ i, (1 - (charFun ((P n).map (X n i)) t).re)) atTop
      (𝓝 (t ^ 2 / 2 * v)) := by
    refine TauCeti.tendsto_sum_one_sub_re_of_tendsto_prod (M := 3 / 2 * t ^ 2 * (v + 1))
      ?_ (fun δ hδ ↦ ?_) ?_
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
    · have hchar := h.tendsto_charFun t
      simp only [(hindep _).charFun_map_fun_sum_eq_prod (hm _), Finset.prod_apply, hY.map_eq,
        charFun_gaussianReal] at hchar
      convert hchar using 2
      push_cast
      ring_nf
  have hlim := (hvar.const_mul (t ^ 2 / 2)).sub hre
  rw [sub_self] at hlim
  refine squeeze_zero (fun n ↦ Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦
    Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _) (fun n ↦ ?_) hlim
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [hσ]
  exact TauCeti.integral_indicator_sq_le (hL2 n i) hε ht

/-- **Feller's converse to Lindeberg's theorem.** Let the rows of the triangular array `X n i`,
`i : ι n`, be independent, centred and square integrable, with `∑ i, Var[X n i] → v` and
`max_i Var[X n i] → 0`. If the row sums converge in distribution to a random variable with law
`gaussianReal 0 v`, then `∑ i, E[X n i ^ 2; ε < |X n i|] → 0` for every `ε > 0`. -/
theorem TauCeti.lindeberg_of_tendstoInDistribution (hY : HasLaw Y (gaussianReal 0 v) P')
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
