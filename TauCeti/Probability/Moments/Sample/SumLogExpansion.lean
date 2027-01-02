/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Analysis.SpecialFunctions.Log.Bounds
import TauCeti.MeasureTheory.Function.LpSeminorm.Tendsto
import TauCeti.Probability.Moments.Sample.Convergence
import TauCeti.Probability.Moments.Tail.Basic

/-!
# Quadratic expansion of sums of logarithms over a sample

Let `x 1, …, x n` be independent with law `P`, and let `W n` be real functions of size `n^{-1/2}`
in `L²(P)`. Assume `√n W n → g` in `L²(P)` and `n ∫ W n dP → c`. On the event that all factors
are nonzero, the logarithm of `∏ i, (1 + W n (x i) / 2) ^ 2` equals the sum of the terms
`2 log (1 + W n / 2)`. The tail bound below shows this event has probability tending to one.
We expand each term as `W n - W n ^ 2 / 4` plus a remainder.

* `∑ i, W n (x i) = n^{-1/2} ∑ i, g (x i) + c + o_P(1)`, by Chebyshev's inequality;
* `∑ i, W n (x i) ^ 2 → ∫ g² dP`, by Markov's inequality and the weak law of large numbers for `g²`;
* the remainders sum to `o(1)`: `n P(|W n| > δ) → 0` for every `δ > 0`, and for `|W n| ≤ δ ≤ 1` the
  remainder is at most `δ W n ^ 2`.

With `1 + W n / 2` the square root of a likelihood ratio, this is the analytic part of Le Cam's
theorem that experiments differentiable in quadratic mean are locally asymptotically normal. The
factor `1 / 2` and the square are the normalization of that application.

## Main results

* `MeasureTheory.MemLp.tendstoInProbability_sum_two_mul_log_one_add_sub`: the expansion.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, proof of
  Theorem 7.2, pp. 94–95.
* B. Braams, `lean-CKSD` (<https://github.com/bjbraams/lean-CKSD>),
  `CKSD/Asymptotics/LAN/LeCam.lean`, a formalization for positive densities, whose
  decomposition into linear part, quadratic part and Taylor remainder is followed here.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

open TauCeti

namespace MeasureTheory.MemLp

variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
  {W : ℕ → X → ℝ} {g : X → ℝ}

/-- The Taylor remainders of `2 log (1 + W n / 2)` sum to `o(1)` in probability. -/
private theorem tendstoInProbability_sum_remainder (hg : MemLp g 2 P)
    (hlim : Tendsto (fun n : ℕ ↦ eLpNorm ((fun x ↦ √n * W n x) - g) 2 P) atTop (𝓝 0)) :
    TendstoInProbability (fun n ↦ Measure.pi fun _ : Fin n ↦ P)
      (fun (n : ℕ) x ↦ ∑ i, (2 * Real.log (1 + W n (x i) / 2) - W n (x i) + W n (x i) ^ 2 / 4))
      atTop (0 : ℝ) := by
  refine tendstoInProbability_iff_dist.2 fun ε hε ↦ ?_
  set K := ∫ x, g x ^ 2 ∂P
  have hK : 0 ≤ K := integral_nonneg fun x ↦ sq_nonneg _
  -- a truncation level at which the remainders are at most `ε / 2` once `∑ W ^ 2 ≤ K + 1`
  set δ := min 1 (ε / (2 * (K + 1)))
  have hδ : 0 < δ := by positivity
  have hδK : δ * (K + 1) < ε := by
    have h : δ * (K + 1) ≤ ε / (2 * (K + 1)) * (K + 1) := by gcongr; exact min_le_right _ _
    have h' : ε / (2 * (K + 1)) * (K + 1) = ε / 2 := by field_simp
    linarith
  have hb := (tendsto_mul_measure_lt_abs hg hlim hδ).add
    (tendstoInProbability_iff_dist.1 (tendstoInProbability_sum_sq hg hlim) 1 one_pos)
  rw [add_zero] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (.of_forall fun _ ↦ zero_le) ?_
  have ha : ∀ᶠ n : ℕ in atTop, √(n : ℝ) ≠ 0 :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ne_atTop 0)
  filter_upwards [hg.eventually_memLp_of_tendsto_eLpNorm_smul_sub
    (W := W) (a := fun n : ℕ ↦ √n) two_ne_zero ha hlim] with n hW
  have hunion : (Measure.pi fun _ : Fin n ↦ P) (⋃ i, {x | δ < |W n (x i)|}) ≤
      n * P {x | δ < |W n x|} := by
    refine (measure_iUnion_fintype_le _ _).trans_eq ?_
    have h (i : Fin n) : (Measure.pi fun _ : Fin n ↦ P) {x | δ < |W n (x i)|} =
        P {x | δ < |W n x|} :=
      (measurePreserving_eval (fun _ : Fin n ↦ P) i).measure_preimage
        (nullMeasurableSet_lt aemeasurable_const hW.aestronglyMeasurable.norm.aemeasurable)
    simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine (measure_mono fun x hx ↦ ?_).trans
    ((measure_union_le _ _).trans (by gcongr))
  by_contra hcon
  simp only [mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists, not_lt, not_le,
    Real.dist_eq] at hcon
  rw [mem_ofPred_eq, Real.dist_eq, sub_zero] at hx
  have h1 : ∑ i, W n (x i) ^ 2 ≤ K + 1 := by linarith [(abs_lt.1 hcon.2).2]
  have h2 : ε ≤ δ * ∑ i, W n (x i) ^ 2 := by
    refine hx.trans ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      Real.abs_two_mul_log_one_add_div_two_sub_le (min_le_left _ _) (hcon.1 i)
  nlinarith

/-- **Quadratic expansion of a sum of logarithms.** Let `x` be a sample of size `n` from `P`, let
`g ∈ L²(P)`, and let `W n` satisfy `√n W n → g` in `L²(P)` and `n ∫ W n dP → c`. Then, in
probability,
`∑ i, 2 log (1 + W n (x i) / 2) - n^{-1/2} ∑ i, g (x i) → c - (∫ g² dP) / 4`.

The two limits force `∫ g dP = 0`. Conversely, `√n W n → g` and `∫ g dP = 0` give only
`∫ W n dP = o(n^{-1/2})`, so the limit of the means is a separate hypothesis. The
logarithm is Mathlib's, with `log 0 = 0` and `log x = log |x|`; nothing is assumed about the sign
of `1 + W n / 2`, because the probability that some `|W n (x i)|` exceeds a fixed level tends to
`0`. -/
theorem tendstoInProbability_sum_two_mul_log_one_add_sub {c : ℝ} (hg : MemLp g 2 P)
    (hlim : Tendsto (fun n : ℕ ↦ eLpNorm ((fun x ↦ √n * W n x) - g) 2 P) atTop (𝓝 0))
    (hmean : Tendsto (fun n : ℕ ↦ n * ∫ x, W n x ∂P) atTop (𝓝 c)) :
    TendstoInProbability (fun n ↦ Measure.pi fun _ : Fin n ↦ P)
      (fun (n : ℕ) x ↦ ∑ i, 2 * Real.log (1 + W n (x i) / 2) - (√n)⁻¹ * ∑ i, g (x i)) atTop
      (c - (∫ x, g x ^ 2 ∂P) / 4) := by
  have h := (((hg.integrable one_le_two).tendstoInProbability_sum_sub hlim hmean).add
    ((tendstoInProbability_sum_sq hg hlim).const_smul (-(4 : ℝ)⁻¹))).add
      (tendstoInProbability_sum_remainder hg hlim)
  have hc : c + -(4 : ℝ)⁻¹ • (∫ x, g x ^ 2 ∂P) + 0 = c - (∫ x, g x ^ 2 ∂P) / 4 := by
    rw [smul_eq_mul]; ring
  rw [hc] at h
  refine h.of_dist_le (.of_forall fun n ↦ .of_forall fun x ↦ le_of_eq ?_)
  congr 1
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, smul_eq_mul]
  ring

end MeasureTheory.MemLp
