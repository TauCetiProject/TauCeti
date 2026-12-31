/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ValueDistribution.Disc.Counting

/-!
# Pole counting for the logarithmic derivative

Let `f` be analytic on `closedBall 0 r` and suppose `f'` is nonvanishing at every zero of `f` in
`ball 0 r`. Then every zero of `f` in the open ball is simple, the logarithmic derivative
`logDeriv f = f' / f` and the reciprocal `1 / f` have simple poles at exactly those zeros, their
pole divisors on `ball 0 r` have the same negative part, and

* `discCounting (logDeriv f) r = discCounting (fun z => (f z)⁻¹) r`.

Independently, if `f` is analytic on a set `s` and `f'` is nonvanishing on `s`, then the
reciprocal logarithmic derivative `f / f'` is analytic on `s`. In particular, if `f` is analytic
on `ball 0 r` and `f'` is nonvanishing throughout `ball 0 r`, then
`discCounting (fun z => f z / deriv f z) r = 0`.

The results are stated for an arbitrary `f`, so they apply in particular to a normalized
roots-of-unity covering whose derivative is nonvanishing on the relevant disc.

## Main results

* `AnalyticOnNhd.negPart_divisor_logDeriv_eq_negPart_divisor_inv`
* `AnalyticOnNhd.discCounting_logDeriv_eq_discCounting_inv`
* `AnalyticOnNhd.div_deriv`
* `AnalyticOnNhd.discCounting_div_deriv_eq_zero`

## References

* F. Calegari, V. Dimitrov and Y. Tang, *The unbounded denominators conjecture*, J. Amer. Math.
  Soc. 38 (2025), p. 683, equation (6.2.13).
-/

public noncomputable section

open Complex Filter Metric Set Topology
open scoped Topology

open TauCeti

namespace AnalyticOnNhd

/-- If `f` is analytic on `ball 0 r` and `f'` is nonvanishing at every zero of `f` in `ball 0 r`,
then the pole divisors of `logDeriv f` and `f⁻¹` on `ball 0 r` have the same negative part. -/
theorem negPart_divisor_logDeriv_eq_negPart_divisor_inv {f : ℂ → ℂ} {r : ℝ}
    (hf : AnalyticOnNhd ℂ f (ball 0 r))
    (hf' : ∀ z ∈ ball 0 r, f z = 0 → deriv f z ≠ 0) :
    (MeromorphicOn.divisor (logDeriv f) (ball 0 r))⁻ =
      (MeromorphicOn.divisor (fun z : ℂ => (f z)⁻¹) (ball 0 r))⁻ := by
  have hf_m : MeromorphicOn f (ball 0 r) := hf.meromorphicOn
  have hlog_m : MeromorphicOn (logDeriv f) (ball 0 r) := hf_m.logDeriv
  have hinv_m : MeromorphicOn (fun z : ℂ => (f z)⁻¹) (ball 0 r) := by
    simpa only [Pi.inv_def] using hf_m.inv
  ext z
  by_cases hz : z ∈ ball 0 r
  · by_cases h0 : f z = 0
    · have horder : meromorphicOrderAt (logDeriv f) z =
          meromorphicOrderAt (fun w : ℂ => (f w)⁻¹) z := by
        have hlog_eq : logDeriv f = deriv f * f⁻¹ := by
          funext w
          rw [logDeriv_apply, Pi.mul_apply, Pi.inv_apply, div_eq_mul_inv]
        rw [hlog_eq, meromorphicOrderAt_mul_of_ne_zero (hf z hz).deriv (hf' z hz h0),
          Pi.inv_def f]
      rw [Function.locallyFinsuppWithin.negPart_apply,
        Function.locallyFinsuppWithin.negPart_apply,
        hlog_m.divisor_apply hz, hinv_m.divisor_apply hz, horder]
    · have hlog_ana : AnalyticAt ℂ (logDeriv f) z := by
        simpa [logDeriv] using (hf z hz).deriv.div (hf z hz) h0
      have hlog0 : (MeromorphicOn.divisor (logDeriv f) (ball 0 r))⁻ z = 0 :=
        (hlog_m.negPart_divisor_apply_eq_zero_iff hz).2 hlog_ana.meromorphicOrderAt_nonneg
      have hinv0 : (MeromorphicOn.divisor (fun z : ℂ => (f z)⁻¹) (ball 0 r))⁻ z = 0 := by
        rw [← Pi.inv_def f]
        exact (hf_m.inv.negPart_divisor_apply_eq_zero_iff hz).2
          ((hf z hz).inv h0).meromorphicOrderAt_nonneg
      rw [hlog0, hinv0]
  · rw [Function.locallyFinsuppWithin.negPart_apply,
      Function.locallyFinsuppWithin.negPart_apply]
    simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hz]

/-- **Pole divisor of the logarithmic derivative.** If `f` is analytic on `closedBall 0 r`
and `f'` is nonvanishing at every zero of `f` in `ball 0 r`, then
`discCounting (logDeriv f) r = discCounting (fun z => (f z)⁻¹) r`, i.e.
`N_D(r, f'/f) = N_D(r, 1/f)`. The hypothesis is analyticity on `closedBall 0 r`, not merely
on `ball 0 r`. -/
theorem discCounting_logDeriv_eq_discCounting_inv {f : ℂ → ℂ} {r : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r))
    (hf' : ∀ z ∈ ball 0 r, f z = 0 → deriv f z ≠ 0) :
    discCounting (logDeriv f) r = discCounting (fun z : ℂ => (f z)⁻¹) r :=
  MeromorphicOn.discCounting_congr_negPart_divisor_ball hf.meromorphicOn.logDeriv
    (by simpa only [Pi.inv_def] using hf.meromorphicOn.inv)
    (negPart_divisor_logDeriv_eq_negPart_divisor_inv (hf.mono ball_subset_closedBall) hf')

/-- If `f` is analytic on `s` and `f'` is nonvanishing on `s`, then the reciprocal logarithmic
derivative `f / f'` is analytic on `s`. -/
theorem div_deriv {f : ℂ → ℂ} {s : Set ℂ} (hf : AnalyticOnNhd ℂ f s)
    (hf' : ∀ z ∈ s, deriv f z ≠ 0) :
    AnalyticOnNhd ℂ (fun z : ℂ => f z / deriv f z) s :=
  hf.div hf.deriv hf'

/-- If `f` is analytic on `ball 0 r` and `f'` is nonvanishing throughout `ball 0 r`, then the
reciprocal logarithmic derivative `f / f'` is analytic on `ball 0 r` and
`discCounting (fun z => f z / deriv f z) r = 0`. -/
theorem discCounting_div_deriv_eq_zero {f : ℂ → ℂ} {r : ℝ}
    (hf : AnalyticOnNhd ℂ f (ball 0 r))
    (hf' : ∀ z ∈ ball 0 r, deriv f z ≠ 0) :
    discCounting (fun z : ℂ => f z / deriv f z) r = 0 :=
  (hf.div_deriv hf').discCounting_eq_zero

end AnalyticOnNhd
