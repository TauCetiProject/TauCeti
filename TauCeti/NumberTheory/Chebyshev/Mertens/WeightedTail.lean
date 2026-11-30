/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebyshev.WeightedError
import Mathlib.NumberTheory.LSeries.WeakPNT
public import TauCeti.NumberTheory.Chebyshev.LogPsiAP

/-!
# Weighted Chebyshev tails in Mertens' theorem

`Chebyshev.sum_vonMangoldt_div_eq_log_sub_eulerMascheroniConstant_add`
gives the main term `log x - γ` using the progression transfer
`Chebyshev.logPsiAP_eq_mul_log_add_sub_integral` and the evaluation
`Chebyshev.integral_psi_sub_div_sq`. The endpoint
and tail bounds then control the difference from that main term.
`Chebyshev.tendsto_sum_vonMangoldt_div_sub_log` gives the limit `-γ` after subtracting
`log x`, using Mathlib's `Chebyshev.tendsto_psi_div_atTop`, and
`Chebyshev.tendsto_sum_logPsiAP_isUnit_sub_log` gives the corresponding limit for the sum of
`logPsiAP q a x` over all reduced residue classes modulo `q ≥ 1`.

## References

* O. Ramaré, *Explicit estimates for the summatory function of Λ(n)/n from the one of Λ(n)*,
  Acta Arith. 159 (2013).
-/

public section

open ArithmeticFunction Filter Finset MeasureTheory Set
open scoped Chebyshev Topology

namespace Chebyshev

/-- For positive `x`, the inclusive sum of `Λ(n)/n` up to `x` equals `log x - γ` plus
the endpoint Chebyshev error divided by `x`, less the integral of that error against
`dt/t²` above `x`. This is the exact remainder used by Ramaré (2013). -/
theorem sum_vonMangoldt_div_eq_log_sub_eulerMascheroniConstant_add {x : ℝ} (hx : 0 < x) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / n =
      Real.log x - Real.eulerMascheroniConstant + (ψ x - x) / x -
        ∫ t in Ioi x, (ψ t - t) / t ^ 2 := by
  have heq := logPsiAP_eq_mul_log_add_sub_integral (q := 1) (a := 0) (c := 1) hx
  simp only [logPsiAP_one, psiAP_one, one_mul, integral_psi_sub_div_sq] at heq
  linear_combination heq (integrableOn_psi_sub_div_sq zero_lt_one)

/-- The inclusive sum of `Λ(n)/n` up to `x`, less `log x`, tends to Euler's constant
with a negative sign (the constant in Ramaré's 2013 estimates). -/
theorem tendsto_sum_vonMangoldt_div_sub_log :
    Tendsto (fun x : ℝ ↦ (∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / n) - Real.log x) atTop
      (𝓝 (-Real.eulerMascheroniConstant)) := by
  have hlim := tendsto_logPsiAP_sub_mul_log_sub (q := 1) (a := 0) (c := 1)
  simp only [logPsiAP_one, psiAP_one, one_mul, integral_psi_sub_div_sq] at hlim
  have h := (hlim (integrableOn_psi_sub_div_sq zero_lt_one)).add
    (tendsto_psi_div_atTop.sub_const 1)
  have hc : 1 + (-Real.eulerMascheroniConstant - 1) = -Real.eulerMascheroniConstant := by ring
  simpa only [sub_self, add_zero, sub_add_cancel, hc] using h

/-- Subtracting `log x` from the sum of `logPsiAP q a x` over all reduced residue classes
modulo `q ≥ 1` converges to `-γ - ∑_{p ∣ q} log p / (p - 1)`. -/
theorem tendsto_sum_logPsiAP_isUnit_sub_log (q : ℕ) [NeZero q] :
    Tendsto (fun x : ℝ ↦ (∑ a : ZMod q with IsUnit a, logPsiAP q a x) - Real.log x) atTop
      (𝓝 (-Real.eulerMascheroniConstant - ∑ p ∈ q.primeFactors, Real.log p / (p - 1))) := by
  have h := tendsto_sum_vonMangoldt_div_sub_log.sub (tendsto_sum_logPsiAP_not_isUnit q)
  refine h.congr fun x ↦ ?_
  rw [← sum_logPsiAP (q := q) x,
    ← sum_filter_add_sum_filter_not (Finset.univ : Finset (ZMod q)) IsUnit
      (fun a ↦ logPsiAP q a x)]
  ring

end Chebyshev
