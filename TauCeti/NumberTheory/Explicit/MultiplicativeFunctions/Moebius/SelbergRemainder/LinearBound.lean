/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Explicit.MultiplicativeFunctions.Moebius.SelbergRemainder.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.NumberTheory.AbelSummation
import TauCeti.NumberTheory.Chebyshev.Integrability

/-!
# Linear bounds for the Selberg remainder from explicit prime estimates

The Chebyshev decomposition (`TauCeti.abs_selbergRemainder_le_chebyshev`) bounds the Selberg
remainder `R₂*(D)` through `R(t) = ψ(t) - t`, `r(t) = ∑_{n ≤ t} Λ(n) / n - log t + γ`, the
integral `∫_1^D R(t) dt / t` and `R₄(D) = ∑_{d ≤ √D} Λ(d) R(D / d)`. This file turns explicit
estimates for these quantities into an explicit linear bound `|R₂*(D)| ≤ ρ D`, the input that
Ramaré's transfer needs at large arguments to bound `∑_{d ≤ D} μ(d) log² d`, and then the
Mertens function.

The only term that is not an explicit prime estimate itself is `R₄(D)`. If
`|R(x)| ≤ a x / log x` for `x ≥ x₂`, then `|R₄(D)| ≤ a D ∑_{d ≤ √D} Λ(d) / (d log (D / d))`, and
Abel summation against `1 / (t log (D / t))` bounds the last sum through a Chebyshev bound
`ψ(t) ≤ c₁ t` alone: for `1 ≤ T ≤ √D`,

  `∑_{d ≤ T} Λ(d) / (d log (D / d)) ≤ c₁ / log D + c₁ log (log D / log (D / T))`.

At `T = √D` the logarithm is `log 2`, so `|R₄(D)| ≤ a c₁ (log 2 + 1 / log D) D` for `D ≥ x₂²`.
The remaining terms of the Chebyshev decomposition are bounded term by term.

With Ramaré's inputs (`ψ(x) ≤ 1.04 x`; `|r(x)| ≤ 0.0067 / log x` from `1 520 000` on;
`|R(x)| ≤ 0.0065 x / log x` beyond `e²²` and, computed, on `[1 514 928, 3 430 190]`;
`|R(x)| ≤ 0.8 √x` on `[3 430 190, 10¹⁰]` and `|R(x)| ≤ 0.000213 x` beyond; the computed value of
`∫_1^{10⁸} R(t) dt / t`) this gives `|R₂*(D)| ≤ 0.0213 D` for every
`D ≥ 1 520 000² = 2.3104 · 10¹²`. On the way, the bounds for `R` give Ramaré's Lemma 4.2,
`|R(x)| ≤ 0.0065 x / log x` for every `x ≥ 1 514 928`.

## Main declarations

* `TauCeti.sum_vonMangoldt_div_mul_log_div_le`: Ramaré's Lemma 5.1, the bound for
  `∑_{d ≤ T} Λ(d) / (d log (D / d))`.
* `TauCeti.abs_sum_vonMangoldt_mul_psi_sub_le_ramare`: the bound
  `|R₄(D)| ≤ a c₁ (log 2 + 1 / log D) D`.
* `TauCeti.abs_selbergRemainder_le_of_abs_psi_sub_le`: the linear bound for `R₂*(D)` from bounds
  for `r(√D)`, `R(√D)`, `R(D)`, `R₄(D)` and the integral.
* `TauCeti.abs_psi_sub_le_ramare`: Ramaré's Lemma 4.2, `|ψ(x) - x| ≤ 0.0065 x / log x` for
  `x ≥ 1 514 928`.
* `TauCeti.abs_selbergRemainder_le_ramare`: `|R₂*(D)| ≤ 0.0213 D` for `D ≥ 2.3104 · 10¹²` under
  Ramaré's explicit prime estimates.

## References

* O. Ramaré, *From explicit estimates for the primes to explicit estimates for the Möbius
  function*, Acta Arith. 157 (2013), 365–379, Lemmas 4.2, 5.1, 5.2, 6.1 and 6.2.
-/

public section

open Finset
open scoped ArithmeticFunction.vonMangoldt Chebyshev

namespace TauCeti

/-! ### Ramaré's Lemma 5.1 -/

/-- The derivative of the weight `t ↦ 1 / (t (L - log t))`. -/
private theorem hasDerivAt_inv_mul_sub_log {L t : ℝ} (ht : 0 < t) (hu : L - Real.log t ≠ 0) :
    HasDerivAt (fun s ↦ (s * (L - Real.log s))⁻¹)
      (-(L - Real.log t - 1) / (t * (L - Real.log t)) ^ 2) t := by
  have h := ((hasDerivAt_id' t).mul ((hasDerivAt_const t L).sub
    (Real.hasDerivAt_log ht.ne'))).inv (mul_ne_zero ht.ne' hu)
  convert h using 1
  simp only [Pi.mul_apply, Pi.sub_apply]
  field_simp
  ring

/-- A primitive of `t ↦ c (1 - u) / (t u²)` with `u = L - log t`. -/
private theorem hasDerivAt_log_sub_log_add_inv {L c t : ℝ} (ht : 0 < t)
    (hu : L - Real.log t ≠ 0) :
    HasDerivAt (fun s ↦ c * (Real.log (L - Real.log s) + (L - Real.log s)⁻¹))
      (-(L - Real.log t - 1) / (t * (L - Real.log t)) ^ 2 * (c * t)) t := by
  have hlog := (hasDerivAt_const t L).sub (Real.hasDerivAt_log ht.ne')
  have h := ((hlog.log hu).add (hlog.inv hu)).const_mul c
  convert h using 1
  simp only [Pi.sub_apply]
  field_simp
  ring

/-- The derivative of the weight is continuous on `[1, T]` when `L - log t ≥ 1` there. -/
private theorem continuousOn_neg_sub_log_sub_one_div {L T : ℝ}
    (hu : ∀ t ∈ Set.Icc 1 T, 1 ≤ L - Real.log t) :
    ContinuousOn (fun t ↦ -(L - Real.log t - 1) / (t * (L - Real.log t)) ^ 2) (Set.Icc 1 T) := by
  intro t ht
  have h0 : t ≠ 0 := by linarith [ht.1]
  have hden : (t * (L - Real.log t)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero h0 (by linarith [hu t ht]))
  exact (by fun_prop (disch := assumption) :
    ContinuousAt (fun t ↦ -(L - Real.log t - 1) / (t * (L - Real.log t)) ^ 2) t).continuousWithinAt

/-- Abel summation against `ψ` for the weight `1 / (t log (D / t))` on `[1, T]`, when
`log (D / t) ≥ 1` there. -/
private theorem sum_vonMangoldt_div_mul_log_div_eq {D T : ℝ} (hD : 0 < D) (hT : 1 ≤ T)
    (hu : ∀ t ∈ Set.Icc 1 T, 1 ≤ Real.log D - Real.log t) :
    ∑ d ∈ Ioc 0 ⌊T⌋₊, Λ d / (d * Real.log (D / d)) =
      (T * (Real.log D - Real.log T))⁻¹ * ψ T -
        ∫ t in (1 : ℝ)..T, -(Real.log D - Real.log t - 1) /
          (t * (Real.log D - Real.log t)) ^ 2 * ψ t := by
  have hcont := continuousOn_neg_sub_log_sub_one_div hu
  have hderiv (t : ℝ) (ht : t ∈ Set.Icc 1 T) :=
    hasDerivAt_inv_mul_sub_log (L := Real.log D) (t := t) (by linarith [ht.1])
      (by linarith [hu t ht])
  have habel := sum_mul_eq_sub_sub_integral_mul_of_hasDerivAt (fun k : ℕ ↦ Λ k)
    (g := fun s ↦ (s * (Real.log D - Real.log s))⁻¹) hT
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hderiv t (Set.Ioo_subset_Icc_self ht))
    (by rw [← Set.uIcc_of_le hT] at hcont; exact hcont.intervalIntegrable)
  simp only [← Chebyshev.psi_eq_sum_Icc] at habel
  simp only [Nat.floor_one, Chebyshev.psi_one, mul_zero, sub_zero] at habel
  rw [← habel, ← Icc_add_one_left_eq_Ioc, zero_add,
    ← add_sum_Ioc_eq_sum_Icc (Nat.le_floor (by simpa using hT)),
    ArithmeticFunction.vonMangoldt_apply_one, zero_div, zero_add]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk0 : (k : ℝ) ≠ 0 := by
    have := (mem_Ioc.1 hk).1
    positivity
  rw [Real.log_div hD.ne' hk0, div_eq_inv_mul]

/-- Ramaré's Lemma 5.1 when `T ≥ 3`: then `log (D / t) ≥ 1` on `[1, T]`, so the derivative of
the weight `1 / (t log (D / t))` is nonpositive and Abel summation against `ψ(t) ≤ c₁ t` applies.
-/
private theorem sum_vonMangoldt_div_mul_log_div_le_of_three_le {c₁ D T : ℝ}
    (hψ : ∀ t : ℝ, 0 ≤ t → ψ t ≤ c₁ * t) (hT : 3 ≤ T) (hTD : T ≤ √D) :
    ∑ d ∈ Ioc 0 ⌊T⌋₊, Λ d / (d * Real.log (D / d)) ≤
      c₁ / Real.log D + c₁ * Real.log (Real.log D / Real.log (D / T)) := by
  have hT0 : 0 < T := by linarith
  have hD0 : 0 < D := by nlinarith [(Real.le_sqrt' hT0).1 hTD]
  -- `log D ≥ 2`, since `e² < 9 ≤ D`.
  have hL2 : 2 ≤ Real.log D := by
    rw [Real.le_log_iff_exp_le hD0]
    have he : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
    have := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 2
    nlinarith [(Real.le_sqrt' hT0).1 hTD, show (2.7182818286 : ℝ) ^ 2 ≤ 9 by norm_num]
  -- On `[1, T]` the logarithm `u(t) = log D - log t` is at least `log D / 2 ≥ 1`.
  have hlogT : Real.log T ≤ Real.log D / 2 := by
    rw [← Real.log_sqrt hD0.le]
    exact Real.log_le_log hT0 hTD
  have hu (t : ℝ) (ht : t ∈ Set.Icc 1 T) : 1 ≤ Real.log D - Real.log t := by
    have := Real.log_le_log (by linarith [ht.1]) ht.2
    linarith
  have hcont := continuousOn_neg_sub_log_sub_one_div hu
  rw [← Set.uIcc_of_le (by linarith)] at hcont
  have hint : IntervalIntegrable (fun t ↦ -(Real.log D - Real.log t - 1) /
      (t * (Real.log D - Real.log t)) ^ 2 * (c₁ * t)) MeasureTheory.volume 1 T :=
    (hcont.mul (continuousOn_const.mul continuousOn_id)).intervalIntegrable
  -- The integral of `g'(t) c₁ t` is explicit, and it is at most the integral of `g'(t) ψ(t)`,
  -- since `g' ≤ 0` and `ψ(t) ≤ c₁ t` on `[1, T]`.
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ by
    rw [Set.uIcc_of_le (by linarith)] at ht
    exact hasDerivAt_log_sub_log_add_inv (c := c₁) (t := t) (by linarith [ht.1])
      (by linarith [hu t ht])) hint
  have hmono := intervalIntegral.integral_mono_on (by linarith) hint
    ((Chebyshev.psi_mono.intervalIntegrable).continuousOn_mul hcont) fun t ht ↦
      mul_le_mul_of_nonpos_left (hψ t (by linarith [ht.1]))
        (div_nonpos_of_nonpos_of_nonneg (by linarith [hu t ht]) (sq_nonneg _))
  have huT : 1 ≤ Real.log D - Real.log T := hu T ⟨by linarith, le_rfl⟩
  have hψT := mul_le_mul_of_nonneg_left (hψ T hT0.le)
    (by positivity : 0 ≤ (T * (Real.log D - Real.log T))⁻¹)
  have hbd : (T * (Real.log D - Real.log T))⁻¹ * (c₁ * T) = c₁ * (Real.log D - Real.log T)⁻¹ := by
    field_simp
  simp only [Real.log_one, sub_zero] at hFTC
  rw [sum_vonMangoldt_div_mul_log_div_eq hD0 (by linarith) hu, Real.log_div hD0.ne' hT0.ne',
    Real.log_div (by linarith) (by linarith), div_eq_mul_inv]
  linarith

/-- The value `ψ(3) = log 2 + log 3`. -/
private theorem psi_three : ψ 3 = Real.log 2 + Real.log 3 := by
  rw [Chebyshev.psi, show ⌊(3 : ℝ)⌋₊ = 3 by norm_num, show Ioc 0 3 = {1, 2, 3} by decide]
  simp [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two,
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_three]

/-- Ramaré's Lemma 5.1 when `T < 2`: no prime is at most `T`, so the sum vanishes, and the right
side is nonnegative. -/
private theorem sum_vonMangoldt_div_mul_log_div_le_of_lt_two {c₁ D T : ℝ}
    (hψ : ∀ t : ℝ, 0 ≤ t → ψ t ≤ c₁ * t) (hT : 1 ≤ T) (hT2 : T < 2) (hTD : T ≤ √D) :
    ∑ d ∈ Ioc 0 ⌊T⌋₊, Λ d / (d * Real.log (D / d)) ≤
      c₁ / Real.log D + c₁ * Real.log (Real.log D / Real.log (D / T)) := by
  have hT0 : 0 < T := by linarith
  have hD0 : 0 < D := by nlinarith [(Real.le_sqrt' hT0).1 hTD]
  have hc₁ : 0 ≤ c₁ := by nlinarith [hψ 2 zero_le_two, Chebyshev.psi_nonneg 2]
  have hfl : ⌊T⌋₊ = 1 := (Nat.floor_eq_iff (by linarith)).2 ⟨by simpa using hT, by
    norm_num; linarith⟩
  rw [hfl, show Ioc 0 1 = {1} by decide, sum_singleton, ArithmeticFunction.vonMangoldt_apply_one,
    zero_div, Real.log_div hD0.ne' hT0.ne']
  -- `log D / 2 ≤ log D - log T ≤ log D`.
  have hlogT0 : 0 ≤ Real.log T := Real.log_nonneg hT
  have hlogT : Real.log T ≤ Real.log D / 2 := by
    rw [← Real.log_sqrt hD0.le]
    exact Real.log_le_log hT0 hTD
  rcases eq_or_lt_of_le (show 0 ≤ Real.log D - Real.log T by linarith) with h0 | h0
  · simp [show Real.log D = 0 by linarith]
  · have h1 : 1 ≤ Real.log D / (Real.log D - Real.log T) := (one_le_div h0).2 (by linarith)
    have := Real.log_nonneg h1
    have : 0 ≤ c₁ / Real.log D := div_nonneg hc₁ (by linarith)
    nlinarith

/-- Ramaré's Lemma 5.1 when `2 ≤ T < 3`: only `d = 2` contributes, and
`log 2 / (2 log (D / 2)) ≤ log 2 / log D ≤ c₁ (1 + log 2) / log D`, with `c₁ ≥ ψ(3) / 3`. -/
private theorem sum_vonMangoldt_div_mul_log_div_le_of_two_le_of_lt_three {c₁ D T : ℝ}
    (hψ : ∀ t : ℝ, 0 ≤ t → ψ t ≤ c₁ * t) (hT2 : 2 ≤ T) (hT3 : T < 3) (hTD : T ≤ √D) :
    ∑ d ∈ Ioc 0 ⌊T⌋₊, Λ d / (d * Real.log (D / d)) ≤
      c₁ / Real.log D + c₁ * Real.log (Real.log D / Real.log (D / T)) := by
  have hT0 : 0 < T := by linarith
  have hD0 : 0 < D := by nlinarith [(Real.le_sqrt' hT0).1 hTD]
  have hlog2 := Real.log_two_gt_d9
  have hc₁ : 2 * Real.log 2 / 3 ≤ c₁ := by
    have := hψ 3 (by norm_num)
    rw [psi_three] at this
    linarith [Real.log_le_log two_pos (show (2 : ℝ) ≤ 3 by norm_num)]
  have hfl : ⌊T⌋₊ = 2 := (Nat.floor_eq_iff (by linarith)).2 ⟨by norm_num; linarith, by
    norm_num; linarith⟩
  rw [hfl, show Ioc 0 2 = {1, 2} by decide, sum_pair (by norm_num),
    ArithmeticFunction.vonMangoldt_apply_one, zero_div, zero_add,
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two, Nat.cast_ofNat,
    Real.log_div hD0.ne' two_ne_zero, Real.log_div hD0.ne' hT0.ne']
  -- `log 2 ≤ log T ≤ log D / 2`.
  have hlog2T : Real.log 2 ≤ Real.log T := Real.log_le_log two_pos hT2
  have hlogT : Real.log T ≤ Real.log D / 2 := by
    rw [← Real.log_sqrt hD0.le]
    exact Real.log_le_log hT0 hTD
  have hL0 : 0 < Real.log D := by linarith
  -- `log (log D / b) ≥ 1 - b / log D ≥ log 2 / log D` with `b = log D - log T`.
  have hlogLb : Real.log 2 / Real.log D ≤
      Real.log (Real.log D / (Real.log D - Real.log T)) := by
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (div_pos hL0 (by linarith)))
    rw [inv_div, le_sub_iff_add_le, ← add_div, div_le_one hL0]
    linarith
  have hleft : Real.log 2 / (2 * (Real.log D - Real.log 2)) ≤ Real.log 2 / Real.log D :=
    div_le_div_of_nonneg_left (by linarith) hL0 (by linarith)
  have hright : Real.log 2 / Real.log D ≤
      c₁ / Real.log D + c₁ * (Real.log 2 / Real.log D) := by
    rw [mul_div_assoc', ← add_div, div_le_div_iff_of_pos_right hL0]
    nlinarith
  have := mul_le_mul_of_nonneg_left hlogLb (by linarith : 0 ≤ c₁)
  linarith

/-- **Ramaré's Lemma 5.1.** If `ψ(t) ≤ c₁ t` for every `t ≥ 0`, then for all reals `D` and `T`
with `1 ≤ T ≤ √D`,
`∑_{d ≤ T} Λ(d) / (d log (D / d)) ≤ c₁ / log D + c₁ log (log D / log (D / T))`. -/
theorem sum_vonMangoldt_div_mul_log_div_le {c₁ D T : ℝ} (hψ : ∀ t : ℝ, 0 ≤ t → ψ t ≤ c₁ * t)
    (hT : 1 ≤ T) (hTD : T ≤ √D) :
    ∑ d ∈ Ioc 0 ⌊T⌋₊, Λ d / (d * Real.log (D / d)) ≤
      c₁ / Real.log D + c₁ * Real.log (Real.log D / Real.log (D / T)) := by
  rcases lt_or_ge T 2 with hT2 | hT2
  · exact sum_vonMangoldt_div_mul_log_div_le_of_lt_two hψ hT hT2 hTD
  rcases lt_or_ge T 3 with hT3 | hT3
  · exact sum_vonMangoldt_div_mul_log_div_le_of_two_le_of_lt_three hψ hT2 hT3 hTD
  · exact sum_vonMangoldt_div_mul_log_div_le_of_three_le hψ hT3 hTD

/-! ### The bound for `R₄` -/

/-- **The bound for `R₄`** (Ramaré 2013, the scheme of Lemma 5.2). If `ψ(t) ≤ c₁ t` for every
`t ≥ 0` and `|ψ(x) - x| ≤ a x / log x` for every `x ≥ x₂`, then for every `D ≥ x₂²`,
`|∑_{d ≤ √D} Λ(d) (ψ(D / d) - D / d)| ≤ a c₁ (log 2 + 1 / log D) D`. -/
theorem abs_sum_vonMangoldt_mul_psi_sub_le_ramare {a c₁ x₂ D : ℝ}
    (hψ : ∀ t : ℝ, 0 ≤ t → ψ t ≤ c₁ * t)
    (hR : ∀ x : ℝ, x₂ ≤ x → |ψ x - x| ≤ a * x / Real.log x) (hD : x₂ ^ 2 ≤ D) :
    |∑ d ∈ Ioc 0 ⌊√D⌋₊, Λ d * (ψ (D / d) - D / d)| ≤
      a * c₁ * (Real.log 2 + 1 / Real.log D) * D := by
  -- The hypothesis fails at `x = 1`, where `|ψ(1) - 1| = 1` and `log 1 = 0`; so `x₂ > 1`.
  have hx₂ : 1 < x₂ := by
    by_contra! h
    have := hR 1 h
    norm_num [Chebyshev.psi_one] at this
  have hlogx₂ : 0 < Real.log x₂ := Real.log_pos hx₂
  have ha : 0 ≤ a := by
    have h := (abs_nonneg _).trans (hR x₂ le_rfl)
    rw [mul_div_assoc] at h
    exact nonneg_of_mul_nonneg_left h (div_pos (by linarith) hlogx₂)
  have hsD : x₂ ≤ √D := Real.le_sqrt_of_sq_le hD
  have hD0 : 0 < D := by nlinarith
  have hs0 : 0 < √D := by linarith
  have hlogD : 0 < Real.log D := Real.log_pos (by nlinarith)
  have hterm (d : ℕ) (hd : d ∈ Ioc 0 ⌊√D⌋₊) :
      |Λ d * (ψ (D / d) - D / d)| ≤ a * D * (Λ d / (d * Real.log (D / d))) := by
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (mem_Ioc.1 hd).1
    have hds : (d : ℝ) ≤ √D := (Nat.le_floor_iff hs0.le).1 (mem_Ioc.1 hd).2
    -- `D / d ≥ √D ≥ x₂`.
    have hDd : √D ≤ D / d := by
      rw [le_div_iff₀ hd0]
      calc √D * d ≤ √D * √D := by gcongr
        _ = D := Real.mul_self_sqrt hD0.le
    rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    calc Λ d * |ψ (D / d) - D / d| ≤ Λ d * (a * (D / d) / Real.log (D / d)) :=
          mul_le_mul_of_nonneg_left (hR _ (hsD.trans hDd)) ArithmeticFunction.vonMangoldt_nonneg
      _ = a * D * (Λ d / (d * Real.log (D / d))) := by
          ring
  have hsum := sum_vonMangoldt_div_mul_log_div_le hψ (T := √D) (by linarith) le_rfl
  rw [Real.div_sqrt, Real.log_sqrt hD0.le, div_div_cancel₀ hlogD.ne'] at hsum
  calc _ ≤ ∑ d ∈ Ioc 0 ⌊√D⌋₊, a * D * (Λ d / (d * Real.log (D / d))) :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum hterm)
    _ = a * D * ∑ d ∈ Ioc 0 ⌊√D⌋₊, Λ d / (d * Real.log (D / d)) := by rw [mul_sum]
    _ ≤ a * D * (c₁ / Real.log D + c₁ * Real.log 2) := by gcongr
    _ = a * c₁ * (Real.log 2 + 1 / Real.log D) * D := by ring

/-! ### The linear bound for `R₂*` -/

/-- **The linear bound for the Selberg remainder** (Ramaré 2013, the scheme of Lemma 6.1). With
`R(t) = ψ(t) - t` and `r(t) = ∑_{n ≤ t} Λ(n) / n - log t + γ`, suppose that, at a real `D ≥ 1`,
`|r(√D)| ≤ ε`, `|R(√D)| ≤ η₁ √D`, `|R(D)| ≤ η₂ D`, `|∑_{d ≤ √D} Λ(d) R(D / d)| ≤ ρ₄ D` and
`|∫_1^D R(t) dt / t| ≤ I`. Then
`|R₂*(D)| ≤ (2ε + 2η₁ + η₁² + η₂ log D + 2ρ₄) D + 1 + 2γ + I`. -/
theorem abs_selbergRemainder_le_of_abs_psi_sub_le {D ε η₁ η₂ ρ₄ I : ℝ} (hD : 1 ≤ D)
    (hr : |∑ n ∈ Ioc 0 ⌊√D⌋₊, Λ n / n - Real.log √D + Real.eulerMascheroniConstant| ≤ ε)
    (hR₁ : |ψ √D - √D| ≤ η₁ * √D) (hR₂ : |ψ D - D| ≤ η₂ * D)
    (hR₄ : |∑ d ∈ Ioc 0 ⌊√D⌋₊, Λ d * (ψ (D / d) - D / d)| ≤ ρ₄ * D)
    (hI : |∫ t in (1 : ℝ)..D, (ψ t - t) / t| ≤ I) :
    |selbergRemainder D| ≤
      (2 * ε + 2 * η₁ + η₁ ^ 2 + η₂ * Real.log D + 2 * ρ₄) * D + 1 +
        2 * Real.eulerMascheroniConstant + I := by
  have hD0 : 0 ≤ D := by linarith
  have hsq : √D * √D = D := Real.mul_self_sqrt hD0
  have h1 : 2 * D * |∑ n ∈ Ioc 0 ⌊√D⌋₊, Λ n / n - Real.log √D +
      Real.eulerMascheroniConstant| ≤ 2 * D * ε := by gcongr
  have h2 : 2 * √D * |ψ √D - √D| ≤ 2 * √D * (η₁ * √D) := by gcongr
  have h3 : (ψ √D - √D) ^ 2 ≤ (η₁ * √D) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hR₁ 2
  have h4 : |ψ D - D| * Real.log D ≤ η₂ * D * Real.log D :=
    mul_le_mul_of_nonneg_right hR₂ (Real.log_nonneg hD)
  have h5 : 2 * √D * (η₁ * √D) = 2 * η₁ * D := by linear_combination (2 * η₁) * hsq
  have h6 : (η₁ * √D) ^ 2 = η₁ ^ 2 * D := by rw [mul_pow, Real.sq_sqrt hD0]
  linarith [abs_selbergRemainder_le_chebyshev hD0]

/-! ### Ramaré's instance -/

/-- Ramaré's bound for `∫_1^D R(t) dt / t`: from the computed value of the integral up to `10⁸`
and `|R(t)| ≤ 0.8 √t` on `[10⁸, 10¹⁰]`, `|R(t)| ≤ 0.000213 t` beyond. -/
private theorem abs_integral_psi_sub_div_le_ramare
    (hψ₂ : ∀ x : ℝ, 1e8 ≤ x → x ≤ 1e10 → |ψ x - x| ≤ 0.8 * √x)
    (hψ₄ : ∀ x : ℝ, 1e10 ≤ x → |ψ x - x| ≤ 0.000213 * x)
    (hI : |(∫ t in (1 : ℝ)..1e8, (ψ t - t) / t) + 147.768| ≤ 0.01) {D : ℝ} (hD : 1e8 ≤ D) :
    |∫ t in (1 : ℝ)..D, (ψ t - t) / t| ≤ 147.778 + 0.000213 * (D - 1e8) := by
  -- `|R(t)| ≤ 0.000213 t` from `10⁸` on: on `[10⁸, 10¹⁰]`, `0.8 √t ≤ 0.000213 t` as `√t ≥ 10⁴`.
  have hR (t : ℝ) (ht : 1e8 ≤ t) : |ψ t - t| ≤ 0.000213 * t := by
    rcases le_or_gt t 1e10 with ht' | ht'
    · refine (hψ₂ t ht ht').trans ?_
      have hs : 1e4 ≤ √t := Real.le_sqrt_of_sq_le (by linarith)
      nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ t by linarith)]
    · exact hψ₄ t ht'.le
  have htail : |∫ t in (1e8 : ℝ)..D, (ψ t - t) / t| ≤ 0.000213 * (D - 1e8) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := 0.000213) (f := fun t ↦ (ψ t - t) / t) (a := 1e8) (b := D) fun t ht ↦ by
        rw [Set.uIoc_of_le hD] at ht
        have ht0 : 0 < t := by linarith [ht.1]
        rw [Real.norm_eq_abs, abs_div, abs_of_pos ht0, div_le_iff₀ ht0]
        exact hR t ht.1.le
    rwa [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ D - 1e8)] at h
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (Chebyshev.intervalIntegrable_psi_sub_div 1 1e8)
    (Chebyshev.intervalIntegrable_psi_sub_div 1e8 D)]
  have := abs_add_le ((∫ t in (1 : ℝ)..1e8, (ψ t - t) / t) + 147.768)
    ((∫ t in (1e8 : ℝ)..D, (ψ t - t) / t) - 147.768)
  have h' := abs_sub ((∫ t in (1e8 : ℝ)..D, (ψ t - t) / t)) 147.768
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 147.768)] at h'
  calc _ = |((∫ t in (1 : ℝ)..1e8, (ψ t - t) / t) + 147.768) +
        ((∫ t in (1e8 : ℝ)..D, (ψ t - t) / t) - 147.768)| := by congr 1; ring
    _ ≤ _ := by linarith

/-- `log 1 520 000 ≥ 14`, since `e¹⁴ < 1 520 000`. -/
private theorem fourteen_le_log : 14 ≤ Real.log 1520000 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have he : Real.exp 14 = Real.exp 1 ^ 14 := by rw [← Real.exp_natCast_mul]; norm_num
  have := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 14
  rw [he]
  linarith [show (2.7182818286 : ℝ) ^ 14 ≤ 1520000 by norm_num]

/-- `2 log u ≤ 0.008125 u` for `u ≥ 1852.0772`. At `u₀ = 1852.0772` this is `u₀² ≤ e^{0.008125 u₀}`,
checked with `e > 2.7182818283` and the Taylor polynomial of degree `4` of `exp` at `0.04812725`;
beyond `u₀` it follows from `log u ≤ log u₀ + u / u₀ - 1` and `2 / u₀ ≤ 0.008125`. -/
private theorem two_mul_log_le {u : ℝ} (hu : 1852.0772 ≤ u) : 2 * Real.log u ≤ 0.008125 * u := by
  have h₀ : Real.log (1852.0772 ^ 2) ≤ 15.04812725 := by
    have he : Real.exp 15.04812725 = Real.exp 1 ^ 15 * Real.exp 0.04812725 := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]; norm_num
    have h₁ := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 15
    have h₂ := Real.sum_le_exp_of_nonneg (x := 0.04812725) (by norm_num) 5
    simp only [sum_range_succ, sum_range_zero, Nat.factorial] at h₂
    rw [Real.log_le_iff_le_exp (by norm_num), he]
    calc (1852.0772 : ℝ) ^ 2 ≤ 2.7182818283 ^ 15 * (1 + 0.04812725 + 0.04812725 ^ 2 / 2 +
          0.04812725 ^ 3 / 6 + 0.04812725 ^ 4 / 24) := by norm_num
      _ ≤ _ := mul_le_mul h₁ (by norm_num at h₂ ⊢; linarith) (by norm_num) (by positivity)
  rw [Real.log_pow] at h₀
  have hu0 : 0 < u / 1852.0772 := by positivity
  have h₁ := Real.log_le_sub_one_of_pos hu0
  rw [Real.log_div (by linarith) (by norm_num)] at h₁
  push_cast at h₀
  norm_num at hu h₀ h₁ ⊢
  linarith

/-- **Ramaré's bound `|ψ(x) - x| ≤ 0.0065 x / log x` for `x ≥ 1 514 928`** (Ramaré 2013,
Lemma 4.2). It follows from the same bound beyond `e²²`, from `|ψ(x) - x| ≤ 0.8 √x` on
`[3 430 190, 10¹⁰]`, where `0.8 √x ≤ 0.0065 x / log x`, and from the same bound computed on
`[1 514 928, 3 430 190]`. -/
theorem abs_psi_sub_le_ramare
    (hψ₂ : ∀ x : ℝ, 3430190 ≤ x → x ≤ 1e10 → |ψ x - x| ≤ 0.8 * √x)
    (hψ₃ : ∀ x : ℝ, Real.exp 22 < x → |ψ x - x| ≤ 0.0065 * x / Real.log x)
    (hψ₇ : ∀ x : ℝ, 1514928 ≤ x → x ≤ 3430190 → |ψ x - x| ≤ 0.0065 * x / Real.log x)
    {x : ℝ} (hx : 1514928 ≤ x) :
    |ψ x - x| ≤ 0.0065 * x / Real.log x := by
  rcases lt_or_ge (Real.exp 22) x with h22 | h22
  · exact hψ₃ x h22
  rcases le_or_gt x 3430190 with h | h
  · exact hψ₇ x hx h
  have he : Real.exp 22 ≤ 1e10 := by
    have he : Real.exp 22 = Real.exp 1 ^ 22 := by rw [← Real.exp_natCast_mul]; norm_num
    have := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 22
    rw [he]
    linarith [show (2.7182818286 : ℝ) ^ 22 ≤ 1e10 by norm_num]
  refine (hψ₂ x h.le (h22.trans he)).trans ?_
  -- With `u = √x ≥ 1852.0772`, `log x = 2 log u ≤ 0.008125 u`.
  have hx0 : 0 ≤ x := by linarith
  have hu : 1852.0772 ≤ √x := Real.le_sqrt_of_sq_le (by linarith)
  have hL : Real.log x = 2 * Real.log √x := by rw [Real.log_sqrt hx0]; ring
  have hlog := two_mul_log_le hu
  have hL0 : 0 < Real.log x := Real.log_pos (by linarith)
  have hsq := Real.mul_self_sqrt hx0
  rw [le_div_iff₀ hL0, hL]
  nlinarith [mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg x)]

/-- **Ramaré's linear bound for the Selberg remainder** (the analytic range of Ramaré 2013,
Lemma 6.1, which starts at `D = 1 520 000²` once the input for `r` is taken on its range
`x ≥ 1 520 000`): `|R₂*(D)| ≤ 0.0213 D` for every real `D ≥ 2.3104 · 10¹²`, under the explicit
prime estimates `ψ(x) ≤ 1.04 x` for `x ≥ 0`, `|ψ(x) - x| ≤ 0.8 √x` for
`3 430 190 ≤ x ≤ 10¹⁰`, `|ψ(x) - x| ≤ 0.0065 x / log x` for `x > e²²`,
`|ψ(x) - x| ≤ 0.000213 x` for `x ≥ 10¹⁰`, `|∑_{n ≤ x} Λ(n) / n - log x + γ| ≤ 0.0067 / log x`
for `x ≥ 1 520 000`, and the computed values `∫_1^{10⁸} (ψ(t) - t) dt / t = -147.768 + O*(0.01)`
and `|ψ(x) - x| ≤ 0.0065 x / log x` on `[1 514 928, 3 430 190]`. The last three bounds for
`ψ(x) - x` give Ramaré's Lemma 4.2 (`TauCeti.abs_psi_sub_le_ramare`). -/
theorem abs_selbergRemainder_le_ramare
    (hψ₁ : ∀ x : ℝ, 0 ≤ x → ψ x ≤ 1.04 * x)
    (hψ₂ : ∀ x : ℝ, 3430190 ≤ x → x ≤ 1e10 → |ψ x - x| ≤ 0.8 * √x)
    (hψ₃ : ∀ x : ℝ, Real.exp 22 < x → |ψ x - x| ≤ 0.0065 * x / Real.log x)
    (hψ₄ : ∀ x : ℝ, 1e10 ≤ x → |ψ x - x| ≤ 0.000213 * x)
    (hψ₅ : ∀ x : ℝ, 1520000 ≤ x →
      |∑ n ∈ Icc 1 ⌊x⌋₊, Λ n / n - Real.log x + Real.eulerMascheroniConstant| ≤
        0.0067 / Real.log x)
    (hI : |(∫ t in (1 : ℝ)..1e8, (ψ t - t) / t) + 147.768| ≤ 0.01)
    (hψ₇ : ∀ x : ℝ, 1514928 ≤ x → x ≤ 3430190 → |ψ x - x| ≤ 0.0065 * x / Real.log x)
    {D : ℝ} (hD : 2.3104e12 ≤ D) :
    |selbergRemainder D| ≤ 0.0213 * D := by
  have hη (x : ℝ) (hx : 1520000 ≤ x) : |ψ x - x| ≤ 0.0065 * x / Real.log x :=
    abs_psi_sub_le_ramare hψ₂ hψ₃ hψ₇ (by linarith)
  have hD0 : 0 < D := by linarith
  have hs : 1520000 ≤ √D := Real.le_sqrt_of_sq_le (by linarith)
  -- `log √D ≥ 14` and `log D = 2 log √D ≥ 28`.
  have hL₁ : 14 ≤ Real.log √D :=
    fourteen_le_log.trans (Real.log_le_log (by norm_num) hs)
  have hL : Real.log D = 2 * Real.log √D := by rw [Real.log_sqrt hD0.le]; ring
  have hL0 : 0 < Real.log D := by linarith
  -- The five inputs of the linear bound.
  have hr := hψ₅ √D hs
  rw [show Icc 1 ⌊√D⌋₊ = Ioc 0 ⌊√D⌋₊ from Icc_add_one_left_eq_Ioc 0 _] at hr
  have hR₁ : |ψ √D - √D| ≤ (0.0065 / Real.log √D) * √D :=
    (hη √D hs).trans_eq (by ring)
  have hR₂ : |ψ D - D| ≤ (0.0065 / Real.log D) * D :=
    (hη D (by linarith)).trans_eq (by ring)
  have hR₄ := abs_sum_vonMangoldt_mul_psi_sub_le_ramare hψ₁ hη (x₂ := 1520000) (D := D)
    (by linarith)
  have hint := abs_integral_psi_sub_div_le_ramare (fun x hx hx' ↦ hψ₂ x (by linarith) hx') hψ₄ hI
    (D := D) (by linarith)
  have h := abs_selbergRemainder_le_of_abs_psi_sub_le (by linarith) hr hR₁ hR₂ hR₄ hint
  -- Each coefficient is explicit: their sum is below `0.0185`.
  have hε : 0.0067 / Real.log √D ≤ 0.0067 / 14 := by gcongr
  have hη₁ : 0.0065 / Real.log √D ≤ 0.0065 / 14 := by gcongr
  have hη₁0 : 0 ≤ 0.0065 / Real.log √D := by positivity
  have hη₁sq : (0.0065 / Real.log √D) ^ 2 ≤ (0.0065 / 14) ^ 2 :=
    pow_le_pow_left₀ hη₁0 hη₁ 2
  have hη₂ : 0.0065 / Real.log D * Real.log D = 0.0065 := div_mul_cancel₀ _ hL0.ne'
  have hinvL : 1 / Real.log D ≤ 1 / 28 := by gcongr; linarith
  have hlog2 := Real.log_two_lt_d9
  have hγ := Real.eulerMascheroniConstant_lt_two_thirds
  have hK : 2 * (0.0067 / Real.log √D) + 2 * (0.0065 / Real.log √D) +
      (0.0065 / Real.log √D) ^ 2 + 0.0065 / Real.log D * Real.log D +
      2 * (0.0065 * 1.04 * (Real.log 2 + 1 / Real.log D)) ≤ 0.0185 := by
    rw [hη₂]
    norm_num at hε hη₁ hη₁sq hlog2 hinvL ⊢
    linarith
  have := mul_le_mul_of_nonneg_right hK hD0.le
  linarith

end TauCeti
