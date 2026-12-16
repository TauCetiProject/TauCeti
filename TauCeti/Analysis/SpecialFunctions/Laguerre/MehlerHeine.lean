/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
public import TauCeti.RingTheory.Polynomial.Laguerre.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Normed.Group.Tannery
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.RingTheory.Polynomial.Laguerre.Recurrence

/-!
# The Mehler–Heine limit of the Laguerre polynomials

For every complex parameter `α`, the rescaled Laguerre polynomials converge locally uniformly on
`ℂ` to a regularized hypergeometric function:

`n^{-α} Lₙ^{(α)}(z / n) → ₀F₁(; α + 1; -z) = ∑ₖ (-z)ᵏ / (k! Γ(α + 1 + k))`,

with the principal branch of `n^{-α}` (Ismail, Theorem 4.8.5, (4.8.9), where `J_ν(2√2)` is a
misprint for `J_α(2√z)`). Here `₀F₁` is the regularized function, with `1 / Γ(α + 1 + k)` in place
of `1 / (Γ(α + 1) (α + 1)ₖ)`: the limit is Mathlib's `Complex.regularizedHGFun 0 {α + 1}` at
`-z`, the function written `z^{-α/2} J_α(2√z)` in the classical statement. It needs no case split
at the negative integers `α`, where `1 / Γ` vanishes.

## Main results

* `Polynomial.tendstoLocallyUniformly_laguerre_mehlerHeine`: the Mehler–Heine limit
  `n^{-α} Lₙ^{(α)}(z / n) → ₀F₁(; α + 1; -z)`, locally uniformly on `ℂ`.

## Implementation notes

Write `n^{-α} Lₙ^{(α)}(z / n) = ∑ₖ aₙ,ₖ zᵏ`. With `s = α + k + 1` and `m = n - k`,
`aₙ,ₖ = (-1)ᵏ / k! · (s)ₘ / (m^{s-1} m!) · m^{s-1} / n^{s-1}`, whose middle factor tends to
`1 / Γ(s)` by Euler's limit formula
(`Complex.tendsto_ascPochhammer_eval_div_natCast_cpow_mul_factorial`) and whose last factor tends
to `1`. The two-term recurrence of the coefficients (`Polynomial.mul_coeff_laguerre_succ`) gives
`(k + 1) ‖aₙ,ₖ₊₁‖ ≤ ‖aₙ,ₖ‖` as soon as `‖α + k + 1‖ ≥ 1`, so `‖aₙ,ₖ‖ ≤ D / k!` uniformly in `n`,
and Tannery's theorem for power series
(`TauCeti.tendstoLocallyUniformly_tsum_mul_pow_of_dominated`) finishes. This is the
dominated-convergence proof of Andrews–Askey–Roy and of Ismail, run on the explicit sum
`Lₙ^{(α)}(x) = ∑ₖ (-1)ᵏ (α + k + 1)_{n-k} / ((n - k)! k!) xᵏ`.

## References

* M. E. H. Ismail, *Classical and Quantum Orthogonal Polynomials in One Variable*, Encyclopedia
  of Mathematics and its Applications 98, Cambridge University Press, 2005, Theorem 4.8.5,
  (4.8.9), p. 117.
* G. E. Andrews, R. Askey and R. Roy, *Special Functions*, Encyclopedia of Mathematics and its
  Applications 71, Cambridge University Press, 1999, Theorem 4.11.6, p. 220 (the Jacobi case of
  the same argument).
-/

public section

open Filter Topology Finset
open scoped Nat

namespace Polynomial

/-- The coefficient of `zᵏ` in `n^{-α} Lₙ^{(α)}(z / n)`. -/
private noncomputable def mehlerHeineCoeff (α : ℂ) (n k : ℕ) : ℂ :=
  (n : ℂ) ^ (-α) * (laguerre α n).coeff k / (n : ℂ) ^ k

/-- `n^{-α} Lₙ^{(α)}(z / n)` is the power series with coefficients `mehlerHeineCoeff α n`. -/
private theorem cpow_neg_mul_eval_laguerre_eq_tsum (α : ℂ) (n : ℕ) (z : ℂ) :
    (n : ℂ) ^ (-α) * (laguerre α n).eval (z / n) =
      ∑' k, mehlerHeineCoeff α n k * z ^ k := by
  have hdeg : (laguerre α n).natDegree < n + 1 := Nat.lt_succ_of_le (natDegree_laguerre_le α n)
  rw [eval_eq_sum_range' hdeg, mul_sum, tsum_eq_sum (s := range (n + 1)) fun k hk ↦ ?_]
  · refine sum_congr rfl fun k _ ↦ ?_
    rw [mehlerHeineCoeff, div_pow]
    ring
  · rw [mehlerHeineCoeff, coeff_eq_zero_of_natDegree_lt (hdeg.trans_le (by simpa using hk)),
      mul_zero, zero_div, zero_mul]

/-- The Mehler–Heine limit `₀F₁(; α + 1; -z)` as a power series in `z`. -/
private theorem regularizedHGFun_neg_eq_tsum (α z : ℂ) :
    Complex.regularizedHGFun 0 {α + 1} (-z) =
      ∑' k, (-1) ^ k * Complex.regularizedHGFunCoeff 0 {α + 1} k * z ^ k := by
  simp only [Complex.regularizedHGFun, FormalMultilinearSeries.sum,
    Complex.regularizedHGFunSeries, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
    neg_pow z]
  exact tsum_congr fun k ↦ by ring

/-- `((n - k) / n)^w → 1` as `n → ∞`, for fixed `k` and complex `w`. -/
private theorem tendsto_natCast_sub_cpow_div_natCast_cpow (k : ℕ) (w : ℂ) :
    Tendsto (fun n : ℕ ↦ ((n - k : ℕ) : ℂ) ^ w / (n : ℂ) ^ w) atTop (𝓝 1) := by
  -- In terms of the real ratio `r n = (n - k) / n → 1`, the quotient is `(r n)^w`.
  have hr : Tendsto (fun n : ℕ ↦ (((n - k : ℕ) : ℝ) / n : ℝ)) atTop (𝓝 1) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (k : ℝ)).const_sub 1
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (k + 1)] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [Nat.cast_sub (by omega), sub_div, div_self hn0]
  have hc : Tendsto (fun n : ℕ ↦ (((((n - k : ℕ) : ℝ) / n : ℝ) : ℂ)) ^ w) atTop (𝓝 1) := by
    have h := ((continuousAt_cpow_const (b := w) Complex.one_mem_slitPlane).tendsto.comp
      (Complex.continuous_ofReal.tendsto 1)).comp hr
    rw [Complex.one_cpow] at h
    exact h
  refine hc.congr' ?_
  filter_upwards [eventually_ge_atTop (k + 1)] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hpos : (0 : ℝ) ≤ ((n - k : ℕ) : ℝ) / n := by positivity
  have hcast : ((n - k : ℕ) : ℂ) = (((((n - k : ℕ) : ℝ) / n : ℝ)) : ℂ) * (n : ℂ) := by
    rw [← Complex.ofReal_natCast n, ← Complex.ofReal_mul, div_mul_cancel₀ _ hn0,
      Complex.ofReal_natCast]
  rw [hcast, Complex.ofReal_mul_cpow hpos, mul_div_assoc, div_self (Complex.cpow_ne_zero_iff.2
      (Or.inl (Nat.cast_ne_zero.2 (by omega)))), mul_one]

/-- For fixed `k`, the coefficients `mehlerHeineCoeff α n k` tend to `(-1)ᵏ / (k! Γ(α + 1 + k))`,
the coefficient of `zᵏ` in `₀F₁(; α + 1; -z)`. -/
private theorem tendsto_mehlerHeineCoeff (α : ℂ) (k : ℕ) :
    Tendsto (fun n ↦ mehlerHeineCoeff α n k) atTop
      (𝓝 ((-1) ^ k * Complex.regularizedHGFunCoeff 0 {α + 1} k)) := by
  set s := α + k + 1
  have hE := (Complex.tendsto_ascPochhammer_eval_div_natCast_cpow_mul_factorial s).comp
    (tendsto_sub_atTop_nat k)
  have hR := tendsto_natCast_sub_cpow_div_natCast_cpow k (s - 1)
  have h := (hE.mul hR).const_mul ((-1) ^ k / (k ! : ℂ))
  rw [mul_one] at h
  convert h.congr' ?_ using 2
  · simp only [Complex.regularizedHGFunCoeff, Multiset.map_zero, Multiset.prod_zero,
      Multiset.map_singleton, Multiset.prod_singleton, s]
    ring_nf
  filter_upwards [eventually_ge_atTop (k + 1)] with n hn
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hm0 : ((n - k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hmw : ((n - k : ℕ) : ℂ) ^ (s - 1) ≠ 0 := Complex.cpow_ne_zero_iff.2 (Or.inl hm0)
  have hnw : (n : ℂ) ^ (s - 1) = (n : ℂ) ^ α * (n : ℂ) ^ k := by
    rw [show s - 1 = α + k by simp only [s]; ring, Complex.cpow_add _ _ hn0,
      Complex.cpow_natCast]
  rw [Function.comp_apply, mehlerHeineCoeff, coeff_laguerre_of_le_eq_algebraMap_mul_eval α
    (by omega : k ≤ n), Complex.cpow_neg, hnw]
  simp only [map_div₀, map_one, map_mul, map_natCast]
  field_simp
  simp only [s]

/-- From `k = ⌈‖α‖⌉₊` on, the coefficients decay at least like `1 / k!`: with
`aₙ,ₖ = mehlerHeineCoeff α n k`, `(k + 1) ‖aₙ,ₖ₊₁‖ ≤ ‖aₙ,ₖ‖`. -/
private theorem succ_mul_norm_mehlerHeineCoeff_succ_le (α : ℂ) (n : ℕ) {k : ℕ}
    (hk : ⌈‖α‖⌉₊ ≤ k) :
    (k + 1) * ‖mehlerHeineCoeff α n (k + 1)‖ ≤ ‖mehlerHeineCoeff α n k‖ := by
  rcases lt_or_ge n (k + 1) with hn | hn
  · rw [mehlerHeineCoeff, coeff_eq_zero_of_natDegree_lt ((natDegree_laguerre_le α n).trans_lt hn),
      mul_zero, zero_div, norm_zero, mul_zero]
    exact norm_nonneg _
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  -- `‖α + k + 1‖ ≥ k + 1 - ‖α‖ ≥ 1`.
  have hαk : 1 ≤ ‖α + k + 1‖ := by
    have h1 : ‖α‖ ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast hk)
    have h2 := norm_sub_le (α + k + 1) α
    rw [show α + k + 1 - α = ((k + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast] at h2
    push_cast at h2
    linarith
  -- The recurrence `(k + 1) (α + k + 1) n aₙ,ₖ₊₁ = (k - n) aₙ,ₖ`.
  have hrec : ((k + 1) * (α + k + 1) * n) * mehlerHeineCoeff α n (k + 1) =
      ((k : ℂ) - n) * mehlerHeineCoeff α n k := by
    have h := mul_coeff_laguerre_succ α n k
    simp only [mehlerHeineCoeff, pow_succ]
    field_simp
    linear_combination (n : ℂ) ^ (-α) * h
  have hnorm := congrArg norm hrec
  simp only [norm_mul] at hnorm
  have hkn : ‖(k : ℂ) - n‖ ≤ n := by
    rw [show (k : ℂ) - n = -((n - k : ℕ) : ℂ) by rw [Nat.cast_sub (by omega)]; ring, norm_neg,
      Complex.norm_natCast]
    exact_mod_cast Nat.sub_le n k
  have hk1 : ‖((k : ℂ) + 1)‖ = k + 1 := by norm_cast
  rw [hk1, Complex.norm_natCast] at hnorm
  have key : ((k : ℝ) + 1) * ‖mehlerHeineCoeff α n (k + 1)‖ * n ≤
      ‖mehlerHeineCoeff α n k‖ * n := by
    calc ((k : ℝ) + 1) * ‖mehlerHeineCoeff α n (k + 1)‖ * n
        ≤ (k + 1) * ‖α + k + 1‖ * n * ‖mehlerHeineCoeff α n (k + 1)‖ := by
          have h0 : 0 ≤ ((k : ℝ) + 1) * n * ‖mehlerHeineCoeff α n (k + 1)‖ := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hαk h0]
      _ = ‖(k : ℂ) - n‖ * ‖mehlerHeineCoeff α n k‖ := hnorm
      _ ≤ n * ‖mehlerHeineCoeff α n k‖ := by gcongr
      _ = ‖mehlerHeineCoeff α n k‖ * n := mul_comm _ _
  exact le_of_mul_le_mul_right key hnpos

/-- The coefficients `mehlerHeineCoeff α n k` are bounded by `D / k!` uniformly in `n`. -/
private theorem exists_norm_mehlerHeineCoeff_le (α : ℂ) :
    ∃ D : ℝ, ∀ n k, ‖mehlerHeineCoeff α n k‖ ≤ D / k ! := by
  set K := ⌈‖α‖⌉₊
  -- Each of the finitely many sequences `n ↦ aₙ,ₖ`, `k ≤ K`, converges, hence is bounded.
  have hC (k : ℕ) : ∃ C, ∀ n, ‖mehlerHeineCoeff α n k‖ ≤ C := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1
      (Metric.isBounded_range_of_tendsto _ (tendsto_mehlerHeineCoeff α k))
    exact ⟨C, fun n ↦ hC _ ⟨n, rfl⟩⟩
  choose C hC using hC
  set B := ∑ k ∈ range (K + 1), max (C k) 0
  have hB0 : 0 ≤ B := sum_nonneg fun k _ ↦ le_max_right _ _
  have hBk {k : ℕ} (hk : k ≤ K) (n : ℕ) : ‖mehlerHeineCoeff α n k‖ ≤ B :=
    (hC k n).trans ((le_max_left _ _).trans
      (single_le_sum (f := fun k ↦ max (C k) 0) (fun k _ ↦ le_max_right _ _)
        (mem_range.2 (Nat.lt_succ_of_le hk))))
  refine ⟨B * K !, fun n k ↦ ?_⟩
  induction k with
  | zero => simpa using (hBk (Nat.zero_le K) n).trans (le_mul_of_one_le_right hB0
      (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero K)))
  | succ k ih =>
    rcases le_or_gt (k + 1) K with hk | hk
    · refine (hBk hk n).trans ?_
      rw [le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.factorial_le hk) hB0
    · have h := succ_mul_norm_mehlerHeineCoeff_succ_le α n (k := k) (by omega)
      have hk1 : (0 : ℝ) < k + 1 := by positivity
      calc ‖mehlerHeineCoeff α n (k + 1)‖ ≤ ‖mehlerHeineCoeff α n k‖ / (k + 1) := by
            rw [le_div_iff₀ hk1]
            linarith
        _ ≤ B * K ! / k ! / (k + 1) := by gcongr
        _ = B * K ! / (k + 1)! := by
            rw [Nat.factorial_succ]
            push_cast
            field_simp

/-- **The Mehler–Heine limit of the Laguerre polynomials.** For every complex `α`,
`n^{-α} Lₙ^{(α)}(z / n) → ₀F₁(; α + 1; -z)` locally uniformly on `ℂ`, where
`₀F₁(; α + 1; -z) = ∑ₖ (-z)ᵏ / (k! Γ(α + 1 + k))` is the regularized hypergeometric function,
equal to `z^{-α/2} J_α(2√z)` where the Bessel function is defined (Ismail, Theorem 4.8.5,
(4.8.9)). -/
theorem tendstoLocallyUniformly_laguerre_mehlerHeine (α : ℂ) :
    TendstoLocallyUniformly
      (fun (n : ℕ) (z : ℂ) ↦ (n : ℂ) ^ (-α) * (laguerre α n).eval (z / n))
      (fun z ↦ Complex.regularizedHGFun 0 {α + 1} (-z)) atTop := by
  obtain ⟨D, hD⟩ := exists_norm_mehlerHeineCoeff_le α
  simp_rw [cpow_neg_mul_eval_laguerre_eq_tsum, regularizedHGFun_neg_eq_tsum]
  refine TauCeti.tendstoLocallyUniformly_tsum_mul_pow_of_dominated (tendsto_mehlerHeineCoeff α)
    (.of_forall fun n k ↦ hD n k) fun R ↦ ?_
  simpa [div_mul_eq_mul_div, mul_div_assoc] using (Real.summable_pow_div_factorial R).mul_left D

end Polynomial
