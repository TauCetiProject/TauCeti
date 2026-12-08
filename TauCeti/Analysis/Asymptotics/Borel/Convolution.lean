/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.Order.Antidiag.Prod
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Beta.Complex

/-!
# Minors and the Borel convolution

The *minor* of a formal power series `∑ aₙ xⁿ` is the series `∑ a_{n+1} ξⁿ / n!`: its formal
Borel transform of level one, `xⁿ⁺¹ ↦ ξⁿ / n!`, with the constant term `a₀` left out. The
*convolution* of two functions of `ξ` along the segment from `0` to `ξ` is
`(ϕ ∗ ψ)(ξ) = ∫₀^ξ ϕ(η) ψ(ξ - η) dη`, written here as the integral over `t ∈ [0, 1]` of
`ξ ϕ(t ξ) ψ((1 - t) ξ)`.

The Borel transform turns products into convolutions. For power series this is the coefficient
identity `∫₀¹ tᵖ (1 - t)^q dt = p! q! / (p + q + 1)!`: if `∑ αₙ ξⁿ` and `∑ βₙ ξⁿ` converge to
`ϕ` and `ψ` on a disc, then `ϕ ∗ ψ` is the sum there of the series with coefficient
`∑_{p + q = n} α_p β_q p! q! / (n + 1)!` at `ξⁿ⁺¹`. Consequently, if the minors of `a` and `b`
converge to `ϕ` and `ψ` on a disc, the minor of the Cauchy product of `a` and `b` converges
there to `a₀ ψ + b₀ ϕ + ϕ ∗ ψ`.

## Main definitions

* `TauCeti.minor a`: the coefficients `a (n + 1) / n!` of the minor of `∑ aₙ xⁿ`.
* `TauCeti.borelConv ϕ ψ`: the convolution `ξ ↦ ∫ t in 0..1, ξ * (ϕ (t * ξ) * ψ ((1 - t) * ξ))`.

## Main results

* `TauCeti.hasSum_borelConv`, `TauCeti.hasSum_borelConv_antidiagonal`: the convolution of the
  sums of two power series on a disc, as the sum of a double series and as a power series.
* `TauCeti.hasSum_minor_mul`: the minor of a Cauchy product converges to
  `a 0 * ψ ξ + b 0 * ϕ ξ + borelConv ϕ ψ ξ`.
* `TauCeti.borelConv_comm`: the convolution is commutative.

## References

* E. Delabaere, *Divergent Series, Summability and Resurgence III. Resurgent Methods and the
  First Painlevé Equation*, Lecture Notes in Mathematics 2155, Springer, 2016, Definitions 3.4
  and 3.5 and Proposition 3.4, p. 38.
* M. Loday-Richaud, *Divergent Series, Summability and Resurgence II. Simple and Multiple
  Summability*, Lecture Notes in Mathematics 2154, Springer, 2016, Definition 5.3.1,
  pp. 145–146, and p. 147.
-/

public section

open scoped Nat
open MeasureTheory Finset Complex

namespace TauCeti

/-! ### Minors -/

/-- The minor of the formal power series `∑ aₙ xⁿ`: the coefficient sequence `a (n + 1) / n!` of
its formal Borel transform `xⁿ⁺¹ ↦ ξⁿ / n!`, without the constant term. -/
noncomputable def minor (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  a (n + 1) / n !

theorem minor_def (a : ℕ → ℂ) (n : ℕ) : minor a n = a (n + 1) / n ! := (rfl)

@[simp]
theorem minor_zero (a : ℕ → ℂ) : minor a 0 = a 1 := by
  rw [minor_def, Nat.factorial_zero, Nat.cast_one, div_one]

/-- The minor of the Cauchy product of `a` and `b` at a positive index: the two terms with the
constant coefficients `a 0` and `b 0`, and the convolution of the minors of `a` and `b`. -/
private theorem minor_cauchyProduct_succ (a b : ℕ → ℂ) (n : ℕ) :
    minor (fun m ↦ ∑ i ∈ range (m + 1), a i * b (m - i)) (n + 1) =
      a 0 * minor b (n + 1) + b 0 * minor a (n + 1) +
        (∑ pq ∈ antidiagonal n, minor a pq.1 * minor b pq.2 * (pq.1 ! * pq.2 !)) / (n + 1)! := by
  have hsum : ∑ pq ∈ antidiagonal n, minor a pq.1 * minor b pq.2 * (pq.1 ! * pq.2 !) =
      ∑ k ∈ range (n + 1), a (k + 1) * b (n + 2 - (k + 1)) := by
    rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk' : n + 2 - (k + 1) = n - k + 1 := by have := mem_range.1 hk; omega
    have h₁ : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
    have h₂ : ((n - k)! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    rw [hk', minor_def, minor_def]
    field_simp
  rw [hsum, minor_def, minor_def, minor_def, sum_range_succ, sum_range_succ']
  simp only [Nat.sub_self, Nat.sub_zero]
  field_simp
  ring

/-! ### The convolution -/

/-- The convolution `(ϕ ∗ ψ)(ξ) = ∫₀^ξ ϕ(η) ψ(ξ - η) dη` along the segment from `0` to `ξ`,
parametrised by `η = t ξ` with `t ∈ [0, 1]`. It is `0` where the integrand is not integrable. -/
noncomputable def borelConv (ϕ ψ : ℂ → ℂ) (ξ : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, ξ * (ϕ (t * ξ) * ψ ((1 - t) * ξ))

theorem borelConv_def (ϕ ψ : ℂ → ℂ) (ξ : ℂ) :
    borelConv ϕ ψ ξ = ∫ t in (0 : ℝ)..1, ξ * (ϕ (t * ξ) * ψ ((1 - t) * ξ)) := (rfl)

@[simp]
theorem borelConv_apply_zero (ϕ ψ : ℂ → ℂ) : borelConv ϕ ψ 0 = 0 := by
  simp only [borelConv_def, zero_mul, intervalIntegral.integral_zero]

/-- The convolution is commutative. -/
theorem borelConv_comm (ϕ ψ : ℂ → ℂ) (ξ : ℂ) : borelConv ϕ ψ ξ = borelConv ψ ϕ ξ := by
  -- Substitute `t ↦ 1 - t`.
  have h := intervalIntegral.integral_comp_sub_left
    (fun t : ℝ ↦ ξ * (ψ (t * ξ) * ϕ ((1 - t) * ξ))) (a := 0) (b := 1) 1
  simp only [ofReal_sub, ofReal_one, sub_sub_cancel, sub_self, sub_zero] at h
  rw [borelConv_def, borelConv_def, ← h]
  exact intervalIntegral.integral_congr fun t _ ↦ by rw [mul_comm (ψ _)]

/-- A power series that converges on the disc of radius `R` converges absolutely there. -/
private theorem summable_norm_mul_pow_of_hasSum {α : ℕ → ℂ} {ϕ : ℂ → ℂ} {R : ℝ}
    (hϕ : ∀ ξ ∈ Metric.ball (0 : ℂ) R, HasSum (fun n ↦ α n * ξ ^ n) (ϕ ξ)) {ξ : ℂ}
    (hξ : ξ ∈ Metric.ball (0 : ℂ) R) : Summable fun n ↦ ‖α n‖ * ‖ξ‖ ^ n := by
  rw [mem_ball_zero_iff] at hξ
  -- Compare with the series at the real point `(‖ξ‖ + R) / 2` of the disc.
  have hw₀ : 0 ≤ (‖ξ‖ + R) / 2 := by linarith [norm_nonneg ξ]
  have hw : (((‖ξ‖ + R) / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hw₀]
    linarith
  have h := summable_powerSeries_of_norm_lt (z := ξ)
    (hϕ _ hw).summable.hasSum.tendsto_sum_nat.cauchySeq
    (by rw [norm_real, Real.norm_of_nonneg hw₀]; linarith)
  simpa only [norm_mul, norm_pow] using h.norm

/-- The convolution integrand of two monomials, integrated over the segment. -/
private theorem integral_mul_pow_mul_pow (c d ξ : ℂ) (p q : ℕ) :
    ∫ t in (0 : ℝ)..1, ξ * (c * ((t : ℂ) * ξ) ^ p * (d * ((1 - (t : ℂ)) * ξ) ^ q)) =
      c * d * ξ ^ (p + q + 1) * (p ! * q ! / (p + q + 1)!) := by
  rw [← integral_pow_mul_one_sub_pow, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun t _ ↦ by simp only [mul_pow]; ring

/-- **The convolution of two power series, as a double series.** If `∑ αₙ ξⁿ` and `∑ βₙ ξⁿ`
converge to `ϕ` and `ψ` on the disc of radius `R`, then on that disc the convolution of `ϕ` and
`ψ` is the sum over `(p, q)` of `α_p β_q ξ^(p + q + 1) p! q! / (p + q + 1)!`. -/
theorem hasSum_borelConv {α β : ℕ → ℂ} {ϕ ψ : ℂ → ℂ} {R : ℝ}
    (hϕ : ∀ ξ ∈ Metric.ball (0 : ℂ) R, HasSum (fun n ↦ α n * ξ ^ n) (ϕ ξ))
    (hψ : ∀ ξ ∈ Metric.ball (0 : ℂ) R, HasSum (fun n ↦ β n * ξ ^ n) (ψ ξ)) {ξ : ℂ}
    (hξ : ξ ∈ Metric.ball (0 : ℂ) R) :
    HasSum (fun pq : ℕ × ℕ ↦ α pq.1 * β pq.2 * ξ ^ (pq.1 + pq.2 + 1) *
      (pq.1 ! * pq.2 ! / (pq.1 + pq.2 + 1)!)) (borelConv ϕ ψ ξ) := by
  have hα := summable_norm_mul_pow_of_hasSum hϕ hξ
  have hβ := summable_norm_mul_pow_of_hasSum hψ hξ
  -- On the segment, `s ξ` stays in the disc, with norm at most `‖ξ‖`.
  have hmem (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
      (s : ℂ) * ξ ∈ Metric.ball (0 : ℂ) R ∧ ‖(s : ℂ) * ξ‖ ≤ ‖ξ‖ := by
    have h : ‖(s : ℂ) * ξ‖ ≤ ‖ξ‖ := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg hs0]
      exact mul_le_of_le_one_left (norm_nonneg ξ) hs1
    exact ⟨mem_ball_zero_iff.2 (h.trans_lt (mem_ball_zero_iff.1 hξ)), h⟩
  have hnorm (c d z₁ z₂ : ℂ) (p q : ℕ) : ‖ξ * (c * z₁ ^ p * (d * z₂ ^ q))‖ =
      ‖ξ‖ * (‖c‖ * ‖z₁‖ ^ p * (‖d‖ * ‖z₂‖ ^ q)) := by
    simp only [norm_mul, norm_pow]
  -- Integrate the double series of the integrand term by term, by dominated convergence.
  simp only [← integral_mul_pow_mul_pow]
  rw [borelConv_def]
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun pq _ ↦ ‖ξ‖ * (‖α pq.1‖ * ‖ξ‖ ^ pq.1 * (‖β pq.2‖ * ‖ξ‖ ^ pq.2)))
    (fun pq ↦ Continuous.aestronglyMeasurable (by fun_prop)) (fun pq ↦ ?_) ?_
    intervalIntegrable_const ?_
  · refine .of_forall fun t ht ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    have h₁ := (hmem t ht.1.le ht.2).2
    have h₂ := (hmem (1 - t) (by linarith [ht.2]) (by linarith [ht.1])).2
    rw [ofReal_sub, ofReal_one] at h₂
    rw [hnorm]
    gcongr
  · exact .of_forall fun t _ ↦ ((hα.mul_of_nonneg hβ (fun _ ↦ by positivity)
      fun _ ↦ by positivity).mul_left ‖ξ‖)
  · refine .of_forall fun t ht ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    have h₁ := hmem t ht.1.le ht.2
    have h₂ := hmem (1 - t) (by linarith [ht.2]) (by linarith [ht.1])
    rw [ofReal_sub, ofReal_one] at h₂
    have hs := summable_mul_of_summable_norm (f := fun n ↦ α n * ((t : ℂ) * ξ) ^ n)
      (g := fun n ↦ β n * ((1 - (t : ℂ)) * ξ) ^ n)
      (.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
        rw [norm_mul, norm_pow]; gcongr; exact h₁.2) hα)
      (.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
        rw [norm_mul, norm_pow]; gcongr; exact h₂.2) hβ)
    exact ((hϕ _ h₁.1).mul (hψ _ h₂.1) hs).mul_left ξ

/-- **The convolution of two power series, as a power series.** If `∑ αₙ ξⁿ` and `∑ βₙ ξⁿ`
converge to `ϕ` and `ψ` on the disc of radius `R`, then on that disc the convolution of `ϕ` and
`ψ` is the sum of the power series with coefficient `∑_{p + q = n} α_p β_q p! q! / (n + 1)!` at
`ξ ^ (n + 1)`. -/
theorem hasSum_borelConv_antidiagonal {α β : ℕ → ℂ} {ϕ ψ : ℂ → ℂ} {R : ℝ}
    (hϕ : ∀ ξ ∈ Metric.ball (0 : ℂ) R, HasSum (fun n ↦ α n * ξ ^ n) (ϕ ξ))
    (hψ : ∀ ξ ∈ Metric.ball (0 : ℂ) R, HasSum (fun n ↦ β n * ξ ^ n) (ψ ξ)) {ξ : ℂ}
    (hξ : ξ ∈ Metric.ball (0 : ℂ) R) :
    HasSum (fun n : ℕ ↦ (∑ pq ∈ antidiagonal n, α pq.1 * β pq.2 * (pq.1 ! * pq.2 !)) /
      (n + 1)! * ξ ^ (n + 1)) (borelConv ϕ ψ ξ) := by
  -- Sum the double series along the antidiagonals.
  have h := ((Equiv.hasSum_iff Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd).2
    (hasSum_borelConv hϕ hψ hξ)).sigma fun n ↦ hasSum_fintype _
  simp only [Function.comp_apply, HasAntidiagonal.sigmaAntidiagonalEquivProd_apply,
    Finset.sum_coe_sort (antidiagonal _) fun pq : ℕ × ℕ ↦
      α pq.1 * β pq.2 * ξ ^ (pq.1 + pq.2 + 1) * (pq.1 ! * pq.2 ! / (pq.1 + pq.2 + 1)!)] at h
  convert h using 1
  funext n
  rw [sum_div, sum_mul]
  refine sum_congr rfl fun pq hpq ↦ ?_
  rw [mem_antidiagonal.1 hpq]
  ring

/-- **The minor of a product.** If the minors of `a` and `b` converge to `ϕ` and `ψ` on the disc
of radius `R`, then the minor of the Cauchy product of `a` and `b` converges on that disc to
`a 0 * ψ ξ + b 0 * ϕ ξ + borelConv ϕ ψ ξ`: the convolution of the minors, and the two terms
with the constant coefficients. -/
theorem hasSum_minor_mul {a b : ℕ → ℂ} {ϕ ψ : ℂ → ℂ} {R : ℝ}
    (hϕ : ∀ ξ ∈ Metric.ball (0 : ℂ) R, HasSum (fun n ↦ minor a n * ξ ^ n) (ϕ ξ))
    (hψ : ∀ ξ ∈ Metric.ball (0 : ℂ) R, HasSum (fun n ↦ minor b n * ξ ^ n) (ψ ξ)) :
    ∀ ξ ∈ Metric.ball (0 : ℂ) R,
      HasSum (fun n ↦ minor (fun m ↦ ∑ i ∈ Finset.range (m + 1), a i * b (m - i)) n * ξ ^ n)
        (a 0 * ψ ξ + b 0 * ϕ ξ + borelConv ϕ ψ ξ) := by
  intro ξ hξ
  have h₁ := ((hψ ξ hξ).mul_left (a 0)).add ((hϕ ξ hξ).mul_left (b 0))
  -- The convolution series starts at `ξ ^ 1`: shift it by one index.
  have h₂ := (hasSum_nat_add_iff (f := fun m : ℕ ↦ if m = 0 then 0 else
      (∑ pq ∈ antidiagonal (m - 1), minor a pq.1 * minor b pq.2 * (pq.1 ! * pq.2 !)) /
        ((m - 1 : ℕ) + 1)! * ξ ^ (m - 1 + 1)) 1).1
    (by simpa using hasSum_borelConv_antidiagonal hϕ hψ hξ)
  simp only [range_one, sum_singleton, ite_true, add_zero] at h₂
  convert h₁.add h₂ using 1
  funext m
  rcases m with _ | n
  · simp [minor_def, sum_range_succ]
    ring
  · rw [minor_cauchyProduct_succ]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    ring

end TauCeti
