/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Star
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.Order.Antidiag.Prod
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.ProjIcc
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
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
* `TauCeti.norm_borelConv_le`: the bound `K₁ K₂ |ξ| exp (A |ξ|)` from exponential bounds on the
  segment `(0, ξ)`.
* `TauCeti.borelConv_ofReal_mul`: along a line `ℝ c`, the convolution is `c` times the
  convolution of the restrictions of `ϕ` and `ψ` to the line.
* `DifferentiableOn.borelConv`: the convolution of two functions holomorphic on an open set
  star-shaped about `0` is holomorphic there, by the compact-parameter theorem
  `TauCeti.analyticAt_integral_smul`.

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

private theorem minor_cauchyProduct_zero (a b : ℕ → ℂ) :
    minor (fun m ↦ ∑ i ∈ range (m + 1), a i * b (m - i)) 0 =
      a 0 * minor b 0 + b 0 * minor a 0 := by
  simp [sum_range_succ, mul_comm]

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

/-- **The growth of the Borel convolution.** If `‖ϕ (t ξ)‖ ≤ K₁ exp (A |t ξ|)` and
`‖ψ (t ξ)‖ ≤ K₂ exp (A |t ξ|)` for `0 < t < 1`, then
`‖borelConv ϕ ψ ξ‖ ≤ K₁ K₂ |ξ| exp (A |ξ|)`: the exponentials of the two factors multiply to
`exp (A |ξ|)` all along the segment. -/
theorem norm_borelConv_le {ϕ ψ : ℂ → ℂ} {K₁ K₂ A : ℝ} {ξ : ℂ}
    (hϕ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ‖ϕ (t * ξ)‖ ≤ K₁ * Real.exp (A * ‖(t : ℂ) * ξ‖))
    (hψ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ‖ψ (t * ξ)‖ ≤ K₂ * Real.exp (A * ‖(t : ℂ) * ξ‖)) :
    ‖borelConv ϕ ψ ξ‖ ≤ K₁ * K₂ * ‖ξ‖ * Real.exp (A * ‖ξ‖) := by
  have hhalf : (2⁻¹ : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hK₁ : 0 ≤ K₁ := by
    have := (norm_nonneg _).trans (hϕ _ hhalf)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  have hnorm : ∀ t : ℝ, 0 ≤ t → ‖(t : ℂ) * ξ‖ = t * ‖ξ‖ := fun t ht ↦ by
    rw [norm_mul, norm_real, Real.norm_of_nonneg ht]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const_ae (a := 0) (b := 1)
    (f := fun t : ℝ ↦ ξ * (ϕ (t * ξ) * ψ ((1 - t) * ξ)))
    (C := K₁ * K₂ * ‖ξ‖ * Real.exp (A * ‖ξ‖)) ?_
  · simpa [borelConv_def] using h
  filter_upwards [Measure.ae_ne volume (1 : ℝ)] with t ht1 ht
  rw [Set.uIoc_of_le zero_le_one] at ht
  have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
  have h₁ := hϕ t ht'
  have h₂ := hψ (1 - t) ⟨by linarith [ht'.2], by linarith [ht'.1]⟩
  rw [hnorm t ht'.1.le] at h₁
  rw [hnorm (1 - t) (by linarith [ht'.2])] at h₂
  push_cast at h₂
  have hexp : Real.exp (A * (t * ‖ξ‖)) * Real.exp (A * ((1 - t) * ‖ξ‖)) =
      Real.exp (A * ‖ξ‖) := by
    rw [← Real.exp_add]
    ring_nf
  calc ‖ξ * (ϕ (t * ξ) * ψ ((1 - t) * ξ))‖
      = ‖ξ‖ * (‖ϕ (t * ξ)‖ * ‖ψ ((1 - t) * ξ)‖) := by rw [norm_mul, norm_mul]
    _ ≤ ‖ξ‖ * (K₁ * Real.exp (A * (t * ‖ξ‖)) * (K₂ * Real.exp (A * ((1 - t) * ‖ξ‖)))) := by
        gcongr
    _ = K₁ * K₂ * ‖ξ‖ * (Real.exp (A * (t * ‖ξ‖)) * Real.exp (A * ((1 - t) * ‖ξ‖))) := by ring
    _ = K₁ * K₂ * ‖ξ‖ * Real.exp (A * ‖ξ‖) := by rw [hexp]

/-- **The Borel convolution along a line through `0`.** At `ξ = r c` with `r` real, the
convolution is `c` times the convolution `∫₀ʳ ϕ(u c) ψ((r - u) c) du` of the restrictions of
`ϕ` and `ψ` to the line `ℝ c`. -/
theorem borelConv_ofReal_mul (ϕ ψ : ℂ → ℂ) (r : ℝ) (c : ℂ) :
    borelConv ϕ ψ (r * c) = c * ∫ u in (0 : ℝ)..r, ϕ (u * c) * ψ ((r - u : ℝ) * c) := by
  have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
    (fun u : ℝ ↦ c * (ϕ (u * c) * ψ ((r - u : ℝ) * c))) r
  simp only [mul_zero, mul_one] at h
  rw [borelConv_def, ← intervalIntegral.integral_const_mul, ← h, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have h₁ : (t : ℂ) * (r * c) = ((r * t : ℝ) : ℂ) * c := by push_cast; ring
  have h₂ : (1 - (t : ℂ)) * (r * c) = ((r - r * t : ℝ) : ℂ) * c := by push_cast; ring
  simp only [h₁, h₂, real_smul]
  ring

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
  have hα := summable_norm_mul_pow_of_summable (fun z hz ↦ (hϕ z hz).summable) hξ
  have hβ := summable_norm_mul_pow_of_summable (fun z hz ↦ (hψ z hz).summable) hξ
  -- On the segment, `t ξ` and `(1 - t) ξ` stay in the disc, with norm at most `‖ξ‖`.
  have hmem (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
      (s : ℂ) * ξ ∈ Metric.ball (0 : ℂ) R ∧ ‖(s : ℂ) * ξ‖ ≤ ‖ξ‖ := by
    have h : ‖(s : ℂ) * ξ‖ ≤ ‖ξ‖ := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg hs0]
      exact mul_le_of_le_one_left (norm_nonneg ξ) hs1
    exact ⟨mem_ball_zero_iff.2 (h.trans_lt (mem_ball_zero_iff.1 hξ)), h⟩
  have hseg (t : ℝ) (ht : t ∈ Set.uIoc 0 1) :
      ((t : ℂ) * ξ ∈ Metric.ball (0 : ℂ) R ∧ ‖(t : ℂ) * ξ‖ ≤ ‖ξ‖) ∧
        ((1 - (t : ℂ)) * ξ ∈ Metric.ball (0 : ℂ) R ∧ ‖(1 - (t : ℂ)) * ξ‖ ≤ ‖ξ‖) := by
    rw [Set.uIoc_of_le zero_le_one] at ht
    have h₂ := hmem (1 - t) (by linarith [ht.2]) (by linarith [ht.1])
    rw [ofReal_sub, ofReal_one] at h₂
    exact ⟨hmem t ht.1.le ht.2, h₂⟩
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
    obtain ⟨⟨-, h₁⟩, -, h₂⟩ := hseg t ht
    rw [hnorm]
    gcongr
  · exact .of_forall fun t _ ↦ ((hα.mul_of_nonneg hβ (fun _ ↦ by positivity)
      fun _ ↦ by positivity).mul_left ‖ξ‖)
  · refine .of_forall fun t ht ↦ ?_
    obtain ⟨h₁, h₂⟩ := hseg t ht
    have hs := summable_mul_of_summable_norm (hϕ _ h₁.1).summable.norm (hψ _ h₂.1).summable.norm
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
  -- Insert a zero constant term so the coefficient indexed by n multiplies ξ ^ (n + 1).
  let shifted : ℕ → ℂ
    | 0 => 0
    | n + 1 => (∑ pq ∈ antidiagonal n, minor a pq.1 * minor b pq.2 * (pq.1 ! * pq.2 !)) /
        (n + 1)! * ξ ^ (n + 1)
  have h₂ : HasSum shifted (borelConv ϕ ψ ξ) := by
    -- The tail reduces definitionally to the antidiagonal series, and the initial sum is zero.
    have h := (hasSum_nat_add_iff (f := shifted) 1).1
      (hasSum_borelConv_antidiagonal hϕ hψ hξ)
    simpa only [range_one, sum_singleton, shifted, add_zero] using h
  convert h₁.add h₂ using 1
  funext m
  rcases m with _ | n
  · rw [minor_cauchyProduct_zero]
    simp only [shifted, add_zero, pow_zero, mul_one]
  · rw [minor_cauchyProduct_succ]
    dsimp only [shifted]
    ring

end TauCeti

/-- **Holomorphy of the Borel convolution.** If `ϕ` and `ψ` are holomorphic on an open set `U`
that is star-shaped about `0`, then so is `borelConv ϕ ψ`: for `ξ ∈ U` the convolution only
evaluates `ϕ` and `ψ` on the segment `[0, ξ] ⊆ U`. -/
theorem DifferentiableOn.borelConv {ϕ ψ : ℂ → ℂ} {U : Set ℂ} (hϕ : DifferentiableOn ℂ ϕ U)
    (hψ : DifferentiableOn ℂ ψ U) (hU : IsOpen U) (hU₀ : StarConvex ℝ 0 U) :
    DifferentiableOn ℂ (TauCeti.borelConv ϕ ψ) U := by
  intro ξ₀ hξ₀
  -- Clamp the integration variable to `[0, 1]`, which does not change the integral, so that the
  -- compact-parameter theorem applies with the compact set `[0, 1] ⊆ ℂ`.
  let clamp : ℝ → ℂ := fun t ↦ ((Set.projIcc 0 1 zero_le_one t : ℝ) : ℂ)
  have hclamp : Continuous clamp :=
    continuous_ofReal.comp (continuous_subtypeVal.comp continuous_projIcc)
  have hclampK (t : ℝ) : clamp t ∈ ofReal '' Set.Icc (0 : ℝ) 1 :=
    ⟨_, (Set.projIcc 0 1 zero_le_one t).property, rfl⟩
  -- The segment from `0` to `ξ₀` stays in `U`, where `ϕ` and `ψ` are analytic.
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (t : ℂ) * ξ₀ ∈ U := fun t ht ↦ by
    simpa [real_smul] using hU₀.smul_mem hξ₀ ht.1 ht.2
  have hkernel : ∀ y ∈ ofReal '' Set.Icc (0 : ℝ) 1, AnalyticAt ℂ
      (fun q : ℂ × ℂ ↦ q.1 * (ϕ (q.2 * q.1) * ψ ((1 - q.2) * q.1))) (ξ₀, y) := by
    rintro _ ⟨t, ht, rfl⟩
    have h1 : (1 - (t : ℂ)) * ξ₀ ∈ U := by
      simpa using hseg (1 - t) ⟨sub_nonneg.2 ht.2, by linarith [ht.1]⟩
    exact analyticAt_fst.mul
      ((((hϕ.analyticOnNhd hU) _ (hseg t ht)).comp_of_eq (analyticAt_snd.mul analyticAt_fst)
        rfl).mul (((hψ.analyticOnNhd hU) _ h1).comp_of_eq
          ((analyticAt_const.sub analyticAt_snd).mul analyticAt_fst) rfl))
  have h := TauCeti.analyticAt_integral_smul (μ := volume.restrict (Set.Ioc (0 : ℝ) 1)) (g := 1)
    (isCompact_Icc.image continuous_ofReal) hclamp hclampK hkernel (integrable_const _)
  refine (h.differentiableAt.congr_of_eventuallyEq (.of_forall fun ξ ↦ ?_)).differentiableWithinAt
  rw [TauCeti.borelConv_def, intervalIntegral.integral_of_le zero_le_one]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simp only [clamp, Set.projIcc_of_mem zero_le_one (Set.Ioc_subset_Icc_self ht), Pi.one_apply,
    one_smul]
