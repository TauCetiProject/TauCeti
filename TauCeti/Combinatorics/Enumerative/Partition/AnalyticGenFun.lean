/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Combinatorics.Enumerative.Partition.WeightedGenFun
import TauCeti.Combinatorics.Enumerative.Pentagonal.EulerFunction
import TauCeti.Combinatorics.Enumerative.Pentagonal.PowerSeries

/-!
# The partition generating function on the unit disc

Write `p(n)` for the number of partitions of `n`. The function `P(q) = ∑ p(n) qⁿ` is holomorphic
on the open unit disc, where it is the reciprocal of the Euler function
`φ(q) = ∏_{k ≥ 1} (1 - qᵏ)`, and it is the exponential of the Lambert series
`∑_{k ≥ 1} qᵏ / (k (1 - qᵏ))`. Estimates of that series give bounds for `P` near `0` and near
`1`, and from them the bound `p(n) ≤ exp (π √(2n/3))`.

The convergence of `P` on the whole disc needs no prior estimate of `p(n)`: the Euler function
has no zero there, so its reciprocal is holomorphic and equal to its Taylor series, whose
coefficients are determined by the formal identity `(∑ p(n) Xⁿ) ∏_{k ≥ 1} (1 - Xᵏ) = 1`.

## Main definitions

* `TauCeti.partitionGenFun`: the function `P`, with value `0` outside the open unit disc.

## Main results

* `TauCeti.hasSum_partitionGenFun`, `TauCeti.differentiableOn_partitionGenFun`: on the open unit
  disc the series converges to `P`, and `P` is holomorphic.
* `TauCeti.partitionGenFun_mul_eulerFunction`, `TauCeti.hasProd_partitionGenFun`: there
  `P(q) φ(q) = 1` and `P(q) = ∏_{k ≥ 1} (1 - qᵏ)⁻¹`.
* `TauCeti.partitionGenFun_eq_exp_tsum`: there `P(q) = exp (∑_{k ≥ 1} qᵏ / (k (1 - qᵏ)))`.
* `TauCeti.norm_partitionGenFun_le`: `‖P(q)‖ ≤ ‖P(‖q‖)‖`.
* `TauCeti.norm_partitionGenFun_sub_one_le`: `‖P(q) - 1‖ ≤ exp (‖q‖ / (1 - ‖q‖)²) - 1` on the
  open unit disc.
* `TauCeti.norm_partitionGenFun_exp_neg_le`: `‖P(e^{-t})‖ ≤ exp (π² / (6t))`.
* `TauCeti.card_partition_le_exp`: `p(n) ≤ exp (π √(2n/3))`.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Section VIII.6, equations (63) and (66), p. 575.
* B. Braams, `lean-COMB`, file `COMB/Asymptotics/HardyRamanujan/GenFun.lean`,
  <https://github.com/bjbraams/lean-COMB>, which proves the convergence of the series and its
  product formula by another route.
-/

public section

open Finset Filter Metric Real

namespace TauCeti

/-- The partition generating function `P(q) = ∑ p(n) qⁿ`, where `p(n)` is the number of
partitions of `n`. The series converges exactly for `‖q‖ < 1`; elsewhere the value is `0`. -/
noncomputable def partitionGenFun (q : ℂ) : ℂ :=
  ∑' n : ℕ, (Fintype.card n.Partition : ℂ) * q ^ n

/-- The defining series of the partition generating function. -/
theorem partitionGenFun_def (q : ℂ) :
    partitionGenFun q = ∑' n : ℕ, (Fintype.card n.Partition : ℂ) * q ^ n := by
  rw [partitionGenFun]

/-! ### Holomorphy and the Euler product -/

/-- On the open unit disc the series `∑ p(n) qⁿ` converges to the reciprocal of the Euler
function. -/
private theorem hasSum_inv_eulerFunction {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (Fintype.card n.Partition : ℂ) * q ^ n) (eulerFunction q)⁻¹ := by
  have hd : DifferentiableOn ℂ (eulerFunction : ℂ → ℂ)⁻¹ (ball 0 1) :=
    differentiableOn_eulerFunction.inv fun x hx ↦ eulerFunction_ne_zero (mem_ball_zero_iff.1 hx)
  have htaylor : taylorSeries (eulerFunction : ℂ → ℂ)⁻¹ 0 =
      Nat.Partition.partCountGenFun (1 : ℂ) := by
    rw [taylorSeries_inv analyticAt_eulerFunction_zero (by simp), taylorSeries_eulerFunction,
      eq_comm, PowerSeries.eq_inv_iff_mul_eq_one (by simp)]
    exact Nat.Partition.partCountGenFun_one_mul_pentagonalSeries ℂ
  have hana : AnalyticAt ℂ (eulerFunction : ℂ → ℂ)⁻¹ 0 :=
    analyticAt_eulerFunction_zero.inv (by simp)
  convert Complex.hasSum_taylorSeries_on_ball hd (mem_ball_zero_iff.2 hq) using 2 with n
  rw [smul_comm, ← hana.coeff_taylorSeries_eq_inv_factorial_smul_iteratedDeriv, htaylor]
  simp [Nat.Partition.coeff_partCountGenFun, mul_comm]

/-- On the open unit disc the series `∑ p(n) qⁿ` converges to the partition generating
function. -/
theorem hasSum_partitionGenFun {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (Fintype.card n.Partition : ℂ) * q ^ n) (partitionGenFun q) := by
  rw [partitionGenFun_def]
  exact (hasSum_inv_eulerFunction hq).summable.hasSum

/-- On the open unit disc the partition generating function is the reciprocal of the Euler function
`φ(q) = ∏_{k ≥ 1} (1 - qᵏ)`, in the form `P(q) φ(q) = 1`. -/
theorem partitionGenFun_mul_eulerFunction {q : ℂ} (hq : ‖q‖ < 1) :
    partitionGenFun q * eulerFunction q = 1 := by
  rw [(hasSum_partitionGenFun hq).unique (hasSum_inv_eulerFunction hq),
    inv_mul_cancel₀ (eulerFunction_ne_zero hq)]

/-- The partition generating function has no zero on the open unit disc. -/
theorem partitionGenFun_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : partitionGenFun q ≠ 0 :=
  left_ne_zero_of_mul_eq_one (partitionGenFun_mul_eulerFunction hq)

/-- **Euler's product for the partition generating function**: on the open unit disc,
`P(q) = ∏_{k ≥ 1} (1 - qᵏ)⁻¹`. -/
theorem hasProd_partitionGenFun {q : ℂ} (hq : ‖q‖ < 1) :
    HasProd (fun n : ℕ ↦ (1 - q ^ (n + 1))⁻¹) (partitionGenFun q) := by
  rw [eq_inv_of_mul_eq_one_left (partitionGenFun_mul_eulerFunction hq)]
  exact (hasProd_eulerFunction hq).inv₀ (eulerFunction_ne_zero hq)

/-- The partition generating function is holomorphic on the open unit disc. -/
theorem differentiableOn_partitionGenFun : DifferentiableOn ℂ partitionGenFun (ball 0 1) :=
  (differentiableOn_eulerFunction.inv fun _ hx ↦
    eulerFunction_ne_zero (mem_ball_zero_iff.1 hx)).congr fun _ hx ↦
      eq_inv_of_mul_eq_one_left (partitionGenFun_mul_eulerFunction (mem_ball_zero_iff.1 hx))

/-- The partition generating function takes the value `p(0) = 1` at zero. -/
@[simp]
theorem partitionGenFun_zero : partitionGenFun 0 = 1 := by
  simpa using partitionGenFun_mul_eulerFunction (q := 0) (by simp)

/-- Outside the open unit disc the series `∑ p(n) qⁿ` diverges, and the partition generating
function has the value `0`. -/
theorem partitionGenFun_eq_zero_of_one_le_norm {q : ℂ} (hq : 1 ≤ ‖q‖) : partitionGenFun q = 0 := by
  rw [partitionGenFun_def]
  refine tsum_eq_zero_of_not_summable fun h ↦ ?_
  have hterm (n : ℕ) : 1 ≤ ‖(Fintype.card n.Partition : ℂ) * q ^ n‖ := by
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    exact one_le_mul_of_one_le_of_one_le (mod_cast Fintype.card_pos) (one_le_pow₀ hq)
  exact absurd (ge_of_tendsto' h.tendsto_atTop_zero.norm hterm) (by simp)

/-! ### The real axis and domination -/

/-- On the real axis the partition generating function is the real sum `∑ p(n) xⁿ`. -/
theorem partitionGenFun_ofReal_eq_tsum (x : ℝ) :
    partitionGenFun x = (∑' n : ℕ, (Fintype.card n.Partition : ℝ) * x ^ n : ℝ) := by
  rw [partitionGenFun_def]
  push_cast
  rfl

/-- For real `x` with `|x| < 1` the series `∑ p(n) xⁿ` converges to the real part of `P(x)`. -/
theorem hasSum_partitionGenFun_ofReal {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ (Fintype.card n.Partition : ℝ) * x ^ n) (partitionGenFun x).re := by
  have hq : ‖(x : ℂ)‖ < 1 := by rwa [Complex.norm_real, norm_eq_abs]
  have hs : Summable fun n : ℕ ↦ (Fintype.card n.Partition : ℝ) * x ^ n := by
    exact_mod_cast (hasSum_partitionGenFun hq).summable
  rw [partitionGenFun_ofReal_eq_tsum, Complex.ofReal_re]
  exact hs.hasSum

/-- For `0 ≤ x < 1` every term of the series `∑ p(n) xⁿ` is at most `Re P(x)`. -/
theorem card_partition_mul_pow_le_re_partitionGenFun {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (n : ℕ) :
    (Fintype.card n.Partition : ℝ) * x ^ n ≤ (partitionGenFun x).re :=
  le_hasSum (hasSum_partitionGenFun_ofReal (by rwa [abs_of_nonneg h0])) n
    fun _ _ ↦ by positivity

/-- On `[0, 1)` the partition generating function is real and at least `1`. -/
theorem partitionGenFun_ofReal {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    (partitionGenFun x).im = 0 ∧ 1 ≤ (partitionGenFun x).re := by
  refine ⟨?_, by simpa using card_partition_mul_pow_le_re_partitionGenFun h0 h1 0⟩
  rw [partitionGenFun_ofReal_eq_tsum, Complex.ofReal_im]

/-- The modulus of the partition generating function at `q` is at most its modulus at `‖q‖`. Outside
the open unit disc both are `0`. -/
theorem norm_partitionGenFun_le (q : ℂ) :
    ‖partitionGenFun q‖ ≤ ‖partitionGenFun (‖q‖ : ℂ)‖ := by
  rcases lt_or_ge ‖q‖ 1 with hq | hq
  · refine ((hasSum_partitionGenFun hq).norm_le_of_bounded
      (hasSum_partitionGenFun_ofReal (by rwa [abs_norm])) fun n ↦ ?_).trans (Complex.re_le_norm _)
    simp
  · simp [partitionGenFun_eq_zero_of_one_le_norm hq]

/-! ### The logarithm as a Lambert series -/

/-- On the open unit disc every positive power of `q` has norm less than `1`. -/
private theorem norm_pow_succ_lt_one {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) : ‖q ^ (n + 1)‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq n.succ_ne_zero

/-- For `‖q‖ < 1` the terms of the Lambert series `∑_{k ≥ 1} qᵏ / (k (1 - qᵏ))` are bounded by the
corresponding terms at `‖q‖`. -/
private theorem norm_pow_div_mul_one_sub_pow_le {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    ‖q ^ (k + 1) / ((k + 1) * (1 - q ^ (k + 1)))‖ ≤
      ‖q‖ ^ (k + 1) / ((k + 1) * (1 - ‖q‖ ^ (k + 1))) := by
  have hlt : ‖q‖ ^ (k + 1) < 1 := norm_pow q (k + 1) ▸ norm_pow_succ_lt_one hq k
  have hden : 1 - ‖q‖ ^ (k + 1) ≤ ‖1 - q ^ (k + 1)‖ := by
    simpa using norm_sub_norm_le (1 : ℂ) (q ^ (k + 1))
  have hk : ‖(k + 1 : ℂ)‖ = k + 1 := mod_cast Complex.norm_natCast (k + 1)
  rw [norm_div, norm_mul, norm_pow, hk]
  have := sub_pos.2 hlt
  gcongr

/-- For `‖q‖ < 1` the terms of the Lambert series `∑_{k ≥ 1} qᵏ / (k (1 - qᵏ))` are bounded by those
of the geometric series with sum `‖q‖ / (1 - ‖q‖)²`. -/
private theorem norm_lambert_le_geometric {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    ‖q ^ (k + 1) / ((k + 1) * (1 - q ^ (k + 1)))‖ ≤ ‖q‖ / (1 - ‖q‖) * ‖q‖ ^ k := by
  have := sub_pos.2 hq
  have hden : 1 - ‖q‖ ≤ (k + 1) * (1 - ‖q‖ ^ (k + 1)) := by
    have hpow : ‖q‖ ^ (k + 1) ≤ ‖q‖ := pow_le_of_le_one (norm_nonneg q) hq.le k.succ_ne_zero
    nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  calc _ ≤ ‖q‖ ^ (k + 1) / ((k + 1) * (1 - ‖q‖ ^ (k + 1))) := norm_pow_div_mul_one_sub_pow_le hq k
    _ ≤ ‖q‖ ^ (k + 1) / (1 - ‖q‖) := by gcongr
    _ = ‖q‖ / (1 - ‖q‖) * ‖q‖ ^ k := by ring

/-- The geometric majorant of the Lambert series has sum `‖q‖ / (1 - ‖q‖)²`. -/
private theorem hasSum_geometric_majorant {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun k : ℕ ↦ ‖q‖ / (1 - ‖q‖) * ‖q‖ ^ k) (‖q‖ / (1 - ‖q‖) ^ 2) := by
  convert (hasSum_geometric_of_lt_one (norm_nonneg q) hq).mul_left (‖q‖ / (1 - ‖q‖)) using 1
  rw [sq, ← div_div, div_eq_mul_inv]

/-- On the open unit disc the Lambert series `∑_{k ≥ 1} qᵏ / (k (1 - qᵏ))` converges absolutely. -/
theorem summable_norm_pow_div_mul_one_sub_pow {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun k : ℕ ↦ ‖q ^ (k + 1) / ((k + 1) * (1 - q ^ (k + 1)))‖ :=
  (hasSum_geometric_majorant hq).summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_lambert_le_geometric hq)

/-- Summation of the expansions of `-log (1 - qⁿ)` by the other index. -/
private theorem hasSum_neg_log_one_sub_pow {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ -Complex.log (1 - q ^ (n + 1)))
      (∑' k : ℕ, q ^ (k + 1) / ((k + 1) * (1 - q ^ (k + 1)))) := by
  have hgeom := summable_geometric_of_lt_one (norm_nonneg q) hq
  have hsum : Summable fun x : ℕ × ℕ ↦ (q ^ (x.1 + 1)) ^ (x.2 + 1) / (x.2 + 1 : ℂ) := by
    have hmul := hgeom.mul_of_nonneg hgeom (fun _ ↦ by positivity) fun _ ↦ by positivity
    refine hmul.of_norm_bounded fun x ↦ ?_
    have hk : ‖(x.2 + 1 : ℂ)‖ = x.2 + 1 := mod_cast Complex.norm_natCast (x.2 + 1)
    rw [norm_div, hk, ← pow_mul, norm_pow, ← pow_add]
    calc _ ≤ ‖q‖ ^ ((x.1 + 1) * (x.2 + 1)) :=
          div_le_self (by positivity) (by simp)
      _ ≤ _ := pow_le_pow_of_le_one (norm_nonneg q) hq.le (by lia)
  have hrow (k : ℕ) : HasSum (fun n : ℕ ↦ (q ^ (n + 1)) ^ (k + 1) / (k + 1 : ℂ))
      (q ^ (k + 1) / ((k + 1) * (1 - q ^ (k + 1)))) := by
    convert (hasSum_geometric_of_norm_lt_one (norm_pow_succ_lt_one hq k)).mul_left
      (q ^ (k + 1) / (k + 1 : ℂ)) using 1
    · ext n
      ring
    · rw [← div_div, div_eq_mul_inv]
  have hswap : HasSum (fun x : ℕ × ℕ ↦ (q ^ (x.2 + 1)) ^ (x.1 + 1) / (x.1 + 1 : ℂ))
      (∑' x : ℕ × ℕ, (q ^ (x.1 + 1)) ^ (x.2 + 1) / (x.2 + 1 : ℂ)) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.2 hsum.hasSum
  rw [(hswap.prod_fiberwise hrow).tsum_eq]
  exact hsum.hasSum.prod_fiberwise fun n ↦
    Complex.hasSum_taylorSeries_neg_log' (norm_pow_succ_lt_one hq n)

/-- On the open unit disc the partition generating function is the exponential of a Lambert series:
`P(q) = exp (∑_{k ≥ 1} qᵏ / (k (1 - qᵏ)))`. -/
theorem partitionGenFun_eq_exp_tsum {q : ℂ} (hq : ‖q‖ < 1) :
    partitionGenFun q = Complex.exp (∑' k : ℕ, q ^ (k + 1) / ((k + 1) * (1 - q ^ (k + 1)))) := by
  refine (hasProd_partitionGenFun hq).unique ?_
  convert (hasSum_neg_log_one_sub_pow hq).cexp using 2 with n
  have hne : 1 - q ^ (n + 1) ≠ 0 := fun h ↦ by
    have hone := norm_pow_succ_lt_one hq n
    simp [← sub_eq_zero.1 h] at hone
  rw [Function.comp_apply, Complex.exp_neg, Complex.exp_log hne]

/-! ### Elementary bounds -/

/-- The partition generating function is close to `1` near `0`: for `‖q‖ < 1`,
`‖P(q) - 1‖ ≤ exp (‖q‖ / (1 - ‖q‖)²) - 1`. -/
theorem norm_partitionGenFun_sub_one_le {q : ℂ} (hq : ‖q‖ < 1) :
    ‖partitionGenFun q - 1‖ ≤ exp (‖q‖ / (1 - ‖q‖) ^ 2) - 1 := by
  have hS := tsum_of_norm_bounded (hasSum_geometric_majorant hq) (norm_lambert_le_geometric hq)
  rw [partitionGenFun_eq_exp_tsum hq]
  refine le_trans ?_ (sub_le_sub_right (exp_le_exp.2 hS) 1)
  simpa using Complex.norm_exp_sub_sum_le_exp_norm_sub_sum _ 1

/-- **The elementary bound on the real axis**: `‖P(e^{-t})‖ ≤ exp (π² / (6t))`. For `t ≤ 0` the left
side is `0`. -/
theorem norm_partitionGenFun_exp_neg_le (t : ℝ) :
    ‖partitionGenFun (exp (-t))‖ ≤ exp (π ^ 2 / (6 * t)) := by
  have hnorm : ‖(exp (-t) : ℂ)‖ = exp (-t) := Complex.norm_of_nonneg (exp_nonneg _)
  rcases le_or_gt t 0 with ht | ht
  · rw [partitionGenFun_eq_zero_of_one_le_norm, norm_zero]
    · positivity
    · rwa [hnorm, one_le_exp_iff, neg_nonneg]
  have hq : ‖(exp (-t) : ℂ)‖ < 1 := by rwa [hnorm, exp_lt_one_iff, neg_lt_zero]
  have hzeta : HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2 * t⁻¹) (π ^ 2 / (6 * t)) := by
    convert ((hasSum_nat_add_iff' 1).2 hasSum_zeta_two).mul_right t⁻¹ using 1
    · simp
    · rw [sum_range_one, Nat.cast_zero, zero_pow two_ne_zero, div_zero, sub_zero, ← div_div,
        div_eq_mul_inv _ t]
  rw [partitionGenFun_eq_exp_tsum hq]
  refine (Complex.norm_exp_le_exp_norm _).trans
    (exp_le_exp.2 (tsum_of_norm_bounded hzeta fun k ↦ ?_))
  refine (norm_pow_div_mul_one_sub_pow_le hq k).trans ?_
  have hkt : 0 < (k + 1) * t := by positivity
  have hlt : exp (-((k + 1) * t)) < 1 := exp_lt_one_iff.2 (neg_lt_zero.2 hkt)
  have hmain : (k + 1) * t * exp (-((k + 1) * t)) ≤ 1 - exp (-((k + 1) * t)) := by
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp ((k + 1) * t))
      (exp_nonneg (-((k + 1) * t)))
    rw [← exp_add, add_neg_cancel, exp_zero] at h
    linarith
  have hpow : exp (-t) ^ (k + 1) = exp (-((k + 1) * t)) := by
    rw [← exp_natCast_mul]
    push_cast
    ring_nf
  have := sub_pos.2 hlt
  rw [hnorm, hpow, one_div_mul_eq_div, inv_eq_one_div, div_div, div_le_div_iff₀ (by positivity)
    (by positivity)]
  nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]

/-- **The saddle-point bound for the partition numbers**: `p(n) ≤ exp (π √(2n/3))` for every `n`,
with equality at `n = 0`. -/
theorem card_partition_le_exp (n : ℕ) :
    (Fintype.card n.Partition : ℝ) ≤ exp (π * √(2 * n / 3)) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  set s := √(2 * n / 3)
  have hs0 : 0 < s := by positivity
  have hs2 : s ^ 2 = 2 * n / 3 := sq_sqrt (by positivity)
  -- The exponent `π² / (6t) + n t` is least at `t = π / (3s)`.
  set t := π / (3 * s) with ht
  have ht0 : 0 < t := by positivity
  have h := (card_partition_mul_pow_le_re_partitionGenFun (exp_nonneg (-t))
    (exp_lt_one_iff.2 (neg_lt_zero.2 ht0)) n).trans
      ((Complex.re_le_norm _).trans (norm_partitionGenFun_exp_neg_le t))
  rw [← exp_natCast_mul, ← le_div_iff₀ (exp_pos _), ← exp_sub] at h
  convert h using 2
  have hn' : (n : ℝ) = 3 * s ^ 2 / 2 := by linarith
  rw [hn', ht]
  field_simp
  ring

end TauCeti
