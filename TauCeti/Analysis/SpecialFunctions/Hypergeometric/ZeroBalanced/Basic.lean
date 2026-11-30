/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import TauCeti.Analysis.Complex.Conformal.Continuation.Log
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Complex.NegNatTopology
import TauCeti.Analysis.Complex.UpperLogContinuity
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Digamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Digamma.Bounds
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Ordinary.Bounds
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Limits
import TauCeti.Data.Nat.Cast.Basic

/-!
# The zero-balanced hypergeometric logarithmic series

Specializing DLMF 15.8.10 to `m = 0` and `b = a`—which uses Olver's regularized hypergeometric
function `𝐅` from DLMF 15.2.2, so multiplying by `Γ(2a)` recovers the ordinary function from
DLMF 15.2.1—gives `TauCeti.zeroBalancedSeries a x`,
`Γ(2a) / Γ(a)² * ∑' k, (a)_k² / (k!)² * x^k * (-log x + 2(ψ(k + 1) - ψ(k + a)))`, written with
Mathlib's principal logarithm `Complex.log`, together with its `k ≥ 1` inner tail
`TauCeti.zeroBalancedTail`:

* `zeroBalancedSeries` and `zeroBalancedTail` are analytic on `Metric.ball 0 1 ∩ Complex.slitPlane`,
  analytic in `a` away from `2a ∈ -ℕ` (resp. `a ∈ -ℕ_{≥1}`) for `‖x‖ < 1` (with prefactor
  analyticity `TauCeti.analyticAt_Gamma_two_mul_div_Gamma_sq` and
  `TauCeti.analyticOnNhd_Gamma_two_mul_div_Gamma_sq`),
  `zeroBalancedTail a` is continuous at `0` (`TauCeti.continuousAt_zeroBalancedTail_zero`), and on
  `0 < ‖x‖ < 1` with `0 ≤ x.im` (in particular along the nonzero real diameter)
  `zeroBalancedSeries` equals its limit from `{z | 0 < z.im}`.
* Splitting off `k = 0` writes `zeroBalancedSeries a x` on `‖x‖ < 1` as
  `Γ(2a) / Γ(a)² * (-log x - 2γ - 2ψ(a) + zeroBalancedTail a x)`.
* Replacing `Complex.log x` by an arbitrary logarithm `L` gives the shifted `HasSum` identities
  `TauCeti.hasSum_zeroBalancedSeries_of_log` and `TauCeti.hasSum_zeroBalancedTail_of_log`, and
  analytic continuation once positively around `circleMap 0 r` (`0 < r < 1`) yields the shifted
  branch (`TauCeti.exists_isAnalyticContinuationAlong_zeroBalancedSeries_circleMap` and
  `TauCeti.isAnalyticContinuationAlong_zeroBalancedSeries_circleMap_eventuallyEq`).

Uniform `O(‖x‖(1 + ‖log x‖) / (1 - ‖x‖))` bounds on `zeroBalancedTail` and its `a`-derivatives are
proved in `TauCeti.Analysis.SpecialFunctions.Hypergeometric.ZeroBalanced.Bounds`, and the lens
identity with `₂F₁(a, a; 2a; 1 - x)` is proved in
`TauCeti.Analysis.SpecialFunctions.Hypergeometric.ZeroBalanced.Connection`.

## References

* F. Calegari, V. Dimitrov and Y. Tang (CDT), *The unbounded denominators conjecture*,
  J. Amer. Math. Soc. 38 (2025), Lemma 5.1.20 (p. 672) and Lemma 5.2.9 (p. 676).
* [NIST DLMF, 15.8.10](https://dlmf.nist.gov/15.8.E10), [15.2.1](https://dlmf.nist.gov/15.2.E1),
  [15.2.2](https://dlmf.nist.gov/15.2.E2).
-/

public section

open Complex Filter Metric Set
open scoped ENNReal Nat Real Topology

namespace TauCeti

/-! ### Definitions and basic series properties -/

private noncomputable def zeroBalancedTerm (a x : ℂ) (k : ℕ) : ℂ :=
  ordinaryHypergeometricCoefficient a a 1 k * x ^ k *
    (-Complex.log x + 2 * (Complex.digamma (k + 1) - Complex.digamma (k + a)))

/-- The zero-balanced hypergeometric series at parameter `a`, using Mathlib's principal logarithm:
`Γ(2a) / Γ(a)² · ∑' k, (a)_k² / (k!)² · x^k · (-log x + 2(ψ(k + 1) - ψ(k + a)))`
(CDT Lemma 5.1.20; DLMF 15.8.10 at `m = 0` and `b = a`).

The inner `tsum` is guaranteed to converge absolutely on the open unit disc `‖x‖ < 1` (giving the
logarithmic representation on `0 < ‖x‖ < 1`, and reducing to the `k = 0` term at `x = 0` where
`Complex.log 0 = 0`). Values on the boundary `‖x‖ = 1` and outside `Metric.ball 0 1`, as well as at
poles of `Gamma` or `digamma`, use the same defining series with Lean's `tsum` convention returning
`0` whenever a series is not summable. -/
noncomputable def zeroBalancedSeries (a x : ℂ) : ℂ :=
  Complex.Gamma (2 * a) / Complex.Gamma a ^ 2 * ∑' k : ℕ, zeroBalancedTerm a x k

/-- Unfolding lemma for `zeroBalancedSeries`. -/
theorem zeroBalancedSeries_def (a x : ℂ) :
    zeroBalancedSeries a x =
      Complex.Gamma (2 * a) / Complex.Gamma a ^ 2 *
        ∑' k : ℕ, ordinaryHypergeometricCoefficient a a 1 k * x ^ k *
          (-Complex.log x + 2 * (Complex.digamma (k + 1) - Complex.digamma (k + a))) :=
  (rfl)

/-- The `k ≥ 1` inner tail of `zeroBalancedSeries`, indexed by `k ↦ k + 1` without the Gamma
prefactor. -/
noncomputable def zeroBalancedTail (a x : ℂ) : ℂ :=
  ∑' k : ℕ, zeroBalancedTerm a x (k + 1)

/-- Unfolding lemma for `zeroBalancedTail`. -/
theorem zeroBalancedTail_def (a x : ℂ) :
    zeroBalancedTail a x =
      ∑' k : ℕ, ordinaryHypergeometricCoefficient a a 1 (k + 1) * x ^ (k + 1) *
        (-Complex.log x + 2 *
          (Complex.digamma ((k + 1 : ℕ) + 1) - Complex.digamma ((k + 1 : ℕ) + a))) := (rfl)

/-- Every term of `zeroBalancedTail` carries a positive power of `x`, so the tail vanishes at `0`.
-/
@[simp]
theorem zeroBalancedTail_zero_right (a : ℂ) : zeroBalancedTail a 0 = 0 := by
  simp [zeroBalancedTail, zeroBalancedTerm]

/-- At `a = 0`, every Pochhammer factor `(0)_(k + 1)` vanishes, so `zeroBalancedTail 0 x = 0`. -/
@[simp]
theorem zeroBalancedTail_zero_left (x : ℂ) : zeroBalancedTail 0 x = 0 := by
  simp [zeroBalancedTail, zeroBalancedTerm, ordinaryHypergeometricCoefficient,
    ascPochhammer_succ_left]

/-- At `a = 0`, the prefactor `Γ(0) / Γ(0)²` vanishes, so `zeroBalancedSeries 0 x = 0`. -/
@[simp]
theorem zeroBalancedSeries_zero_left (x : ℂ) : zeroBalancedSeries 0 x = 0 := by
  simp [zeroBalancedSeries]

/-- At `x = 0`, only the `k = 0` term of `zeroBalancedSeries` survives, giving
`Γ(2a) / Γ(a)² * (2 * (ψ(1) - ψ(a)))`. -/
@[simp]
theorem zeroBalancedSeries_zero_right (a : ℂ) :
    zeroBalancedSeries a 0 =
      Complex.Gamma (2 * a) / Complex.Gamma a ^ 2 *
        (2 * (Complex.digamma 1 - Complex.digamma a)) := by
  simp only [zeroBalancedSeries, zeroBalancedTerm, Complex.log_zero, neg_zero, zero_add]
  rw [tsum_eq_single 0 fun k hk ↦ by simp [zero_pow hk]]
  simp

private theorem norm_coeff_mul_two_mul_digamma_sub_le {b : ℂ} {R : ℝ} (hb : ‖b‖ ≤ R)
    {k : ℕ} (hk : ⌈R⌉₊ + 1 ≤ k) :
    ‖ordinaryHypergeometricCoefficient b b 1 k *
        (2 * (Complex.digamma (k + 1) - Complex.digamma (k + b)))‖ ≤
      2 * (1 + R) * (Real.pi ^ 2 / 6) * (Ring.multichoose R k) ^ 2 := by
  have hdig := Complex.norm_digamma_add_one_sub_digamma_add_le (z := (k : ℂ)) (b := b) hb (by
    simp only [natCast_re]
    linarith [Nat.le_ceil R, (by exact_mod_cast hk : (⌈R⌉₊ : ℝ) + 1 ≤ k)])
  have hdig2 : ‖(2 : ℂ) * (Complex.digamma (k + 1) - Complex.digamma (k + b))‖ ≤
      2 * (1 + R) * (Real.pi ^ 2 / 6) := by
    rw [norm_mul, Complex.norm_ofNat]
    exact (mul_le_mul_of_nonneg_left hdig zero_le_two).trans_eq (by ring)
  have hc : ‖ordinaryHypergeometricCoefficient b b 1 k‖ ≤ (Ring.multichoose R k) ^ 2 :=
    (norm_ordinaryHypergeometricCoefficient_one_le hb hb k).trans_eq (sq _).symm
  rw [norm_mul]
  exact (mul_le_mul hc hdig2 (norm_nonneg _) (by positivity)).trans_eq (by ring)

private theorem norm_zeroBalancedTerm_le {b x : ℂ} {R : ℝ} (hb : ‖b‖ ≤ R)
    {k : ℕ} (hk : ⌈R⌉₊ + 1 ≤ k) :
    ‖zeroBalancedTerm b x k‖ ≤
      (‖Complex.log x‖ + 2 * (1 + R) * (Real.pi ^ 2 / 6)) *
        ((Ring.multichoose R k) ^ 2 * ‖x‖ ^ k) := by
  have hc : ‖ordinaryHypergeometricCoefficient b b 1 k‖ ≤ (Ring.multichoose R k) ^ 2 :=
    (norm_ordinaryHypergeometricCoefficient_one_le hb hb k).trans_eq (sq _).symm
  have hdig := norm_coeff_mul_two_mul_digamma_sub_le hb hk
  have hterm : zeroBalancedTerm b x k =
      ordinaryHypergeometricCoefficient b b 1 k * (-Complex.log x) * x ^ k +
        ordinaryHypergeometricCoefficient b b 1 k *
          (2 * (Complex.digamma (k + 1) - Complex.digamma (k + b))) * x ^ k := by
    dsimp [zeroBalancedTerm]; ring
  rw [hterm]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖ordinaryHypergeometricCoefficient b b 1 k * (-Complex.log x) * x ^ k‖ ≤
      (Ring.multichoose R k) ^ 2 * ‖Complex.log x‖ * ‖x‖ ^ k := by
    rw [norm_mul, norm_mul, norm_neg, norm_pow]; gcongr
  have h2 : ‖ordinaryHypergeometricCoefficient b b 1 k *
        (2 * (Complex.digamma (k + 1) - Complex.digamma (k + b))) * x ^ k‖ ≤
      2 * (1 + R) * (Real.pi ^ 2 / 6) * (Ring.multichoose R k) ^ 2 * ‖x‖ ^ k := by
    rw [norm_mul, norm_pow]; gcongr
  exact (add_le_add h1 h2).trans_eq (by ring)

/-- For every `a : ℂ`, the digamma-weighted scalar formal power series has radius of convergence
at least `1`. -/
theorem one_le_radius_zeroBalancedDigammaSeries (a : ℂ) :
    1 ≤ (FormalMultilinearSeries.ofScalars ℂ fun k : ℕ ↦
      ordinaryHypergeometricCoefficient a a 1 k *
        (2 * (Complex.digamma (k + 1) - Complex.digamma (k + a)))).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
  rw [ENNReal.coe_lt_one_iff] at hr
  let R := max ‖a‖ 1
  refine FormalMultilinearSeries.le_radius_ofScalars_of_eventually_le
    ((hasSum_multichoose_sq_mul_pow R (x := (r : ℝ))
      (by simpa [abs_of_nonneg r.coe_nonneg] using NNReal.coe_lt_one.mpr hr)).summable.mul_left
      (2 * (1 + R) * (Real.pi ^ 2 / 6))) ?_
  filter_upwards [eventually_ge_atTop (⌈R⌉₊ + 1)] with k hk
  exact (mul_le_mul_of_nonneg_right
    (norm_coeff_mul_two_mul_digamma_sub_le (le_max_left ‖a‖ 1) hk)
    (pow_nonneg r.coe_nonneg k)).trans_eq (by ring)

/-- On the open unit disc, the digamma-weighted component series in
`zeroBalancedSeries_eq_log_mul_add` is summable. -/
theorem summable_zeroBalancedSeries_digamma (a : ℂ) {x : ℂ} (hx : ‖x‖ < 1) :
    Summable fun k : ℕ ↦
      ordinaryHypergeometricCoefficient a a 1 k *
        (2 * (Complex.digamma (k + 1) - Complex.digamma (k + a))) * x ^ k := by
  have hx_r : ‖x‖ₑ < (FormalMultilinearSeries.ofScalars ℂ fun k : ℕ ↦
      ordinaryHypergeometricCoefficient a a 1 k *
        (2 * (Complex.digamma (k + 1) - Complex.digamma (k + a)))).radius :=
    (by rw [← ofReal_norm]; exact ENNReal.ofReal_lt_one.mpr hx : ‖x‖ₑ < 1).trans_le
      (one_le_radius_zeroBalancedDigammaSeries a)
  exact (FormalMultilinearSeries.summable_norm_mul_pow_of_lt_radius _ hx_r).of_norm

private theorem hasSum_inner_zeroBalanced_of_log (a : ℂ) {x : ℂ} (hx : ‖x‖ < 1) (L : ℂ) :
    HasSum (fun k : ℕ ↦
      ordinaryHypergeometricCoefficient a a 1 k * x ^ k *
        (-L + 2 * (Complex.digamma (k + 1) - Complex.digamma (k + a))))
      (-L * ordinaryHypergeometric a a 1 x +
        ∑' k : ℕ, ordinaryHypergeometricCoefficient a a 1 k *
          (2 * (Complex.digamma (k + 1) - Complex.digamma (k + a))) * x ^ k) :=
  (((hasSum_ordinaryHypergeometric (𝔸 := ℂ) a a 1 hx).mul_left (-L)).add
    (summable_zeroBalancedSeries_digamma a hx).hasSum).congr_fun fun k ↦ by
      simp only [smul_eq_mul]; ring

/-- On the open unit disc, the inner series of `zeroBalancedSeries` is summable. -/
theorem summable_zeroBalancedSeries (a : ℂ) {x : ℂ} (hx : ‖x‖ < 1) :
    Summable fun k : ℕ ↦
      ordinaryHypergeometricCoefficient a a 1 k * x ^ k *
        (-Complex.log x + 2 * (Complex.digamma (k + 1) - Complex.digamma (k + a))) :=
  (hasSum_inner_zeroBalanced_of_log a hx (Complex.log x)).summable

/-- On the open unit disc, `zeroBalancedSeries a x` equals `Γ(2a) / Γ(a)²` times the sum of
`-log x * ₂F₁(a, a; 1; x)` and the holomorphic digamma-weighted power series. -/
theorem zeroBalancedSeries_eq_log_mul_add (a : ℂ) {x : ℂ} (hx : ‖x‖ < 1) :
    zeroBalancedSeries a x =
      Complex.Gamma (2 * a) / Complex.Gamma a ^ 2 *
        (-Complex.log x * ordinaryHypergeometric a a 1 x +
        ∑' k : ℕ, ordinaryHypergeometricCoefficient a a 1 k *
          (2 * (Complex.digamma (k + 1) - Complex.digamma (k + a))) * x ^ k) := by
  rw [zeroBalancedSeries_def, (hasSum_inner_zeroBalanced_of_log a hx (Complex.log x)).tsum_eq]

/-- Replacing `Complex.log x` in `zeroBalancedSeries a x` with an arbitrary logarithm value `L`
shifts the sum by `-Γ(2a) / Γ(a)² * ((L - Complex.log x) * ₂F₁(a, a; 1; x))`. -/
theorem hasSum_zeroBalancedSeries_of_log (a : ℂ) {x : ℂ} (hx : ‖x‖ < 1) (L : ℂ) :
    HasSum (fun k : ℕ ↦
      Complex.Gamma (2 * a) / Complex.Gamma a ^ 2 *
        (ordinaryHypergeometricCoefficient a a 1 k * x ^ k *
          (-L + 2 * (Complex.digamma (k + 1) - Complex.digamma (k + a)))))
      (zeroBalancedSeries a x -
        Complex.Gamma (2 * a) / Complex.Gamma a ^ 2 *
          ((L - Complex.log x) * ordinaryHypergeometric a a 1 x)) := by
  convert (hasSum_inner_zeroBalanced_of_log a hx L).mul_left
    (Complex.Gamma (2 * a) / Complex.Gamma a ^ 2) using 1
  rw [zeroBalancedSeries_eq_log_mul_add a hx]
  ring

/-- Multiplying each inner summand by `Γ(2a) / Γ(a)²` gives a series with sum
`zeroBalancedSeries a x` on the open unit disc. -/
theorem hasSum_zeroBalancedSeries (a : ℂ) {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun k : ℕ ↦
      Complex.Gamma (2 * a) / Complex.Gamma a ^ 2 *
        (ordinaryHypergeometricCoefficient a a 1 k * x ^ k *
          (-Complex.log x + 2 * (Complex.digamma (k + 1) - Complex.digamma (k + a)))))
      (zeroBalancedSeries a x) := by
  simpa using hasSum_zeroBalancedSeries_of_log a hx (Complex.log x)

/-- On the open unit disc, the `zeroBalancedTail` series is summable. -/
theorem summable_zeroBalancedTail (a : ℂ) {x : ℂ} (hx : ‖x‖ < 1) :
    Summable fun k : ℕ ↦
      ordinaryHypergeometricCoefficient a a 1 (k + 1) * x ^ (k + 1) *
        (-Complex.log x +
          2 * (Complex.digamma ((k + 1 : ℕ) + 1) - Complex.digamma ((k + 1 : ℕ) + a))) :=
  (summable_nat_add_iff 1).mpr (summable_zeroBalancedSeries a hx)

/-- On the open unit disc, `zeroBalancedTail a x` separates into
`-log x * (₂F₁(a, a; 1; x) - 1)` plus the digamma-weighted power series minus its constant term
`2 * (ψ(1) - ψ(a))`. -/
theorem zeroBalancedTail_eq_log_mul_add (a : ℂ) {x : ℂ} (hx : ‖x‖ < 1) :
    zeroBalancedTail a x =
      -Complex.log x * (ordinaryHypergeometric a a 1 x - 1) +
        ((∑' k : ℕ, ordinaryHypergeometricCoefficient a a 1 k *
          (2 * (Complex.digamma (k + 1) - Complex.digamma (k + a))) * x ^ k) -
          2 * (Complex.digamma 1 - Complex.digamma a)) := by
  have hsum := (summable_zeroBalancedSeries a hx).tsum_eq_zero_add
  rw [← zeroBalancedTail_def, (hasSum_inner_zeroBalanced_of_log a hx (Complex.log x)).tsum_eq]
    at hsum
  simp only [ordinaryHypergeometricCoefficient_zero, pow_zero, mul_one, CharP.cast_eq_zero,
    zero_add] at hsum
  linear_combination -hsum

/-- Replacing `Complex.log x` in `zeroBalancedTail a x` with an arbitrary logarithm value `L`
shifts the sum by `-(L - Complex.log x) * (₂F₁(a, a; 1; x) - 1)`. -/
theorem hasSum_zeroBalancedTail_of_log (a : ℂ) {x : ℂ} (hx : ‖x‖ < 1) (L : ℂ) :
    HasSum (fun k : ℕ ↦
      ordinaryHypergeometricCoefficient a a 1 (k + 1) * x ^ (k + 1) *
        (-L +
          2 * (Complex.digamma ((k + 1 : ℕ) + 1) - Complex.digamma ((k + 1 : ℕ) + a))))
      (zeroBalancedTail a x -
        (L - Complex.log x) * (ordinaryHypergeometric a a 1 x - 1)) := by
  have h := (hasSum_nat_add_iff' 1).mpr (hasSum_inner_zeroBalanced_of_log a hx L)
  convert h using 1
  simp only [Finset.sum_range_one, ordinaryHypergeometricCoefficient_zero, pow_zero, mul_one,
    CharP.cast_eq_zero, zero_add]
  rw [zeroBalancedTail_eq_log_mul_add a hx]
  ring

/-- On the open unit disc, the `zeroBalancedTail` series sums to `zeroBalancedTail a x`. -/
theorem hasSum_zeroBalancedTail (a : ℂ) {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun k : ℕ ↦
      ordinaryHypergeometricCoefficient a a 1 (k + 1) * x ^ (k + 1) *
        (-Complex.log x +
          2 * (Complex.digamma ((k + 1 : ℕ) + 1) - Complex.digamma ((k + 1 : ℕ) + a))))
      (zeroBalancedTail a x) := by
  simpa using hasSum_zeroBalancedTail_of_log a hx (Complex.log x)

/-- On the open unit disc, `zeroBalancedSeries a x` equals `Γ(2a) / Γ(a)²` times the sum of its
`k = 0` logarithmic term `-log x - 2γ - 2ψ(a)` and `zeroBalancedTail a x`. -/
theorem zeroBalancedSeries_eq_add_zeroBalancedTail (a : ℂ) {x : ℂ} (hx : ‖x‖ < 1) :
    zeroBalancedSeries a x =
      Complex.Gamma (2 * a) / Complex.Gamma a ^ 2 *
        (-Complex.log x - 2 * Real.eulerMascheroniConstant - 2 * Complex.digamma a +
          zeroBalancedTail a x) := by
  rw [zeroBalancedSeries_def, (summable_zeroBalancedSeries a hx).tsum_eq_zero_add,
    ← zeroBalancedTail_def]
  congr 1
  simp only [ordinaryHypergeometricCoefficient_zero, pow_zero, mul_one, CharP.cast_eq_zero,
    zero_add, Complex.digamma_one]
  ring

/-! ### Analyticity in `x` and `a` and upper-half-plane boundary limit -/

/-- The zero-balanced prefactor `b ↦ Γ(2b) / Γ(b)²` is analytic wherever `2b` is not a nonpositive
integer. -/
theorem analyticAt_Gamma_two_mul_div_Gamma_sq {b : ℂ} (hb : ∀ n : ℕ, 2 * b ≠ -(n : ℂ)) :
    AnalyticAt ℂ (fun z : ℂ ↦ Complex.Gamma (2 * z) / Complex.Gamma z ^ 2) b := by
  have hb' := ne_neg_natCast_of_two_mul_ne hb
  exact ((Complex.analyticAt_Gamma hb).comp (analyticAt_const.mul analyticAt_id)).div
    ((Complex.analyticAt_Gamma hb').pow 2) (pow_ne_zero 2 (Complex.Gamma_ne_zero hb'))

/-- The zero-balanced prefactor `b ↦ Γ(2b) / Γ(b)²` is analytic on
`{b : ℂ | ∀ n : ℕ, 2 * b ≠ -(n : ℂ)}`. -/
theorem analyticOnNhd_Gamma_two_mul_div_Gamma_sq :
    AnalyticOnNhd ℂ (fun b : ℂ ↦ Complex.Gamma (2 * b) / Complex.Gamma b ^ 2)
      {b : ℂ | ∀ n : ℕ, 2 * b ≠ -(n : ℂ)} :=
  fun _ hb ↦ analyticAt_Gamma_two_mul_div_Gamma_sq hb

/-- For fixed `‖x‖ < 1`, `b ↦ zeroBalancedTail b x` is complex analytic away from the negative
integers `-1, -2, …`. -/
theorem analyticOnNhd_zeroBalancedTail_left {x : ℂ} (hx : ‖x‖ < 1) :
    AnalyticOnNhd ℂ (fun b : ℂ ↦ zeroBalancedTail b x)
      {b : ℂ | ∀ m : ℕ, b ≠ -((m + 1 : ℕ) : ℂ)} := by
  have hloc : HasSumLocallyUniformlyOn (fun k b ↦ zeroBalancedTerm b x (k + 1))
      (fun b ↦ zeroBalancedTail b x) {b : ℂ | ∀ m : ℕ, b ≠ -((m + 1 : ℕ) : ℂ)} := by
    simp_rw [zeroBalancedTail_def]
    dsimp only [zeroBalancedTerm]
    apply hasSumLocallyUniformlyOn_of_forall_compact Complex.isOpen_ne_neg_succ
    intro K _ hK
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
    let R := max B 1
    let C := ‖Complex.log x‖ + 2 * (1 + R) * (Real.pi ^ 2 / 6)
    apply HasSumUniformlyOn.of_norm_le_summable_eventually
      (((summable_nat_add_iff 1).mpr
        (hasSum_multichoose_sq_mul_pow R (x := ‖x‖)
          (by simpa [abs_of_nonneg (norm_nonneg x)] using hx)).summable).mul_left C)
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop (⌈R⌉₊ + 1)] with k hk b hbK
    exact norm_zeroBalancedTerm_le ((hB b hbK).trans (le_max_left _ _)) (hk.trans (Nat.le_succ k))
  refine ((hasSumLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp hloc).differentiableOn
    (Eventually.of_forall fun _ ↦ DifferentiableOn.fun_sum fun k _ b hb ↦ ?_)
    Complex.isOpen_ne_neg_succ).analyticOnNhd Complex.isOpen_ne_neg_succ
  have hbp : ∀ m : ℕ, ((k + 1 : ℕ) : ℂ) + b ≠ -(m : ℂ) := fun m hm ↦
    hb (k + m) (by push_cast at hm ⊢; linear_combination hm)
  have hcoeff :
      DifferentiableAt ℂ (fun z : ℂ ↦ ordinaryHypergeometricCoefficient z z 1 (k + 1)) b :=
    ((((differentiableAt_const _).mul (Polynomial.differentiableAt (ascPochhammer ℂ (k + 1)))).mul
      (Polynomial.differentiableAt (ascPochhammer ℂ (k + 1)))).mul_const _)
  exact ((hcoeff.mul_const _).mul
    ((differentiableAt_const _).add <| (differentiableAt_const 2).mul <|
      (differentiableAt_const _).sub <| (Complex.analyticAt_digamma hbp).differentiableAt.comp b
        (differentiableAt_id.const_add _))).differentiableWithinAt

/-- For every `a : ℂ`, the digamma-weighted power series appearing in
`zeroBalancedSeries_eq_log_mul_add` is complex analytic on the open unit disc `Metric.ball 0 1`. -/
theorem analyticOnNhd_zeroBalancedDigammaSeries (a : ℂ) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ ∑' k : ℕ, ordinaryHypergeometricCoefficient a a 1 k *
      (2 * (Complex.digamma (k + 1) - Complex.digamma (k + a))) * z ^ k) (Metric.ball 0 1) := by
  simpa only [FormalMultilinearSeries.ofScalarsSum_eq_tsum, smul_eq_mul] using
    analyticOnNhd_ofScalarsSum_ball (E := ℂ) _
      (ENNReal.ofReal_one.le.trans (one_le_radius_zeroBalancedDigammaSeries a))

/-- For fixed `‖x‖ < 1`, `a ↦ zeroBalancedSeries a x` is complex analytic away from
`2a ∈ -ℕ` (`∀ n : ℕ, 2 * a ≠ -(n : ℂ)`). -/
theorem analyticOnNhd_zeroBalancedSeries_left {x : ℂ} (hx : ‖x‖ < 1) :
    AnalyticOnNhd ℂ (fun a : ℂ ↦ zeroBalancedSeries a x)
      {a : ℂ | ∀ n : ℕ, 2 * a ≠ -(n : ℂ)} := by
  intro a ha
  have ha' := ne_neg_natCast_of_two_mul_ne ha
  refine ((analyticAt_Gamma_two_mul_div_Gamma_sq ha).mul
    (((analyticAt_const (v := -Complex.log x - 2 * Real.eulerMascheroniConstant)).sub
      ((analyticAt_const (v := (2 : ℂ))).mul (Complex.analyticAt_digamma ha'))).add
      (analyticOnNhd_zeroBalancedTail_left hx a fun m ↦ ha' (m + 1)))).congr ?_
  exact Eventually.of_forall fun b ↦ (zeroBalancedSeries_eq_add_zeroBalancedTail b hx).symm

/-- For every `a : ℂ`, `zeroBalancedTail a` is complex analytic on the slit unit disc
`Metric.ball 0 1 ∩ Complex.slitPlane`. -/
theorem analyticOnNhd_zeroBalancedTail (a : ℂ) :
    AnalyticOnNhd ℂ (zeroBalancedTail a) (Metric.ball 0 1 ∩ Complex.slitPlane) := by
  intro x hx
  refine (((analyticAt_clog hx.2).neg.mul
    ((analyticOnNhd_ordinaryHypergeometric ℂ a a 1 x hx.1).sub
      (analyticAt_const (v := (1 : ℂ))))).add
    ((analyticOnNhd_zeroBalancedDigammaSeries a x hx.1).sub
      (analyticAt_const (v := 2 * (Complex.digamma 1 - Complex.digamma a))))).congr ?_
  filter_upwards [(Metric.isOpen_ball.inter Complex.isOpen_slitPlane).mem_nhds hx] with z hz
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply,
    zeroBalancedTail_eq_log_mul_add a (mem_ball_zero_iff.mp hz.1)]

/-- For every `a : ℂ`, `zeroBalancedTail a` is continuous at `0`, where the logarithmic singularity
in `zeroBalancedTail_eq_log_mul_add` is absorbed by `₂F₁(a, a; 1; x) - 1 = O(x)`. -/
theorem continuousAt_zeroBalancedTail_zero (a : ℂ) :
    ContinuousAt (zeroBalancedTail a) 0 := by
  rw [ContinuousAt, zeroBalancedTail_zero_right]
  have hF : DifferentiableAt ℂ (fun x : ℂ ↦ ordinaryHypergeometric a a 1 x) 0 :=
    (analyticOnNhd_ordinaryHypergeometric ℂ a a 1 0 (mem_ball_self zero_lt_one)).differentiableAt
  have hlog_mul : Tendsto (fun x : ℂ ↦ -Complex.log x * (ordinaryHypergeometric a a 1 x - 1))
      (𝓝 0) (𝓝 0) := by
    simpa only [ordinaryHypergeometric_zero, Pi.neg_apply, neg_zero, mul_comm, neg_mul] using
      (Complex.tendsto_sub_mul_log_zero hF).neg
  have hdig_lim :
      Tendsto (fun x : ℂ ↦ (∑' k : ℕ, ordinaryHypergeometricCoefficient a a 1 k *
          (2 * (Complex.digamma (k + 1) - Complex.digamma (k + a))) * x ^ k) -
        2 * (Complex.digamma 1 - Complex.digamma a)) (𝓝 0) (𝓝 0) := by
    have hc := (analyticOnNhd_zeroBalancedDigammaSeries a 0
      (mem_ball_self zero_lt_one)).continuousAt.tendsto.sub
      (tendsto_const_nhds (x := 2 * (Complex.digamma 1 - Complex.digamma a)))
    have h0 : (∑' k : ℕ, ordinaryHypergeometricCoefficient a a 1 k *
          (2 * (Complex.digamma (k + 1) - Complex.digamma (k + a))) * (0 : ℂ) ^ k) -
        2 * (Complex.digamma 1 - Complex.digamma a) = 0 := by
      rw [tsum_eq_single 0 fun k hk ↦ by simp [zero_pow hk]]
      simp
    simpa [h0] using hc
  have hadd := hlog_mul.add hdig_lim
  rw [add_zero] at hadd
  refine hadd.congr' ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with x hx
  exact (zeroBalancedTail_eq_log_mul_add a (mem_ball_zero_iff.mp hx)).symm

/-- For every `a : ℂ`, `zeroBalancedSeries a` is complex analytic on the slit unit disc
`Metric.ball 0 1 ∩ Complex.slitPlane`. -/
theorem analyticOnNhd_zeroBalancedSeries (a : ℂ) :
    AnalyticOnNhd ℂ (zeroBalancedSeries a) (Metric.ball 0 1 ∩ Complex.slitPlane) := by
  intro x hx
  refine ((analyticAt_const (v := Complex.Gamma (2 * a) / Complex.Gamma a ^ 2)).mul
    (((analyticAt_clog hx.2).neg.mul
      (analyticOnNhd_ordinaryHypergeometric ℂ a a 1 x hx.1)).add
      (analyticOnNhd_zeroBalancedDigammaSeries a x hx.1))).congr ?_
  filter_upwards [(Metric.isOpen_ball.inter Complex.isOpen_slitPlane).mem_nhds hx] with z hz
  simp only [Pi.mul_apply, Pi.add_apply, Pi.neg_apply,
    zeroBalancedSeries_eq_log_mul_add a (mem_ball_zero_iff.mp hz.1)]

/-- On the punctured unit disc `0 < ‖x‖ < 1` with `0 ≤ x.im` (in particular along the nonzero real
diameter), `zeroBalancedSeries a x` equals its limit from the open upper half-plane
`{z : ℂ | 0 < z.im}`: on `(-1, 0)` Mathlib's principal logarithm takes the boundary value
`log |x| + π i` from above. -/
theorem tendsto_zeroBalancedSeries_nhdsWithin_im_pos (a : ℂ) {x : ℂ}
    (hx0 : x ≠ 0) (hx1 : ‖x‖ < 1) :
    Tendsto (zeroBalancedSeries a) (𝓝[{z : ℂ | 0 < z.im}] x) (𝓝 (zeroBalancedSeries a x)) := by
  have hx_ball : x ∈ Metric.ball (0 : ℂ) 1 := by simpa using hx1
  have hlog : Tendsto Complex.log (𝓝[{z : ℂ | 0 < z.im}] x) (𝓝 (Complex.log x)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).clog_of_im_nonneg
      (eventually_nhdsWithin_of_forall fun _ hz ↦ hz.le) hx0
  have htend := (tendsto_const_nhds (x := Complex.Gamma (2 * a) / Complex.Gamma a ^ 2)).mul
    ((hlog.neg.mul ((analyticOnNhd_ordinaryHypergeometric ℂ a a 1 x
        hx_ball).continuousAt.continuousWithinAt.tendsto)).add
      (analyticOnNhd_zeroBalancedDigammaSeries a x hx_ball).continuousAt.continuousWithinAt.tendsto)
  rw [← zeroBalancedSeries_eq_log_mul_add a hx1] at htend
  refine htend.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hx_ball)] with z hz
  exact (zeroBalancedSeries_eq_log_mul_add a (mem_ball_zero_iff.mp hz)).symm

/-- Continuing `zeroBalancedSeries a` once positively around a circle
`t ↦ circleMap 0 r (2 * π * t)` in the punctured open unit disc (`0 < r < 1`) yields an analytic
continuation starting at `zeroBalancedSeries a` on `Metric.ball 0 1` and ending at the shifted
branch `z ↦ zeroBalancedSeries a z - Γ(2a) / Γ(a)² * (2πi · ₂F₁(a, a; 1; z))`. -/
theorem exists_isAnalyticContinuationAlong_zeroBalancedSeries_circleMap
    (a : ℂ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ f : unitInterval → ℂ → ℂ,
      IsAnalyticContinuationAlong f (fun t ↦ circleMap 0 r (2 * Real.pi * t)) univ ∧
      (∀ z, ‖z‖ < 1 → f 0 z = zeroBalancedSeries a z) ∧
      (∀ z, ‖z‖ < 1 → f 1 z =
        zeroBalancedSeries a z -
          Complex.Gamma (2 * a) / Complex.Gamma a ^ 2 *
            (2 * Real.pi * Complex.I * ordinaryHypergeometric a a 1 z)) := by
  obtain ⟨l, hl, hl0, hl1⟩ := exists_isAnalyticContinuationAlong_log_circleMap hr0
  have hmem : ∀ t ∈ (univ : Set unitInterval),
      circleMap 0 r (2 * Real.pi * t) ∈ Metric.ball (0 : ℂ) 1 := fun t _ ↦ by
    simpa [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr0] using hr1
  have hF : IsAnalyticContinuationAlong (fun _ ↦ ordinaryHypergeometric a a 1)
      (fun t : unitInterval ↦ circleMap 0 r (2 * Real.pi * t)) univ :=
    .const hl.continuousOn fun t ht ↦ analyticOnNhd_ordinaryHypergeometric ℂ a a 1 _ (hmem t ht)
  have hD : IsAnalyticContinuationAlong
      (fun _ z ↦ ∑' k : ℕ, ordinaryHypergeometricCoefficient a a 1 k *
        (2 * (Complex.digamma (k + 1) - Complex.digamma (k + a))) * z ^ k)
      (fun t : unitInterval ↦ circleMap 0 r (2 * Real.pi * t)) univ :=
    .const hl.continuousOn fun t ht ↦ analyticOnNhd_zeroBalancedDigammaSeries a _ (hmem t ht)
  have hC : IsAnalyticContinuationAlong
      (fun _ _ ↦ Complex.Gamma (2 * a) / Complex.Gamma a ^ 2)
      (fun t : unitInterval ↦ circleMap 0 r (2 * Real.pi * t)) univ :=
    .const hl.continuousOn fun _ _ ↦ analyticAt_const
  refine ⟨fun t z ↦ Complex.Gamma (2 * a) / Complex.Gamma a ^ 2 *
      (-l t z * ordinaryHypergeometric a a 1 z +
        ∑' k : ℕ, ordinaryHypergeometricCoefficient a a 1 k *
          (2 * (Complex.digamma (k + 1) - Complex.digamma (k + a))) * z ^ k),
    hC.mul ((hl.neg.mul hF).add hD), fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · simp [hl0, zeroBalancedSeries_eq_log_mul_add a hz]
  · simp only [hl1, zeroBalancedSeries_eq_log_mul_add a hz]
    ring

/-- Any analytic continuation of `zeroBalancedSeries a` once positively around
`t ↦ circleMap 0 r (2 * π * t)` (`0 < r < 1`) ends at the germ
`z ↦ zeroBalancedSeries a z - Γ(2a) / Γ(a)² * (2πi · ₂F₁(a, a; 1; z))` at `(r : ℂ)`. -/
theorem isAnalyticContinuationAlong_zeroBalancedSeries_circleMap_eventuallyEq
    {a : ℂ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {f : unitInterval → ℂ → ℂ}
    (hf : IsAnalyticContinuationAlong f (fun t ↦ circleMap 0 r (2 * Real.pi * t)) univ)
    (hf0 : f 0 =ᶠ[𝓝 (r : ℂ)] zeroBalancedSeries a) :
    f 1 =ᶠ[𝓝 (r : ℂ)] fun z ↦
      zeroBalancedSeries a z -
        Complex.Gamma (2 * a) / Complex.Gamma a ^ 2 *
          (2 * Real.pi * Complex.I * ordinaryHypergeometric a a 1 z) := by
  obtain ⟨g, hg, hg0, hg1⟩ :=
    exists_isAnalyticContinuationAlong_zeroBalancedSeries_circleMap a hr0 hr1
  have hball : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (r : ℂ) :=
    Metric.isOpen_ball.mem_nhds (by simpa [mem_ball_zero_iff, abs_of_pos hr0] using hr1)
  have h0_eq : f 0 =ᶠ[𝓝 (circleMap 0 r (2 * Real.pi * (0 : unitInterval)))] g 0 := by
    have hr0' : circleMap 0 r (2 * Real.pi * (0 : unitInterval)) = (r : ℂ) := by
      simp [circleMap]
    rw [hr0']
    exact hf0.trans
      (Filter.eventually_of_mem hball fun z hz ↦ (hg0 z (mem_ball_zero_iff.mp hz)).symm)
  have h1_eq := hf.eventuallyEq hg isPreconnected_univ (mem_univ 0) (mem_univ 1) h0_eq
  have hr1' : circleMap 0 r (2 * Real.pi * (1 : unitInterval)) = (r : ℂ) := by
    simp [circleMap]
  rw [hr1'] at h1_eq
  exact h1_eq.trans (Filter.eventually_of_mem hball fun z hz ↦ hg1 z (mem_ball_zero_iff.mp hz))

end TauCeti
