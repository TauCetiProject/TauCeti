/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Gamma.Polygamma
public import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Envelope

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.Calculus.Deriv.ZPow
import TauCeti.Analysis.Calculus.IteratedFDeriv.Reciprocal

/-!
# Digamma, polygamma and Stirling's series

This file differentiates Stirling's series. On the slit plane, the derivatives of the remainder
`r_n = stirlingSeriesRemainder n` are
`r_n'(z) = ψ(z) - log z + 1/(2z) + ∑_{j=1}^{n-1} B_{2j} / (2j z^{2j})` and, for `k ≥ 1`,
`r_n^{(k+1)}(z) = ψ^{(k)}(z) + (-1)^k S_k(n - 1; z)`, where `S_k(p; ·)` is the Stirling sum
`TauCeti.polygammaStirlingSum k p` of the `k`-th polygamma function.

On `(0, ∞)`, Alzer's complete monotonicity theorem
(`TauCeti/Analysis/SpecialFunctions/Gamma/Stirling/Envelope.lean`) then gives, for the orders
`k = 1` and `k ≥ 2` of the derivative of the remainder:

* the arbitrary-order and leading digamma brackets
  `log x - 1/(2x) - 1/(12x²) < ψ(x) < log x - 1/(2x)`;
* Alzer's polygamma brackets `S_k(2n; x) < (-1)^{k+1} ψ^{(k)}(x) < S_k(2n + 1; x)` for all
  `k ≥ 1`.

## Main declarations

* `TauCeti.hasDerivAt_stirlingTerm`, `TauCeti.iteratedDeriv_succ_stirlingTerm`: the derivatives of
  the terms of Stirling's series.
* `TauCeti.deriv_stirlingSeriesRemainder`, `TauCeti.deriv_realStirlingSeriesRemainder`: derivative
  of the remainder on the slit plane and on `(0, ∞)`.
* `TauCeti.digamma_lt_log_sub_inv_two_mul`, `TauCeti.log_sub_inv_two_mul_sub_lt_digamma`,
  `TauCeti.digamma_lt_log_sub_inv_two_mul_sub_sum`,
  `TauCeti.log_sub_inv_two_mul_sub_sum_lt_digamma`: digamma brackets on `(0, ∞)`.
* `TauCeti.polygammaStirlingSum`: the Stirling sum of a polygamma function, over any division ring.
* `TauCeti.iteratedDeriv_succ_stirlingSeriesRemainder`,
  `TauCeti.iteratedDeriv_succ_realStirlingSeriesRemainder`: the higher derivatives of the remainder
  on the slit plane and on `(0, ∞)`.
* `TauCeti.polygammaStirlingSum_lt_neg_one_pow_mul_iteratedDeriv_digamma`,
  `TauCeti.neg_one_pow_mul_iteratedDeriv_digamma_lt_polygammaStirlingSum`: Alzer's polygamma
  brackets on `(0, ∞)`.

## References

* H. Alzer, *On some inequalities for the gamma and psi functions*, Math. Comp. 66 (1997),
  373–389, Theorem 9.
-/

public section

open Real Filter Set Topology
open scoped Nat

namespace TauCeti

/-! ### Digamma brackets on `(0, ∞)` -/

/-- The derivative of the `j`-th Stirling term `B_{2j} / (2j (2j - 1) z^{2j - 1})` at `z ≠ 0` is
`-B_{2j} / (2j z^{2j})`. -/
theorem hasDerivAt_stirlingTerm {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜] (j : ℕ)
    {z : 𝕜} (hz : z ≠ 0) :
    HasDerivAt (stirlingTerm j) (-((bernoulli (2 * j) : 𝕜) / ((2 * j : 𝕜) * z ^ (2 * j)))) z := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simpa [funext (stirlingTerm_zero (𝕜 := 𝕜))] using hasDerivAt_const z (0 : 𝕜)
  have h2j1 : 2 * (j : 𝕜) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : 2 * j ≠ 1))
  have hj0 : (j : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 hj.ne'
  let c : 𝕜 := (bernoulli (2 * j) : 𝕜) / ((2 * j : 𝕜) * (2 * j - 1 : 𝕜))
  have hd := HasDerivAt.const_div_pow (hasDerivAt_id z) hz c (2 * j - 1)
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · simp only [stirlingTerm_def, c, id_eq, div_eq_mul_inv, mul_inv]; ring
  · have hpow : z ^ (2 * j - 1 + 1) = z ^ (2 * j) := by congr 1; omega
    rw [id_eq, hpow, Nat.cast_sub (by omega : 1 ≤ 2 * j)]
    push_cast
    dsimp only [c]
    field_simp

/-- First derivative of `stirlingSeriesRemainder n` on the slit plane:
`r_n'(z) = ψ(z) - log z + 1 / (2z) + ∑_{j=1}^{n-1} B_{2j} / (2j z^{2j})`. -/
theorem deriv_stirlingSeriesRemainder (n : ℕ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    deriv (stirlingSeriesRemainder n) z =
      Complex.digamma z - Complex.log z + 1 / (2 * z) +
        ∑ j ∈ Finset.Ico 1 n, (bernoulli (2 * j) : ℂ) / ((2 * j : ℂ) * z ^ (2 * j)) := by
  have h : HasDerivAt (stirlingSeriesRemainder n) _ z :=
    ((hasDerivAt_stirlingRemainder hz).sub (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.Ico 1 n) ↦
      hasDerivAt_stirlingTerm j (Complex.slitPlane_ne_zero hz))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by simp only [stirlingSeriesRemainder_def, Pi.sub_apply])
  rw [h.deriv, Finset.sum_neg_distrib, sub_neg_eq_add, one_div]

/-- First derivative of `realStirlingSeriesRemainder n` on `(0, ∞)`:
`r_n'(x) = ψ(x) - log x + 1 / (2x) + ∑_{j=1}^{n-1} B_{2j} / (2j x^{2j})`. -/
theorem deriv_realStirlingSeriesRemainder (n : ℕ) {x : ℝ} (hx : 0 < x) :
    deriv (realStirlingSeriesRemainder n) x =
      Real.digamma x - Real.log x + 1 / (2 * x) +
        ∑ j ∈ Finset.Ico 1 n, (bernoulli (2 * j) : ℝ) / ((2 * j : ℝ) * x ^ (2 * j)) := by
  apply Complex.ofReal_injective
  rw [← iteratedDeriv_one, ← iteratedDeriv_stirlingSeriesRemainder_ofReal n 1 hx, iteratedDeriv_one,
    deriv_stirlingSeriesRemainder n (Complex.ofReal_mem_slitPlane.2 hx),
    Complex.digamma_ofReal, ← Complex.ofReal_log hx.le]
  simp

/-- Arbitrary-order upper digamma bracket on `(0, ∞)`: for every `m : ℕ` and `x > 0`,
`ψ(x) < log x - 1 / (2x) - ∑_{j=1}^{2m} B_{2j} / (2j x^{2j})`. -/
theorem digamma_lt_log_sub_inv_two_mul_sub_sum (m : ℕ) {x : ℝ} (hx : 0 < x) :
    Real.digamma x <
      Real.log x - 1 / (2 * x) -
        ∑ j ∈ Finset.Icc 1 (2 * m), (bernoulli (2 * j) : ℝ) / ((2 * j : ℝ) * x ^ (2 * j)) := by
  have h := neg_one_pow_mul_iteratedDeriv_realStirlingSeriesRemainder_odd_pos m 1 hx
  rw [pow_one, iteratedDeriv_one, deriv_realStirlingSeriesRemainder (2 * m + 1) hx,
    Finset.Ico_add_one_right_eq_Icc] at h
  linarith

/-- Arbitrary-order lower digamma bracket on `(0, ∞)`: for every `m : ℕ` and `x > 0`,
`log x - 1 / (2x) - ∑_{j=1}^{2m+1} B_{2j} / (2j x^{2j}) < ψ(x)`. -/
theorem log_sub_inv_two_mul_sub_sum_lt_digamma (m : ℕ) {x : ℝ} (hx : 0 < x) :
    Real.log x - 1 / (2 * x) -
        ∑ j ∈ Finset.Icc 1 (2 * m + 1), (bernoulli (2 * j) : ℝ) / ((2 * j : ℝ) * x ^ (2 * j)) <
      Real.digamma x := by
  have h := neg_one_pow_mul_iteratedDeriv_neg_realStirlingSeriesRemainder_even_pos m 1 hx
  have hidx : 2 * m + 2 = (2 * m + 1) + 1 := by omega
  rw [pow_one, iteratedDeriv_one, deriv.fun_neg, deriv_realStirlingSeriesRemainder (2 * m + 2) hx,
    hidx, Finset.Ico_add_one_right_eq_Icc] at h
  linarith

/-- Leading upper digamma bound on `(0, ∞)`: `ψ(x) < log x - 1 / (2x)`. -/
theorem digamma_lt_log_sub_inv_two_mul {x : ℝ} (hx : 0 < x) :
    Real.digamma x < Real.log x - 1 / (2 * x) := by
  have h := digamma_lt_log_sub_inv_two_mul_sub_sum 0 hx
  simp only [Nat.mul_zero, Finset.Icc_eq_empty (by omega : ¬1 ≤ 0), Finset.sum_empty, sub_zero] at h
  exact h

/-- Leading lower digamma bound on `(0, ∞)`: `log x - 1 / (2x) - 1 / (12x²) < ψ(x)`. -/
theorem log_sub_inv_two_mul_sub_lt_digamma {x : ℝ} (hx : 0 < x) :
    Real.log x - 1 / (2 * x) - 1 / (12 * x ^ 2) < Real.digamma x := by
  have h := log_sub_inv_two_mul_sub_sum_lt_digamma 0 hx
  simp only [Nat.mul_zero, zero_add, Finset.Icc_self, Finset.sum_singleton, Nat.mul_one,
    bernoulli_two, Rat.cast_inv, Rat.cast_ofNat, Nat.cast_one] at h
  have hdiv : (6 : ℝ)⁻¹ / (2 * 1 * x ^ 2) = 1 / (12 * x ^ 2) := by ring
  linarith

/-! ### Alzer's polygamma brackets on `(0, ∞)` -/

/-- The order-`p` Stirling partial sum for the `k`-th polygamma function `(-1)^{k+1} ψ^{(k)}(z)`:
`S_k(p; z) = (k - 1)! / z^k + k! / (2 z^{k+1}) +`
`∑_{i=1}^p B_{2i} ((2i + 1).ascFactorial (k - 1)) / z^{2i+k}`, for `z` in a division ring. -/
noncomputable def polygammaStirlingSum {𝕜 : Type*} [DivisionRing 𝕜] (k p : ℕ) (z : 𝕜) : 𝕜 :=
  ((k - 1)! : 𝕜) / z ^ k + (k ! : 𝕜) / (2 * z ^ (k + 1)) +
    ∑ i ∈ Finset.Icc 1 p,
      (bernoulli (2 * i) : 𝕜) * (((2 * i + 1).ascFactorial (k - 1) : ℕ) : 𝕜) / z ^ (2 * i + k)

/-- Unfolding formula for `TauCeti.polygammaStirlingSum`. -/
theorem polygammaStirlingSum_def {𝕜 : Type*} [DivisionRing 𝕜] (k p : ℕ) (z : 𝕜) :
    polygammaStirlingSum k p z =
      ((k - 1)! : 𝕜) / z ^ k + (k ! : 𝕜) / (2 * z ^ (k + 1)) +
        ∑ i ∈ Finset.Icc 1 p,
          (bernoulli (2 * i) : 𝕜) * (((2 * i + 1).ascFactorial (k - 1) : ℕ) : 𝕜) /
            z ^ (2 * i + k) :=
  (rfl)

/-- At `p = 0`, `polygammaStirlingSum k 0 z` reduces to the two leading terms. -/
@[simp]
theorem polygammaStirlingSum_zero {𝕜 : Type*} [DivisionRing 𝕜] (k : ℕ) (z : 𝕜) :
    polygammaStirlingSum k 0 z = ((k - 1)! : 𝕜) / z ^ k + (k ! : 𝕜) / (2 * z ^ (k + 1)) := by
  simp [polygammaStirlingSum_def]

/-- Recurrence adding the `(p + 1)`-th Bernoulli term to `polygammaStirlingSum k p z`. -/
theorem polygammaStirlingSum_succ {𝕜 : Type*} [DivisionRing 𝕜] (k p : ℕ) (z : 𝕜) :
    polygammaStirlingSum k (p + 1) z = polygammaStirlingSum k p z +
      (bernoulli (2 * (p + 1)) : 𝕜) *
        (((2 * (p + 1) + 1).ascFactorial (k - 1) : ℕ) : 𝕜) / z ^ (2 * (p + 1) + k) := by
  simp only [polygammaStirlingSum_def, Finset.sum_Icc_succ_top (by omega : 1 ≤ p + 1), add_assoc]

/-- `TauCeti.polygammaStirlingSum` with the coefficients written as quotients of factorials:
for `k ≥ 1`, the `i`-th term of the sum is `((2i + k - 1)! / (2i)!) B_{2i} / z^{2i+k}`. -/
theorem polygammaStirlingSum_eq_factorial_div {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {k : ℕ}
    (hk : 1 ≤ k) (p : ℕ) (z : 𝕜) :
    polygammaStirlingSum k p z =
      ((k - 1)! : 𝕜) / z ^ k + (k ! : 𝕜) / (2 * z ^ (k + 1)) +
        ∑ i ∈ Finset.Icc 1 p,
          ((2 * i + k - 1)! : 𝕜) / ((2 * i)! : 𝕜) * (bernoulli (2 * i) : 𝕜) / z ^ (2 * i + k) := by
  rw [polygammaStirlingSum_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h : ((2 * i)! : 𝕜) * ((2 * i + 1).ascFactorial (k - 1) : ℕ) = ((2 * i + k - 1)! : 𝕜) := by
    rw [Nat.add_sub_assoc hk]
    exact_mod_cast Nat.factorial_mul_ascFactorial (2 * i) (k - 1)
  rw [← h, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 (2 * i).factorial_ne_zero), mul_comm]

/-- Coercion of a real polygamma Stirling sum to `ℂ`. -/
@[simp]
theorem ofReal_polygammaStirlingSum (k p : ℕ) (x : ℝ) :
    ((polygammaStirlingSum k p x : ℝ) : ℂ) = polygammaStirlingSum k p (x : ℂ) := by
  simp [polygammaStirlingSum_def]

private theorem iteratedDeriv_bernoulli_div_two_mul_pow {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CharZero 𝕜] {i k : ℕ} (hi : 1 ≤ i) (hk : 1 ≤ k) (z : 𝕜) :
    iteratedDeriv k (fun t : 𝕜 ↦ (bernoulli (2 * i) : 𝕜) / ((2 * i : 𝕜) * t ^ (2 * i))) z =
      (-1 : 𝕜) ^ k *
        ((bernoulli (2 * i) : 𝕜) * (((2 * i + 1).ascFactorial (k - 1) : ℕ) : 𝕜) /
          z ^ (2 * i + k)) := by
  have heq : (fun t : 𝕜 ↦ (bernoulli (2 * i) : 𝕜) / ((2 * i : 𝕜) * t ^ (2 * i))) =
      fun t : 𝕜 ↦ ((bernoulli (2 * i) : 𝕜) / (2 * i : 𝕜)) / t ^ (2 * i) := by
    ext t; simp only [div_eq_mul_inv, mul_inv]; ring
  have hidx : 1 + (k - 1) = k := Nat.add_sub_cancel' hk
  have hasc : (((2 * i).ascFactorial k : ℕ) : 𝕜) =
      (2 * (i : 𝕜)) * (((2 * i + 1).ascFactorial (k - 1) : ℕ) : 𝕜) := by
    have h := Nat.ascFactorial_mul_ascFactorial (2 * i) 1 (k - 1)
    rw [hidx, Nat.ascFactorial_succ, Nat.ascFactorial_zero, add_zero, mul_one] at h
    exact_mod_cast h.symm
  have hi0 : (i : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [heq, TauCeti.iteratedDeriv_const_div_pow, hasc]
  field_simp

/-- For `j ≥ 1` and `k ≥ 1`, the derivative of order `k + 1` of the `j`-th Stirling term is
`(-1)^{k+1} B_{2j} ((2j + 1).ascFactorial (k - 1)) / z^{2j+k}`, up to sign the `j`-th term of
`TauCeti.polygammaStirlingSum`. At `z = 0` both sides vanish. -/
theorem iteratedDeriv_succ_stirlingTerm {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) (z : 𝕜) :
    iteratedDeriv (k + 1) (stirlingTerm j) z =
      (-1 : 𝕜) ^ (k + 1) * ((bernoulli (2 * j) : 𝕜) *
        (((2 * j + 1).ascFactorial (k - 1) : ℕ) : 𝕜) / z ^ (2 * j + k)) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have heq : (stirlingTerm (i + 1) : 𝕜 → 𝕜) = fun t ↦ (bernoulli (2 * (i + 1)) : 𝕜) /
      ((2 * (i + 1) : ℕ) * (2 * i + 1 : ℕ)) / t ^ (2 * i + 1) := by
    funext t
    rw [stirlingTerm_def, div_div, show 2 * (i + 1) - 1 = 2 * i + 1 by omega]
    push_cast
    ring_nf
  have hasc : (2 * i + 1).ascFactorial (m + 1 + 1) =
      (2 * i + 1) * (2 * (i + 1)) * (2 * (i + 1) + 1).ascFactorial m := by
    have h := Nat.ascFactorial_mul_ascFactorial (2 * i + 1) 2 m
    rw [show m + 1 + 1 = 2 + m by ring, ← h,
      Nat.ascFactorial_succ, Nat.ascFactorial_succ, Nat.ascFactorial_zero]
    ring_nf
  have h1 : ((2 * i + 1 : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h2 : ((2 * (i + 1) : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [heq, TauCeti.iteratedDeriv_const_div_pow, hasc, Nat.add_sub_cancel,
    show 2 * i + 1 + (m + 1 + 1) = 2 * (i + 1) + (m + 1) by ring, Nat.cast_mul, Nat.cast_mul]
  field_simp

private theorem iteratedDeriv_inv_two_mul (k : ℕ) (z : ℂ) :
    iteratedDeriv k (fun t : ℂ ↦ 1 / (2 * t)) z =
      (-1 : ℂ) ^ k * ((k ! : ℂ) / (2 * z ^ (k + 1))) := by
  have heq : (fun t : ℂ ↦ 1 / (2 * t)) = fun t : ℂ ↦ (2⁻¹ : ℂ) / t := by
    ext t; simp [div_eq_mul_inv, mul_comm]
  rw [heq, TauCeti.iteratedDeriv_const_div]
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- Relation between `iteratedDeriv (k + 1) (stirlingSeriesRemainder n)` and the `k`-th polygamma
function on the slit plane for `k ≥ 1`: `r_n^{(k+1)}(z) = ψ^{(k)}(z) + (-1)^k S_k(n - 1; z)`. -/
theorem iteratedDeriv_succ_stirlingSeriesRemainder (n : ℕ) {k : ℕ} (hk : 1 ≤ k) {z : ℂ}
    (hz : z ∈ Complex.slitPlane) :
    iteratedDeriv (k + 1) (stirlingSeriesRemainder n) z =
      Complex.polygamma k z + (-1 : ℂ) ^ k * polygammaStirlingSum k (n - 1) z := by
  have hz0 := Complex.slitPlane_ne_zero hz
  -- 1. Identify `deriv (stirlingSeriesRemainder n)` on a neighborhood of `z`
  have hev : deriv (stirlingSeriesRemainder n) =ᶠ[𝓝 z]
      fun t : ℂ ↦ (Complex.digamma t - Complex.log t + 1 / (2 * t)) +
        ∑ i ∈ Finset.Ico 1 n, (bernoulli (2 * i) : ℂ) / ((2 * i : ℂ) * t ^ (2 * i)) := by
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz] with t ht
    exact deriv_stirlingSeriesRemainder n ht
  rw [iteratedDeriv_succ', hev.iteratedDeriv_eq]
  -- 2. Smoothness side conditions for term-by-term `k`-th differentiation at `z`
  have hcd_psi : ContDiffAt ℂ k Complex.digamma z := by
    simpa only [Complex.polygamma_zero] using
      (Complex.analyticAt_polygamma 0 (ne_neg_natCast_of_mem_slitPlane hz)).contDiffAt
  have hcd_log : ContDiffAt ℂ k Complex.log z := Complex.contDiffAt_log hz
  have hcd_half : ContDiffAt ℂ k (fun t : ℂ ↦ 1 / (2 * t)) z :=
    contDiffAt_const.div (contDiffAt_const.mul contDiffAt_id) (mul_ne_zero two_ne_zero hz0)
  have hcd_term : ∀ i ∈ Finset.Ico 1 n,
      ContDiffAt ℂ k (fun t : ℂ ↦ (bernoulli (2 * i) : ℂ) / ((2 * i : ℂ) * t ^ (2 * i))) z := by
    intro i hi
    have hi0 : (i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by grind)
    exact contDiffAt_const.div (contDiffAt_const.mul (contDiffAt_id.pow (2 * i)))
      (mul_ne_zero (mul_ne_zero two_ne_zero hi0) (pow_ne_zero _ hz0))
  -- 3. Differentiate term by term and match `polygammaStirlingSum k (n - 1) z`
  rw [iteratedDeriv_fun_add ((hcd_psi.sub hcd_log).add hcd_half) (ContDiffAt.sum hcd_term),
    iteratedDeriv_fun_add (hcd_psi.sub hcd_log) hcd_half, iteratedDeriv_fun_sub hcd_psi hcd_log,
    iteratedDeriv_fun_sum hcd_term, iteratedDeriv_inv_two_mul k z, ← Complex.polygamma_def]
  have hlog : iteratedDeriv k Complex.log z = -((-1 : ℂ) ^ k * (((k - 1)! : ℂ) / z ^ k)) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [_root_.iteratedDeriv_succ_log hz, Nat.add_sub_cancel, ← neg_add', zpow_neg,
      ← Nat.cast_add_one, zpow_natCast, div_eq_mul_inv]
    ring
  have hsum_eq :
      ∑ i ∈ Finset.Ico 1 n,
        iteratedDeriv k (fun t : ℂ ↦ (bernoulli (2 * i) : ℂ) / ((2 * i : ℂ) * t ^ (2 * i))) z =
      (-1 : ℂ) ^ k * ∑ i ∈ Finset.Icc 1 (n - 1),
        (bernoulli (2 * i) : ℂ) * (((2 * i + 1).ascFactorial (k - 1) : ℕ) : ℂ) /
          z ^ (2 * i + k) := by
    have hIco : Finset.Ico 1 n = Finset.Icc 1 (n - 1) := by
      ext i; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [Finset.mul_sum, hIco]
    exact Finset.sum_congr rfl fun i hi ↦
      iteratedDeriv_bernoulli_div_two_mul_pow (Finset.mem_Icc.mp hi).1 hk z
  rw [hsum_eq, hlog, polygammaStirlingSum_def]
  ring

/-- Relation between `iteratedDeriv (k + 1) (realStirlingSeriesRemainder n)` and the `k`-th
polygamma function `iteratedDeriv k Real.digamma` on `(0, ∞)` for `k ≥ 1`. -/
theorem iteratedDeriv_succ_realStirlingSeriesRemainder (n : ℕ) {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : 0 < x) :
    iteratedDeriv (k + 1) (realStirlingSeriesRemainder n) x =
      iteratedDeriv k Real.digamma x + (-1 : ℝ) ^ k * polygammaStirlingSum k (n - 1) x := by
  apply Complex.ofReal_injective
  rw [← iteratedDeriv_stirlingSeriesRemainder_ofReal n (k + 1) hx,
    iteratedDeriv_succ_stirlingSeriesRemainder n hk (Complex.ofReal_mem_slitPlane.2 hx),
    Complex.polygamma_ofReal k fun m ↦ by linarith]
  simp

/-- **Alzer's lower polygamma bracket** (Alzer 1997, Theorem 9): for every `k ≥ 1`, `n : ℕ`, and
`x > 0`, `S_k(2n; x) < (-1)^{k+1} ψ^{(k)}(x)`. -/
theorem polygammaStirlingSum_lt_neg_one_pow_mul_iteratedDeriv_digamma {k : ℕ} (hk : 1 ≤ k)
    (n : ℕ) {x : ℝ} (hx : 0 < x) :
    polygammaStirlingSum k (2 * n) x < (-1 : ℝ) ^ (k + 1) * iteratedDeriv k Real.digamma x := by
  have h := neg_one_pow_mul_iteratedDeriv_realStirlingSeriesRemainder_odd_pos n (k + 1) hx
  rw [iteratedDeriv_succ_realStirlingSeriesRemainder (2 * n + 1) hk hx] at h
  simp only [Nat.add_sub_cancel, mul_add] at h
  rw [← mul_assoc, ← pow_add, Odd.neg_one_pow (n := k + 1 + k) ⟨k, by omega⟩] at h
  linarith

/-- **Alzer's upper polygamma bracket** (Alzer 1997, Theorem 9): for every `k ≥ 1`, `n : ℕ`, and
`x > 0`, `(-1)^{k+1} ψ^{(k)}(x) < S_k(2n + 1; x)`. -/
theorem neg_one_pow_mul_iteratedDeriv_digamma_lt_polygammaStirlingSum {k : ℕ} (hk : 1 ≤ k)
    (n : ℕ) {x : ℝ} (hx : 0 < x) :
    (-1 : ℝ) ^ (k + 1) * iteratedDeriv k Real.digamma x < polygammaStirlingSum k (2 * n + 1) x := by
  have h := neg_one_pow_mul_iteratedDeriv_neg_realStirlingSeriesRemainder_even_pos n (k + 1) hx
  have hidx : 2 * n + 2 - 1 = 2 * n + 1 := by omega
  rw [iteratedDeriv_fun_neg, iteratedDeriv_succ_realStirlingSeriesRemainder (2 * n + 2) hk hx] at h
  simp only [hidx, mul_neg, mul_add] at h
  rw [← mul_assoc, ← pow_add, Odd.neg_one_pow (n := k + 1 + k) ⟨k, by omega⟩] at h
  linarith

end TauCeti
