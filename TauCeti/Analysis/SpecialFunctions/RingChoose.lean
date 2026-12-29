/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.RingTheory.Binomial
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.Polynomial.Exp.Integral
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.RingTheory.Binomial

/-!
# Generalized binomial coefficients as functions of the upper argument

The generalized binomial coefficient `Ring.choose r k` is a polynomial in `r`. This file gives its
derivative, which is the coefficient form of `d/dr (1 + t) ^ r = log (1 + t) (1 + t) ^ r`:

`d/dr (r choose k) = ∑_{j < k} (-1) ^ (k - j - 1) / (k - j) * (r choose j)`,

and bounds on the real half-line that are uniform in `k`: Pascal's rule gives
`|x choose k| ≤ 2 ^ (x + 1)` for `x ≥ -1`, hence `|x choose k| ≤ x 2 ^ x / k` for `x ≥ 0` and
`k ≥ 1`. Since `2 < e`, the second bound shows that `∫₀^∞ e^{-x} |x choose k| dx` is `O(1/k)`.
The derivative and an integration by parts give a recurrence in `k` for
`∫₀^∞ e^{-x} (x choose k) dx`.

## Main results

* `TauCeti.hasDerivAt_ringChoose`: the derivative in the upper argument.
* `TauCeti.abs_ringChoose_le_two_rpow`: `|x choose k| ≤ 2 ^ (x + 1)` for `x ≥ -1`.
* `TauCeti.abs_ringChoose_succ_le`: `|x choose (k + 1)| ≤ x 2 ^ x / (k + 1)` for `x ≥ 0`.
* `TauCeti.integral_exp_neg_mul_abs_ringChoose_succ_le`:
  `∫₀^∞ e^{-s} |s choose (k + 1)| ds ≤ 1/((1 - ln 2)² (k + 1))`.
* `TauCeti.integral_exp_neg_mul_ringChoose`: the recurrence for `∫₀^∞ e^{-s} (s choose k) ds`.
-/

public section

open Finset MeasureTheory Set
open scoped Nat

namespace TauCeti

section Deriv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- The derivative of `r ↦ (r choose (k + 1))` at `0` is `(-1) ^ k / (k + 1)`. -/
private theorem hasDerivAt_ringChoose_succ_zero (k : ℕ) :
    HasDerivAt (fun r : 𝕜 ↦ Ring.choose r (k + 1)) ((-1) ^ k / (k + 1)) 0 := by
  have hk : (k : 𝕜) + 1 ≠ 0 := Nat.cast_add_one_ne_zero k
  have h := ((hasDerivAt_id (0 : 𝕜)).mul
    ((differentiable_ringChoose (𝕜 := 𝕜) k (0 - 1)).hasDerivAt.comp_sub_const 0 1)).div_const
      ((k : 𝕜) + 1)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun r ↦ ?_)
  · simp
  · simp [eq_div_iff hk, mul_comm (Ring.choose r (k + 1)), Ring.add_one_mul_choose_add_one]

/-- **The derivative of a generalized binomial coefficient in its upper argument**:
`d/dr (r choose k) = ∑_{j < k} (-1) ^ (k - j - 1) / (k - j) * (r choose j)`. This is the coefficient
of `t ^ k` in `d/dr (1 + t) ^ r = log (1 + t) (1 + t) ^ r`. -/
theorem hasDerivAt_ringChoose (r : 𝕜) (k : ℕ) :
    HasDerivAt (fun r : 𝕜 ↦ Ring.choose r k)
      (∑ j ∈ range k, (-1) ^ (k - j - 1) / ((k : 𝕜) - j) * Ring.choose r j) r := by
  -- By Chu–Vandermonde `(r + h choose k) = ∑ⱼ (r choose j) (h choose (k - j))`; differentiate at
  -- `h = 0`, where the term `j = k` is constant.
  have hsum : HasDerivAt (fun h : 𝕜 ↦ ∑ j ∈ range (k + 1), Ring.choose r j * Ring.choose h (k - j))
      (∑ j ∈ range k, (-1) ^ (k - j - 1) / ((k : 𝕜) - j) * Ring.choose r j) (r - r) := by
    rw [sub_self]
    simp_rw [sum_range_succ, Nat.sub_self, Ring.choose_zero_right]
    refine (HasDerivAt.fun_sum fun j hj ↦ ?_).add_const _
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt (mem_range.1 hj)
    have h := (hasDerivAt_ringChoose_succ_zero (𝕜 := 𝕜) m).const_mul (Ring.choose r j)
    rw [show j + m + 1 - j = m + 1 by omega, Nat.add_sub_cancel, mul_comm]
    convert h using 3
    push_cast
    ring
  refine (hsum.comp_sub_const r r).congr_of_eventuallyEq (.of_forall fun s ↦ ?_)
  dsimp only
  rw [← Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ Ring.choose r i * Ring.choose (s - r) j),
    ← Ring.add_choose_eq k (Commute.all r (s - r)), add_sub_cancel]

end Deriv

/-- For real `x ≥ -1`, every generalized binomial coefficient satisfies
`|x choose k| ≤ 2 ^ (x + 1)`. -/
theorem abs_ringChoose_le_two_rpow {x : ℝ} (hx : -1 ≤ x) (k : ℕ) :
    |Ring.choose x k| ≤ 2 ^ (x + 1) := by
  -- On `[-1, 0]` all the coefficients are at most `1` in modulus.
  have hbase {y : ℝ} (hy : -1 ≤ y) (hy0 : y ≤ 0) (k : ℕ) : |Ring.choose y k| ≤ 1 := by
    have h := norm_multichoose_le_of_norm_le (w := -y) (r := 1)
      (by rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith) k
    rw [Ring.multichoose_one, Real.norm_eq_abs] at h
    rw [← neg_neg y, Ring.choose_neg']
    simpa [Units.smul_def, abs_mul] using h
  -- Pascal's rule doubles the bound at each unit step.
  have hstep (n : ℕ) : ∀ y : ℝ, -1 ≤ y → y ≤ n → ∀ k : ℕ, |Ring.choose y k| ≤ 2 ^ (y + 1) := by
    induction n with
    | zero =>
      intro y hy hy0 k
      exact (hbase hy (by simpa using hy0) k).trans
        (Real.one_le_rpow one_le_two (by linarith))
    | succ n ih =>
      intro y hy hyn k
      rcases le_total y 0 with hy0 | hy0
      · exact (hbase hy hy0 k).trans (Real.one_le_rpow one_le_two (by linarith))
      have hprev := ih (y - 1) (by linarith) (by push_cast at hyn; linarith)
      rw [sub_add_cancel] at hprev
      rw [Real.rpow_add_one two_ne_zero, mul_two]
      cases k with
      | zero =>
        have := Real.one_le_rpow one_le_two hy0
        simp only [Ring.choose_zero_right, abs_one]
        linarith
      | succ k =>
        have hp := Ring.choose_succ_succ (y - 1) k
        rw [sub_add_cancel] at hp
        rw [hp]
        exact (abs_add_le _ _).trans (add_le_add (hprev k) (hprev (k + 1)))
  exact hstep ⌈x⌉₊ x hx (Nat.le_ceil x) k

/-- For real `x ≥ 0`, `|x choose (k + 1)| ≤ x 2 ^ x / (k + 1)`. -/
theorem abs_ringChoose_succ_le {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    |Ring.choose x (k + 1)| ≤ x * 2 ^ x / (k + 1) := by
  have h := abs_ringChoose_le_two_rpow (x := x - 1) (by linarith) k
  rw [sub_add_cancel] at h
  rw [le_div_iff₀ (by positivity), ← abs_of_pos (Nat.cast_add_one_pos (α := ℝ) k), ← abs_mul,
    mul_comm, Ring.add_one_mul_choose_add_one, abs_mul, abs_of_nonneg hx]
  gcongr

section Integral

/-- `0 < 1 - ln 2`: the exponential `e^{-s}` dominates `2^s`. -/
private theorem one_sub_log_two_pos : 0 < 1 - Real.log 2 :=
  sub_pos.2 (Real.log_two_lt_d9.trans (by norm_num))

/-- `e^{-s} |s choose (k + 1)| ≤ s e^{-(1 - ln 2)s}/(k + 1)` for `s ≥ 0`. -/
theorem exp_neg_mul_abs_ringChoose_succ_le {s : ℝ} (hs : 0 ≤ s) (k : ℕ) :
    Real.exp (-s) * |Ring.choose s (k + 1)| ≤
      s * Real.exp (-((1 - Real.log 2) * s)) / (k + 1) := by
  have he : Real.exp (-((1 - Real.log 2) * s)) = Real.exp (-s) * 2 ^ s := by
    rw [Real.rpow_def_of_pos two_pos, ← Real.exp_add]
    ring_nf
  rw [he]
  calc _ ≤ Real.exp (-s) * (s * 2 ^ s / (k + 1)) := by
        gcongr
        exact abs_ringChoose_succ_le hs k
    _ = _ := by ring

/-- `s ↦ e^{-s} (s choose k)` is integrable on `(0, ∞)`. -/
theorem integrableOn_exp_neg_mul_ringChoose (k : ℕ) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-s) * Ring.choose s k) (Ioi 0) := by
  simp_rw [TauCeti.Ring.choose_eq_inv_factorial_mul_eval_descPochhammer]
  refine ((Polynomial.integrableOn_eval_mul_exp_neg_Ioi (descPochhammer ℝ k)).const_mul
    (k ! : ℝ)⁻¹).congr (.of_forall fun s ↦ ?_)
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  ring

/-- `∫₀^∞ e^{-s} |s choose (k + 1)| ds ≤ 1/((1 - ln 2)² (k + 1))`. -/
theorem integral_exp_neg_mul_abs_ringChoose_succ_le (k : ℕ) :
    ∫ s in Ioi (0 : ℝ), Real.exp (-s) * |Ring.choose s (k + 1)| ≤
      ((1 - Real.log 2) ^ 2 * (k + 1))⁻¹ := by
  have hint := (integrableOn_pow_mul_exp_neg_mul_Ioi 1 one_sub_log_two_pos).div_const ((k : ℝ) + 1)
  calc _ ≤ ∫ s in Ioi (0 : ℝ), s ^ 1 * Real.exp (-((1 - Real.log 2) * s)) / (k + 1) := by
        refine setIntegral_mono_on ?_ hint measurableSet_Ioi
          fun s hs ↦ by simpa using exp_neg_mul_abs_ringChoose_succ_le (le_of_lt hs) k
        simpa [abs_mul, IntegrableOn] using (integrableOn_exp_neg_mul_ringChoose (k + 1)).abs
    _ = _ := by
        rw [integral_div, integral_pow_mul_exp_neg_mul_Ioi 1 one_sub_log_two_pos]
        simp [div_eq_mul_inv, mul_comm]

/-- Integration by parts: for `k ≥ 1`, `∫₀^∞ e^{-s} (s choose k) ds` is the combination
`∑_{j < k} (-1)^(k - j - 1)/(k - j) ∫₀^∞ e^{-s} (s choose j) ds` of the same integrals with smaller
lower index. -/
theorem integral_exp_neg_mul_ringChoose {k : ℕ} (hk : k ≠ 0) :
    ∫ s in Ioi (0 : ℝ), Real.exp (-s) * Ring.choose s k =
      ∑ j ∈ range k, (-1) ^ (k - j - 1) / ((k : ℝ) - j) *
        ∫ s in Ioi (0 : ℝ), Real.exp (-s) * Ring.choose s j := by
  have hterm (j : ℕ) := (integrableOn_exp_neg_mul_ringChoose j).const_mul
    ((-1) ^ (k - j - 1) / ((k : ℝ) - j))
  have hswap (s : ℝ) : Real.exp (-s) *
      (∑ j ∈ range k, (-1) ^ (k - j - 1) / ((k : ℝ) - j) * Ring.choose s j) =
      ∑ j ∈ range k, (-1) ^ (k - j - 1) / ((k : ℝ) - j) * (Real.exp (-s) * Ring.choose s j) := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ ↦ by ring
  have hsum := integrable_finsetSum (range k) fun j _ ↦ hterm j
  have hderiv (s : ℝ) : HasDerivAt (fun s : ℝ ↦ Real.exp (-s) * Ring.choose s k)
      ((∑ j ∈ range k, (-1) ^ (k - j - 1) / ((k : ℝ) - j) * (Real.exp (-s) * Ring.choose s j)) -
        Real.exp (-s) * Ring.choose s k) s := by
    refine ((hasDerivAt_neg s).exp.mul (hasDerivAt_ringChoose s k)).congr_deriv ?_
    rw [hswap]
    ring
  have hint := integrableOn_exp_neg_mul_ringChoose k
  -- The function and its derivative are integrable, so it tends to `0` at `∞`; it vanishes at `0`.
  have h := integral_Ioi_of_hasDerivAt_of_integrableOn
    (hderiv 0).continuousAt.continuousWithinAt (fun s _ ↦ hderiv s) (hsum.sub hint) hint
  rw [integral_sub hsum hint, integral_finsetSum _ fun j _ ↦ hterm j] at h
  simp_rw [integral_const_mul] at h
  rw [Ring.choose_zero_pos ℝ (Nat.pos_of_ne_zero hk), mul_zero, neg_zero] at h
  linarith

end Integral

end TauCeti
