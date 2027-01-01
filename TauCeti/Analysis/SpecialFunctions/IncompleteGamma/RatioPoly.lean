/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Exp.PartialSums.Coeff

/-!
# The polynomials of the fixed-ratio expansions of the incomplete Gamma functions

Divided by `(λa)^a e^{−λa}/a`, the functions `γ(a, λa)` for fixed `0 < λ < 1` and `Γ(a, λa)` for
fixed `λ > 1` have expansions in powers of `a^{−1}` whose coefficients are, up to sign,
`b_k(λ)/(λ − 1)^{2k+1}` (DLMF 8.11.6–8.11.7), where `b_0 = 1` and
`b_{k+1}(λ) = λ(1 − λ) b_k′(λ) + (2k + 1) λ b_k(λ)` (DLMF 8.11.9). For `k ≥ 1`, `b_k(λ) = λ p_k(λ)`
with `p_k` the numerator polynomials `TauCeti.expPartialSumPoly` of the expansion of the exponential
partial sums, so the positivity and size of `b_k` follow from those of `p_k`.

## Main definitions

* `TauCeti.incompleteGammaRatioPoly`: the polynomials `b_k ∈ ℤ[X]`.

## Main results

* `TauCeti.incompleteGammaRatioPoly_succ`: the recurrence DLMF 8.11.9;
* `TauCeti.incompleteGammaRatioPoly_succ_eq_X_mul`: `b_{k+1}(λ) = λ p_{k+1}(λ)`;
* `TauCeti.aeval_incompleteGammaRatioPoly_nonneg`, `TauCeti.aeval_incompleteGammaRatioPoly_mono`:
  `b_k` is nonnegative and monotone on `[0, ∞)`;
* `TauCeti.norm_aeval_incompleteGammaRatioPoly_le`: `‖b_k(w)‖ ≤ (2k − 1)‼ (1 + ‖w‖)^k`.

## References

* NIST Digital Library of Mathematical Functions, 8.11.8–8.11.9, <https://dlmf.nist.gov/8.11.iii>.
-/

public section

noncomputable section

open Polynomial
open scoped Nat

namespace TauCeti

/-- The polynomials `b_k(λ)` of DLMF 8.11.8–8.11.9: `b_0 = 1` and
`b_{k+1}(λ) = λ(1 − λ) b_k′(λ) + (2k + 1) λ b_k(λ)`. -/
def incompleteGammaRatioPoly : ℕ → ℤ[X]
  | 0 => 1
  | k + 1 =>
      X * (1 - X) * (incompleteGammaRatioPoly k).derivative +
        C (2 * (k : ℤ) + 1) * X * incompleteGammaRatioPoly k

/-- `b_0 = 1`. -/
@[simp]
theorem incompleteGammaRatioPoly_zero : incompleteGammaRatioPoly 0 = 1 := by
  rw [incompleteGammaRatioPoly]

/-- **DLMF 8.11.9**: `b_{k+1}(λ) = λ(1 − λ) b_k′(λ) + (2k + 1) λ b_k(λ)`. -/
theorem incompleteGammaRatioPoly_succ (k : ℕ) :
    incompleteGammaRatioPoly (k + 1) =
      X * (1 - X) * (incompleteGammaRatioPoly k).derivative +
        C (2 * (k : ℤ) + 1) * X * incompleteGammaRatioPoly k := by
  rw [incompleteGammaRatioPoly]

/-- For `k ≥ 1`, `b_k(λ) = λ p_k(λ)`, with `p_k` the numerator polynomials
`TauCeti.expPartialSumPoly` of the expansion of the exponential partial sums. -/
theorem incompleteGammaRatioPoly_succ_eq_X_mul (k : ℕ) :
    incompleteGammaRatioPoly (k + 1) = X * expPartialSumPoly (k + 1) := by
  induction k with
  | zero => simp [incompleteGammaRatioPoly_succ]
  | succ k ih =>
    rw [incompleteGammaRatioPoly_succ, ih, expPartialSumPoly_succ (k + 1)]
    simp only [derivative_mul, derivative_X, one_mul, map_add, map_mul, map_one]
    ring

/-- `b_1(λ) = λ` (DLMF 8.11.8). -/
@[simp]
theorem incompleteGammaRatioPoly_one : incompleteGammaRatioPoly 1 = X := by
  simp [incompleteGammaRatioPoly_succ_eq_X_mul]

/-- `b_2(λ) = λ(2λ + 1)` (DLMF 8.11.8). -/
theorem incompleteGammaRatioPoly_two : incompleteGammaRatioPoly 2 = X * (2 * X + 1) := by
  rw [incompleteGammaRatioPoly_succ_eq_X_mul, expPartialSumPoly_two, add_comm 1]

/-- `b_k(x) ≥ 0` for `x ≥ 0`. -/
theorem aeval_incompleteGammaRatioPoly_nonneg {R : Type*} [CommRing R] [PartialOrder R]
    [IsOrderedRing R] (k : ℕ) {x : R} (hx : 0 ≤ x) :
    0 ≤ aeval x (incompleteGammaRatioPoly k) := by
  rcases k with _ | k
  · simp
  · rw [incompleteGammaRatioPoly_succ_eq_X_mul, map_mul, aeval_X]
    exact mul_nonneg hx (zero_le_one.trans (one_le_aeval_expPartialSumPoly _ hx))

/-- `b_k` is monotone on `[0, ∞)`. -/
theorem aeval_incompleteGammaRatioPoly_mono {R : Type*} [CommRing R] [PartialOrder R]
    [IsOrderedRing R] (k : ℕ) {x y : R} (hx : 0 ≤ x) (hxy : x ≤ y) :
    aeval x (incompleteGammaRatioPoly k) ≤ aeval y (incompleteGammaRatioPoly k) := by
  rcases k with _ | k
  · simp
  · simp only [incompleteGammaRatioPoly_succ_eq_X_mul, map_mul, aeval_X]
    exact mul_le_mul hxy (aeval_expPartialSumPoly_mono _ hx hxy)
      (zero_le_one.trans (one_le_aeval_expPartialSumPoly _ hx)) (hx.trans hxy)

/-- `‖b_k(w)‖ ≤ (2k − 1)‼ (1 + ‖w‖)^k`. -/
theorem norm_aeval_incompleteGammaRatioPoly_le {A : Type*} [SeminormedRing A] [NormOneClass A]
    (k : ℕ) (w : A) :
    ‖aeval w (incompleteGammaRatioPoly k)‖ ≤ ((2 * k - 1)‼ : ℝ) * (1 + ‖w‖) ^ k := by
  rcases k with _ | k
  · simp
  · rw [incompleteGammaRatioPoly_succ_eq_X_mul, map_mul, aeval_X]
    calc ‖w * aeval w (expPartialSumPoly (k + 1))‖
        ≤ (1 + ‖w‖) * (((2 * (k + 1) - 1)‼ : ℝ) * (1 + ‖w‖) ^ (k + 1 - 1)) :=
          (norm_mul_le _ _).trans (mul_le_mul (by linarith)
            (norm_aeval_expPartialSumPoly_le _ w) (norm_nonneg _) (by positivity))
      _ = _ := by rw [Nat.add_sub_cancel]; ring

end TauCeti
