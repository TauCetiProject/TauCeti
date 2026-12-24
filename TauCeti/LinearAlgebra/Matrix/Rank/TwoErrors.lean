/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.Analysis.Matrix.ApproximateInverse
import TauCeti.Analysis.Matrix.Normed
import TauCeti.LinearAlgebra.Matrix.AbsoluteValue
import TauCeti.LinearAlgebra.Matrix.Determinant.IdealDivisibility

/-!
# Ranks under a small and a divisible error

Let `p > 1` be an integer, and write the identity matrix of size `N` over `ℝ` as `1 = Z + G + E`,
with the entries of `Z` in `p ^ (-b) ℤ`, those of `G` in `p ^ q ℤ` and a small real error `E`.
This file bounds the rank of `Z` from below.

If `ε₁ = ∑ i j, |E i j| < 1`, then `1 - E` has nonzero determinant. As `1 - E = Z + G`, the
determinant is a nonzero element of `p ^ k ℤ` for `k = q (N - rank Z) - b rank Z`
(`Matrix.exists_det_add_eq_zpow_mul_of_rank_le`), so it is at least `p ^ k` in absolute value. By
the `ℓ¹` form of Hadamard's inequality it is at most `∏ i, (1 + ∑ j, |E i j|) ≤ exp ε₁`. Comparing
the two bounds, `rank Z ≥ (q N - ε₁ log_p e) / (q + b)`, where `e` is Euler's number.

Theorem 2.1 of OpenAI's *Arithmetic tensor geometry* states a bound of this kind for `p = 2`,
for flattenings of tensors.

## Main results

* `Matrix.le_rank_of_add_add_eq_one`: if `Z + G + E = 1` over `ℝ`, with `Z` and `G` as above, and
  `ε₁ = ∑ i j, |E i j| < 1`, then `(q N - ε₁ log_p e) / (q + b) ≤ rank Z`.

## References

* OpenAI, *Arithmetic tensor geometry*, December 11, 2026 edition, Theorem 2.1 (p. 6); not peer
  reviewed.
-/

public section

open Finset
open scoped Matrix.Norms.Operator

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The rank under a small and a divisible error.** Let `p > 1`, `b` and `q` be natural numbers
and write the identity matrix of size `N` as `Z + G + E` over `ℝ`, with the entries of `Z` in
`p ^ (-b) ℤ`, the entries of `G` in `p ^ q ℤ`, and `ε₁ = ∑ i j, |E i j| < 1`. Then
`rank Z ≥ (q N - ε₁ log_p e) / (q + b)`. -/
theorem le_rank_of_add_add_eq_one {p b q : ℕ} (hp : 1 < p) {Z G E : Matrix n n ℝ}
    (hsum : Z + G + E = 1) (hZ : ∀ i j, ∃ k : ℤ, Z i j = k / (p : ℝ) ^ b)
    (hG : ∀ i j, ∃ k : ℤ, G i j = (p : ℝ) ^ q * k) (hE : ∑ i, ∑ j, |E i j| < 1) :
    ((q : ℝ) * Fintype.card n - (∑ i, ∑ j, |E i j|) * Real.logb p (Real.exp 1)) / (q + b) ≤
      Z.rank := by
  set ε₁ := ∑ i, ∑ j, |E i j|
  have hε₀ : 0 ≤ ε₁ := sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ abs_nonneg _
  have hZG : Z + G = 1 + -E := by rw [← sub_eq_add_neg, ← hsum, add_sub_cancel_right]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (zero_lt_one.trans hp)
  obtain ⟨m, hm⟩ := exists_det_add_eq_zpow_mul_of_rank_le (K := ℝ) (p := p) (r := Z.rank)
    (by exact_mod_cast hp0.ne') le_rfl (fun i j ↦ by simpa using hZ i j)
    (fun i j ↦ by simpa using hG i j)
  simp only [Int.cast_natCast, hZG] at hm
  set k : ℤ := (q : ℤ) * (Fintype.card n - Z.rank) - b * Z.rank
  -- The determinant of `1 - E` is nonzero, since the rows of `E` are small, so it is a nonzero
  -- integer multiple of `p ^ k` ...
  have hlower : (p : ℝ) ^ k ≤ |(1 + -E).det| := by
    have hm0 : m ≠ 0 := by
      rintro rfl
      have hnorm : ‖E‖ < 1 := (linfty_opNorm_le_of_sum_norm_le hε₀ fun i ↦
        single_le_sum (fun i _ ↦ sum_nonneg fun j _ ↦ abs_nonneg (E i j)) (mem_univ i)).trans_lt hE
      refine (det_ne_zero_and_norm_inv_mulVec_sub_le (1 + -E) 1 ?_ 0 0).1 (by simpa using hm)
      simpa using hnorm
    rw [hm, abs_mul, abs_of_pos (zpow_pos hp0 k)]
    exact le_mul_of_one_le_right (zpow_pos hp0 k).le (by exact_mod_cast Int.one_le_abs hm0)
  -- ... and at most `exp ε₁` by Hadamard's bound.
  have hupper : |(1 + -E).det| ≤ Real.exp ε₁ := by
    simpa using (abs_det_one_add_le_prod_one_add_sum_abs (-E)).trans
      (Real.prod_one_add_le_exp_sum _ fun i ↦ sum_nonneg fun j _ ↦ abs_nonneg _)
  have hlog : (k : ℝ) * Real.log p ≤ ε₁ := by
    rw [← Real.log_zpow, ← Real.log_exp ε₁]
    exact Real.log_le_log (zpow_pos hp0 k) (hlower.trans hupper)
  have hlogp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp)
  have hlogb : Real.logb p (Real.exp 1) = (Real.log p)⁻¹ := by
    rw [Real.logb, Real.log_exp, one_div]
  have hk : (k : ℝ) = q * (Fintype.card n - Z.rank) - b * Z.rank := by
    simp [k]
  rcases Nat.eq_zero_or_pos (q + b) with hqb | hqb
  · have : (q : ℝ) + b = 0 := by exact_mod_cast hqb
    rw [this, div_zero]
    positivity
  · rw [div_le_iff₀ (by exact_mod_cast hqb), hlogb]
    rw [← le_div_iff₀ hlogp, hk, div_eq_mul_inv] at hlog
    linarith

end Matrix
