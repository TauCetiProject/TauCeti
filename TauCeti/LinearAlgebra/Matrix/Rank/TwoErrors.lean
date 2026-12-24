/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Normed.Ring.Units
import TauCeti.Analysis.Matrix.Normed
import TauCeti.LinearAlgebra.Matrix.AbsoluteValue
import TauCeti.LinearAlgebra.Matrix.Determinant.IdealDivisibility

/-!
# Ranks under a small and a divisible error

Let `p > 1` be an integer, and write the identity matrix of size `N` over `ℝ` as `1 = Z + G + E`,
with the entries of `Z` in `p ^ (-b) ℤ`, those of `G` in `p ^ q ℤ` and a small real error `E`.
This file bounds the rank of `Z` from below in terms of `ε₁ = ∑ i j, |E i j|`.

If every row of `E` has `ℓ¹` norm less than `1`, for instance if `ε₁ < 1`, then `1 - E` is
invertible, so its determinant is nonzero. As `1 - E = Z + G`, the determinant lies in `p ^ k ℤ`
for `k = q (N - rank Z) - b rank Z` (`Matrix.exists_det_add_eq_zpow_mul_of_rank_le`), so it is at
least `p ^ k` in absolute value. By the `ℓ¹` form of Hadamard's inequality it is at most
`∏ i, (1 + ∑ j, |E i j|) ≤ exp ε₁`. Comparing the two bounds,
`rank Z ≥ (q N - ε₁ log_p e) / (q + b)`, where `e` is Euler's number.

Theorem 2.1 of OpenAI's *Arithmetic tensor geometry* states a bound of this kind for `p = 2`,
for flattenings of tensors.

## Main results

* `Matrix.le_rank_of_add_add_eq_one`: if `Z + G + E = 1` over `ℝ`, with `Z` and `G` as above, and
  `∑ j, |E i j| < 1` for every row `i`, then `(q N - ε₁ log_p e) / (q + b) ≤ rank Z` for
  `ε₁ = ∑ i j, |E i j|`.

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
`p ^ (-b) ℤ`, the entries of `G` in `p ^ q ℤ`, and `∑ j, |E i j| < 1` for every row `i`. Then
`rank Z ≥ (q N - ε₁ log_p e) / (q + b)` for `ε₁ = ∑ i j, |E i j|`. -/
theorem le_rank_of_add_add_eq_one {p b q : ℕ} (hp : 1 < p) {Z G E : Matrix n n ℝ}
    (hsum : Z + G + E = 1) (hZ : ∀ i j, ∃ k : ℤ, Z i j = k / (p : ℝ) ^ b)
    (hG : ∀ i j, ∃ k : ℤ, G i j = (p : ℝ) ^ q * k) (hE : ∀ i, ∑ j, |E i j| < 1) :
    ((q : ℝ) * Fintype.card n - (∑ i, ∑ j, |E i j|) * Real.logb p (Real.exp 1)) / (q + b) ≤
      Z.rank := by
  set ε₁ := ∑ i, ∑ j, |E i j|
  have hZG : Z + G = 1 - E := by rw [← hsum, add_sub_cancel_right]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (zero_lt_one.trans hp)
  obtain ⟨m, hm⟩ := exists_det_add_eq_zpow_mul_of_rank_le (K := ℝ) (p := p) (r := Z.rank)
    (by exact_mod_cast hp0.ne') le_rfl (fun i j ↦ by simpa using hZ i j)
    (fun i j ↦ by simpa using hG i j)
  simp only [Int.cast_natCast, hZG] at hm
  set k : ℤ := (q : ℤ) * (Fintype.card n - Z.rank) - b * Z.rank
  -- The determinant of `1 - E` is nonzero, since the rows of `E` are small, so it is a nonzero
  -- integer multiple of `p ^ k` ...
  have hlower : (p : ℝ) ^ k ≤ |(1 - E).det| := by
    have hm0 : m ≠ 0 := by
      rintro rfl
      have hnorm : ‖E‖ < 1 := by
        rw [linfty_opNorm_eq_norm_map_abs_mulVec_one, pi_norm_lt_iff one_pos]
        intro i
        simpa [mulVec, dotProduct, abs_of_nonneg (sum_nonneg fun j _ ↦ abs_nonneg (E i j))]
          using hE i
      exact ((isUnit_iff_isUnit_det _).1 (isUnit_one_sub_of_norm_lt_one hnorm)).ne_zero
        (by simpa using hm)
    rw [hm, abs_mul, abs_of_pos (zpow_pos hp0 k)]
    exact le_mul_of_one_le_right (zpow_pos hp0 k).le (by exact_mod_cast Int.one_le_abs hm0)
  -- ... and at most `exp ε₁` by Hadamard's bound.
  have hupper : |(1 - E).det| ≤ Real.exp ε₁ := by
    simpa [sub_eq_add_neg] using (abs_det_one_add_le_prod_one_add_sum_abs (-E)).trans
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
