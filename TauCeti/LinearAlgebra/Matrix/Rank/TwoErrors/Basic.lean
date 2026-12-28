/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.Analysis.InnerProductSpace.NormDet.Frobenius
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.ProjectionBounds
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.Normed
import TauCeti.LinearAlgebra.Matrix.AbsoluteValue
import TauCeti.LinearAlgebra.Matrix.Determinant.IdealDivisibility
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Ranks under a small and a divisible error

Let `p > 1` be an integer, and write the identity matrix of size `N` over `ℝ` as `1 = Z + G + E`,
with the entries of `Z` in `p ^ (-b) ℤ`, those of `G` in `p ^ q ℤ` and a small real error `E`.
This file bounds the rank of `Z` from below in two ways: in terms of `ε₁ = ∑ i j, |E i j|`, and in
terms of the Frobenius norm `‖E‖_F`.

If every row of `E` has `ℓ¹` norm less than `1`, for instance if `ε₁ < 1`, then `1 - E` is
invertible, so its determinant is nonzero. As `1 - E = Z + G`, the determinant lies in `p ^ k ℤ`
for `k = q (N - rank Z) - b rank Z` (`Matrix.exists_det_add_eq_zpow_mul_of_rank_le`), so it is at
least `p ^ k` in absolute value. By the `ℓ¹` form of Hadamard's inequality it is at most
`∏ i, (1 + ∑ j, |E i j|) ≤ exp ε₁`. Comparing the two bounds,
`rank Z ≥ (q N - ε₁ log_p e) / (q + b)`, where `e` is Euler's number.

If instead the error is small in the Frobenius norm, `‖E‖_F² ≤ ε² N` with `0 ≤ ε < 1`, then
`1 - E` need not be invertible. Every fixed vector of `E` is a vector that `E` does not shrink, so
the space of fixed vectors has dimension at most `‖E‖_F²`, and `1 - E` has rank
`s ≥ (1 - ε²) N` (`Matrix.card_sub_rank_one_sub_le_frobenius_norm_sq`). A nonzero `s × s` minor of
`1 - E = Z + G` lies in `p ^ (q (s - rank Z) - b rank Z) ℤ`, and by the Frobenius bound on
determinants (`Matrix.norm_det_le_frobenius_norm_div_sqrt_pow`) it is at most
`(1 + ‖E‖_F / √s) ^ s` in absolute value. This gives
`rank Z ≥ (1 - ε²) N (q - log_p (1 + ε / √(1 - ε²))) / (q + b)`.

Theorem 2.1 of OpenAI's *Arithmetic tensor geometry* states a bound of this kind for `p = 2`,
for flattenings of tensors.

## Main results

* `Matrix.le_rank_of_add_add_eq_one`: if `Z + G + E = 1` over `ℝ`, with `Z` and `G` as above, and
  `∑ j, |E i j| < 1` for every row `i`, then `(q N - ε₁ log_p e) / (q + b) ≤ rank Z` for
  `ε₁ = ∑ i j, |E i j|`.
* `Matrix.rank_one_sub_mul_le_rank_mul_of_add_add_eq_one`: if `Z + G + E = 1` and
  `‖E‖_F ≤ t √s` for the rank `s` of `1 - E`, then `s (q - log_p (1 + t)) ≤ rank Z (q + b)`.
* `Matrix.le_rank_of_add_add_eq_one_of_frobenius_norm_sq_le`: if `Z + G + E = 1` and
  `‖E‖_F² ≤ ε² N` with `ε ≥ 0`, then
  `(1 - ε²) N (q - log_p (1 + ε / √(1 - ε²))) / (q + b) ≤ rank Z`.
* `Matrix.le_rank_of_add_add_eq_of_submatrix_eq_one`: the same bound with `N = |ν|` when
  `Z + G + E = Y` for a matrix `Y` with `|κ| ≥ 1` identity blocks of size `|ν|` on disjoint entries
  and `‖E‖_F² ≤ ε² |κ| |ν|`, applied to the block carrying the least part of `‖E‖_F²`.

## References

* OpenAI, *Arithmetic tensor geometry*, December 11, 2026 edition, Theorem 2.1 (p. 6); not peer
  reviewed.
-/

public section

open Finset

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.Operator in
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
  set k : ℤ := (q : ℤ) * (Fintype.card n - Z.rank) - b * Z.rank
  -- The determinant of `1 - E` is nonzero, since the rows of `E` are small, so it is a nonzero
  -- integer multiple of `p ^ k` ...
  have hdet : (Z + G).det ≠ 0 := by
    have hnorm : ‖E‖ < 1 := by
      rw [linfty_opNorm_eq_norm_map_abs_mulVec_one, pi_norm_lt_iff one_pos]
      intro i
      simpa [mulVec, dotProduct, abs_of_nonneg (sum_nonneg fun j _ ↦ abs_nonneg (E i j))]
        using hE i
    rw [hZG]
    exact ((isUnit_iff_isUnit_det _).1 (isUnit_one_sub_of_norm_lt_one hnorm)).ne_zero
  have hlower : (p : ℝ) ^ k ≤ |(1 - E).det| := by
    simpa [hZG] using zpow_le_abs_det_add_of_rank_le (K := ℝ) (p := p) (r := Z.rank)
      (by exact_mod_cast hp0.ne') le_rfl (fun i j ↦ by simpa using hZ i j)
      (fun i j ↦ by simpa using hG i j) hdet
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

open scoped Matrix.Norms.Frobenius in
/-- **The rank under a divisible error and a Frobenius error bounded by the rank of `1 - E`.** Let
`p > 1`, `b` and `q` be natural numbers and write the identity matrix as `Z + G + E` over `ℝ`, with
the entries of `Z` in `p ^ (-b) ℤ` and those of `G` in `p ^ q ℤ`. If `1 - E` has rank `s` and
`‖E‖_F ≤ t √s`, then `s (q - log_p (1 + t)) ≤ rank Z (q + b)`. -/
theorem rank_one_sub_mul_le_rank_mul_of_add_add_eq_one {p b q : ℕ} (hp : 1 < p)
    {Z G E : Matrix n n ℝ} (hsum : Z + G + E = 1) (hZ : ∀ i j, ∃ k : ℤ, Z i j = k / (p : ℝ) ^ b)
    (hG : ∀ i j, ∃ k : ℤ, G i j = (p : ℝ) ^ q * k) {t : ℝ}
    (hE : ‖E‖ ≤ t * √((1 - E).rank : ℝ)) :
    (1 - E).rank * (q - Real.logb p (1 + t)) ≤ Z.rank * (q + b) := by
  set s := (1 - E).rank
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (zero_lt_one.trans hp)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  rcases Nat.eq_zero_or_pos s with hs0 | hs0
  · rw [hs0, Nat.cast_zero, zero_mul]
    positivity
  -- Choose a nonzero `s × s` minor `B` of `1 - E = Z + G`.
  obtain ⟨r, c, hdet⟩ := le_rank_iff_exists_det_submatrix_ne_zero.1 (le_refl s)
  set B := (1 - E).submatrix r c
  have hZG : Z + G = 1 - E := by rw [← hsum, add_sub_cancel_right]
  have hB : B = Z.submatrix r c + G.submatrix r c := by
    ext i j
    simp [B, ← hZG]
  -- Its determinant is a nonzero multiple of `p ^ k` ...
  set k : ℤ := (q : ℤ) * (s - Z.rank) - b * Z.rank
  have hlower : (p : ℝ) ^ k ≤ |B.det| := by
    have h := zpow_le_abs_det_add_of_rank_le (K := ℝ) (p := p) (by exact_mod_cast hp0.ne')
      (rank_submatrix_le_of_finite_width Z r c) (fun i j ↦ by simpa using hZ (r i) (c j))
      (fun i j ↦ by simpa using hG (r i) (c j)) (hB ▸ hdet)
    rwa [← hB, Fintype.card_fin, Int.cast_natCast] at h
  -- ... and at most `(1 + t) ^ s`, since `‖B‖_F ≤ ‖1‖_F + ‖E‖_F ≤ (1 + t) √s`.
  have hs' : (0 : ℝ) < √s := Real.sqrt_pos.2 (by exact_mod_cast hs0)
  have hBnorm : ‖B‖ ≤ (1 + t) * √s := by
    have h1 : ‖(1 : Matrix n n ℝ).submatrix r c‖ ≤ √s := by
      calc ‖(1 : Matrix n n ℝ).submatrix r c‖ =
            ‖((1 : Matrix n n ℝ).submatrix r id).submatrix id c‖ := by
            rw [submatrix_submatrix, Function.id_comp, Function.comp_id]
        _ ≤ ‖(1 : Matrix n n ℝ).submatrix r id‖ :=
            frobenius_norm_submatrix_le _ Function.injective_id c.injective
        _ = √s := by
            rw [← Real.sqrt_sq (norm_nonneg _), frobenius_norm_sq_eq_sum_norm_sq]
            congr 1
            simp only [submatrix_apply]
            simp [Matrix.one_apply]
    have h2 := (frobenius_norm_submatrix_le E r.injective c.injective).trans hE
    have hB' : B = (1 : Matrix n n ℝ).submatrix r c - E.submatrix r c := by
      ext i j
      simp [B]
    calc ‖B‖ = ‖(1 : Matrix n n ℝ).submatrix r c - E.submatrix r c‖ := by rw [hB']
      _ ≤ √s + t * √s := (norm_sub_le _ _).trans (add_le_add h1 h2)
      _ = _ := by ring
  have hupper : |B.det| ≤ (1 + t) ^ s := by
    have h := norm_det_le_frobenius_norm_div_sqrt_pow B
    rw [Fintype.card_fin, Real.norm_eq_abs] at h
    exact h.trans (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hs').2 hBnorm) s)
  -- Compare the two bounds in base `p`.
  have hk := Real.logb_le_logb_of_le hp1 (zpow_pos hp0 k) (hlower.trans hupper)
  rw [← Real.rpow_intCast, Real.logb_rpow hp0 hp1.ne', Real.logb_pow] at hk
  have hk' : (k : ℝ) = q * (s - Z.rank) - b * Z.rank := by simp [k]
  linarith

open scoped Matrix.Norms.Frobenius in
/-- **The rank under a divisible error and an error small in the Frobenius norm.** Let `p > 1`,
`b` and `q` be natural numbers and write the identity matrix of size `N` as `Z + G + E` over `ℝ`,
with the entries of `Z` in `p ^ (-b) ℤ` and those of `G` in `p ^ q ℤ`. If `‖E‖_F² ≤ ε² N` with
`ε ≥ 0`, then `rank Z ≥ (1 - ε²) N (q - log_p (1 + ε / √(1 - ε²))) / (q + b)`. For `ε ≥ 1` the
bound is at most zero, as `√(1 - ε²) = 0` in Mathlib. -/
theorem le_rank_of_add_add_eq_one_of_frobenius_norm_sq_le {p b q : ℕ} (hp : 1 < p)
    {Z G E : Matrix n n ℝ} (hsum : Z + G + E = 1) (hZ : ∀ i j, ∃ k : ℤ, Z i j = k / (p : ℝ) ^ b)
    (hG : ∀ i j, ∃ k : ℤ, G i j = (p : ℝ) ^ q * k) {ε : ℝ} (hε : 0 ≤ ε)
    (hE : ‖E‖ ^ 2 ≤ ε ^ 2 * Fintype.card n) :
    (1 - ε ^ 2) * Fintype.card n * (q - Real.logb p (1 + ε / √(1 - ε ^ 2))) / (q + b) ≤
      Z.rank := by
  set N : ℝ := (Fintype.card n : ℝ)
  set L := Real.logb p (1 + ε / √(1 - ε ^ 2))
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hqb : (0 : ℝ) ≤ q + b := by positivity
  -- For `ε ≥ 1` the square root vanishes and the bound is at most zero.
  rcases le_or_gt 1 ε with hε1 | hε1
  · have hL : L = 0 := by simp [L, Real.sqrt_eq_zero'.2 (by nlinarith : 1 - ε ^ 2 ≤ 0)]
    rw [hL, sub_zero]
    refine (div_nonpos_of_nonpos_of_nonneg ?_ hqb).trans (Nat.cast_nonneg _)
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by nlinarith) hN)
      (Nat.cast_nonneg _)
  have hε2 : 0 < 1 - ε ^ 2 := by nlinarith
  -- The rank `s` of `1 - E` is at least `(1 - ε ^ 2) N`, so `‖E‖_F ≤ ε / √(1 - ε ^ 2) · √s`.
  set s := (1 - E).rank
  have hs : (1 - ε ^ 2) * N ≤ s := by
    have := card_sub_rank_one_sub_le_frobenius_norm_sq E
    linarith
  have hEs : ‖E‖ ≤ ε / √(1 - ε ^ 2) * √s := by
    have hEN : ‖E‖ ≤ ε * √N := by
      rw [← Real.sqrt_sq (norm_nonneg E), ← Real.sqrt_sq hε, ← Real.sqrt_mul (sq_nonneg _)]
      exact Real.sqrt_le_sqrt hE
    refine hEN.trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.2 hε2), mul_assoc, ← Real.sqrt_mul hN,
      mul_comm N]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs) hε
  have hrank := rank_one_sub_mul_le_rank_mul_of_add_add_eq_one hp hsum hZ hG hEs
  rcases le_or_gt (q : ℝ) L with hqL | hqL
  · refine (div_nonpos_of_nonpos_of_nonneg ?_ hqb).trans (Nat.cast_nonneg _)
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hε2.le hN) (sub_nonpos.2 hqL)
  rcases hqb.eq_or_lt with h0 | h0
  · rw [← h0, div_zero]
    positivity
  rw [div_le_iff₀ h0]
  exact (mul_le_mul_of_nonneg_right hs (sub_nonneg.2 hqL.le)).trans hrank

open scoped Matrix.Norms.Frobenius in
/-- **The rank under two errors, on identity blocks.** Let `p > 1`, `b` and `q` be natural numbers
and write a real matrix `Y` as `Z + G + E`, with the entries of `Z` in `p ^ (-b) ℤ` and those of
`G` in `p ^ q ℤ`. Suppose that `Y` has `|κ| ≥ 1` identity blocks of size `|ν|`: for each `k : κ`
the submatrix of `Y` on the rows `r k` and the columns `c k` is the identity, and no two blocks
share an entry. If `‖E‖_F² ≤ ε² |κ| |ν|` with `ε ≥ 0`, then one block carries at most `ε² |ν|` of
`‖E‖_F²`, and the bound of `Matrix.le_rank_of_add_add_eq_one_of_frobenius_norm_sq_le` for that
block, with `N = |ν|`, bounds the rank of `Z`. -/
theorem le_rank_of_add_add_eq_of_submatrix_eq_one {m n' κ ν : Type*} [Fintype m] [Fintype n']
    [Fintype κ] [Nonempty κ] [Fintype ν] [DecidableEq ν] {p b q : ℕ} (hp : 1 < p)
    {Y Z G E : Matrix m n' ℝ} (hsum : Z + G + E = Y)
    (hZ : ∀ i j, ∃ k : ℤ, Z i j = k / (p : ℝ) ^ b) (hG : ∀ i j, ∃ k : ℤ, G i j = (p : ℝ) ^ q * k)
    (r : κ → ν → m) (c : κ → ν → n')
    (hrc : Function.Injective fun x : κ × ν × ν => (r x.1 x.2.1, c x.1 x.2.2))
    (hY : ∀ k, Y.submatrix (r k) (c k) = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hE : ‖E‖ ^ 2 ≤ ε ^ 2 * (Fintype.card κ * Fintype.card ν)) :
    (1 - ε ^ 2) * Fintype.card ν * (q - Real.logb p (1 + ε / √(1 - ε ^ 2))) / (q + b) ≤
      Z.rank := by
  classical
  -- The blocks of `E` have disjoint entries, so their squared norms add up to at most `‖E‖_F²`.
  have hblocks : ∑ k, ‖E.submatrix (r k) (c k)‖ ^ 2 ≤ ‖E‖ ^ 2 := by
    have h : ∑ k, ‖E.submatrix (r k) (c k)‖ ^ 2 =
        ∑ x : κ × ν × ν, ‖E (r x.1 x.2.1) (c x.1 x.2.2)‖ ^ 2 := by
      simp only [frobenius_norm_sq_eq_sum_norm_sq, submatrix_apply, Fintype.sum_prod_type]
    rw [h, frobenius_norm_sq_eq_sum_norm_sq, ← Fintype.sum_prod_type']
    exact Finset.sum_le_sum_of_injOn _ hrc.injOn (Finset.subset_univ _) (fun _ _ ↦ le_rfl)
      fun _ _ _ ↦ sq_nonneg _
  -- Hence some block carries at most the average `ε² |ν|`.
  obtain ⟨k, -, hk⟩ := Finset.exists_le_of_sum_le (s := Finset.univ) Finset.univ_nonempty
    (f := fun k ↦ ‖E.submatrix (r k) (c k)‖ ^ 2) (g := fun _ ↦ ε ^ 2 * Fintype.card ν) (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      linarith)
  -- On that block, the identity is `Z + G + E` restricted to the block.
  have hsum' : Z.submatrix (r k) (c k) + G.submatrix (r k) (c k) + E.submatrix (r k) (c k) = 1 := by
    rw [← hY k, ← hsum]
    ext i j
    simp only [submatrix_apply, Matrix.add_apply]
  exact (le_rank_of_add_add_eq_one_of_frobenius_norm_sq_le hp hsum'
    (fun _ _ ↦ hZ _ _) (fun _ _ ↦ hG _ _) hε hk).trans
    (by exact_mod_cast rank_submatrix_le_of_finite_width Z (r k) (c k))

end Matrix
