/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Dyadically weighted sequences and sums

This file records elementary estimates for sequences and sums weighted by powers `2 ^ (s * j)` of
dyadic scales, used for the Besov scale (Euclidean, homogeneous, and periodic).

## Main declarations

* `TauCeti.two_rpow_mul_norm_sum_Ico_le`: the weighted window-sum estimate
  `2^{ks} ‖∑_{k - L ≤ j < k + L} gⱼ‖ ≤ max C 0 2^{|s| L} ∑_{k - L ≤ j < k + L} 2^{js} ‖xⱼ‖` when
  `‖gⱼ‖ ≤ C ‖xⱼ‖`, by which a block that is a sum of boundedly many pieces of nearby index is
  controlled by the weighted pieces.
* `Memℓp.two_rpow_mul_mono` and `Memℓp.two_rpow_mul_of_lt`: for a real sequence `a`,
  `(2^{js} aⱼ)ⱼ ∈ ℓ^q` implies `(2^{js'} aⱼ)ⱼ ∈ ℓ^{q'}` when `s' ≤ s` and `q ≤ q'`, or when
  `s' < s` and `q' ≠ 0`; the monotonicity of the Besov scale, both on Euclidean space and on the
  torus, is this statement for `aⱼ = ‖Δⱼ u‖_p`.
* `TauCeti.two_rpow_mul_norm_tsum_le`: the weighted tail-sum estimate
  `2^{ks} ‖∑ⱼ gⱼ‖ ≤ K 2^{|s| N} ∑_{k - N ≤ j < k + N} aⱼ + K ∑_{d ≥ 0} (2^{-s})^d a_{d + k}` when
  `gⱼ = 0` for `j + N ≤ k`, `‖gⱼ‖ ≤ K xⱼ`, and `2^{js} xⱼ ≤ aⱼ`, by which a block meeting all
  pieces of higher index is controlled by a window sum and a geometric tail sum.
-/

public section

open scoped ENNReal

/-- **Weighted window sums.** If `‖gⱼ‖ ≤ C ‖xⱼ‖` for every `j`, then
`2^{ks} ‖∑_{k - L ≤ j < k + L} gⱼ‖ ≤ max C 0 2^{|s| L} ∑_{k - L ≤ j < k + L} 2^{js} ‖xⱼ‖`. -/
theorem TauCeti.two_rpow_mul_norm_sum_Ico_le {G H : Type*} [SeminormedAddCommGroup G]
    [SeminormedAddCommGroup H] (s : ℝ) {C : ℝ} {g : ℕ → G} {x : ℕ → H}
    (hg : ∀ j, ‖g j‖ ≤ C * ‖x j‖) (k L : ℕ) :
    (2 : ℝ) ^ (s * k) * ‖∑ j ∈ Finset.Ico (k - L) (k + L), g j‖ ≤
      max C 0 * 2 ^ (|s| * L) * ∑ j ∈ Finset.Ico (k - L) (k + L), 2 ^ (s * j) * ‖x j‖ := by
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  calc 2 ^ (s * k) * ‖g j‖ ≤ 2 ^ (|s| * L) * 2 ^ (s * j) * (max C 0 * ‖x j‖) := by
        gcongr
        · exact Real.rpow_mul_natCast_le_of_mem_Ico' one_le_two s hj
        · exact (hg j).trans (by gcongr; exact le_max_left C 0)
    _ = _ := by ring

/-- **Monotonicity of dyadically weighted sequences.** If `(2^{js} aⱼ)ⱼ ∈ ℓ^q` for a real sequence
`a`, then `(2^{js'} aⱼ)ⱼ ∈ ℓ^{q'}` for `s' ≤ s` and `q ≤ q'`. -/
theorem Memℓp.two_rpow_mul_mono {a : ℕ → ℝ} {s s' : ℝ} {q q' : ℝ≥0∞}
    (h : Memℓp (fun j : ℕ ↦ (2 : ℝ) ^ (s * j) * a j) q) (hs : s' ≤ s) (hq : q ≤ q') :
    Memℓp (fun j : ℕ ↦ (2 : ℝ) ^ (s' * j) * a j) q' := by
  refine (h.of_exponent_ge hq).mono' fun j ↦ ?_
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (r := (2 : ℝ) ^ (s' * j)) (by positivity),
    Real.norm_of_nonneg (r := (2 : ℝ) ^ (s * j)) (by positivity)]
  gcongr
  exact one_le_two

/-- **Strict monotonicity of dyadically weighted sequences.** If `(2^{js} aⱼ)ⱼ ∈ ℓ^q` for a real
sequence `a`, then `(2^{js'} aⱼ)ⱼ ∈ ℓ^{q'}` for `s' < s`, every `q` and every `q' ≠ 0`: the
weighted sequence for `s'` decays geometrically. -/
theorem Memℓp.two_rpow_mul_of_lt {a : ℕ → ℝ} {s s' : ℝ} {q q' : ℝ≥0∞}
    (h : Memℓp (fun j : ℕ ↦ (2 : ℝ) ^ (s * j) * a j) q) (hs : s' < s) (hq' : q' ≠ 0) :
    Memℓp (fun j : ℕ ↦ (2 : ℝ) ^ (s' * j) * a j) q' := by
  obtain ⟨C, hC⟩ := memℓp_infty_iff.1 (h.of_exponent_ge le_top)
  refine Memℓp.of_norm_le_geometric (C := C) (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.2 hs)) (fun j ↦ ?_) hq'
  have hj : ‖(2 : ℝ) ^ (s * j) * a j‖ ≤ C := hC ⟨j, rfl⟩
  rw [norm_mul, Real.norm_of_nonneg (r := (2 : ℝ) ^ (s * j)) (by positivity)] at hj
  rw [norm_mul, Real.norm_of_nonneg (r := (2 : ℝ) ^ (s' * j)) (by positivity),
    ← Real.rpow_sub_pow_mul_rpow_mul_natCast two_pos s' s j, mul_assoc, mul_comm C]
  exact mul_le_mul_of_nonneg_left hj (by positivity)

/-- **Weighted tail sums.** Let `gⱼ` be vectors that vanish for `j + N ≤ k`, with `‖gⱼ‖ ≤ K xⱼ`
and `2^{js} xⱼ ≤ aⱼ`. Splitting `∑ⱼ gⱼ` at `j = k`, the contributing terms below `k` lie within
`N` of `k`, and each term above `k` carries the weight `2^{(k - j)s} = (2^{-s})^{j - k}`, so
`2^{ks} ‖∑ⱼ gⱼ‖ ≤ K 2^{|s| N} ∑_{k - N ≤ j < k + N} aⱼ + K ∑_{d ≥ 0} (2^{-s})^d a_{d + k}`. -/
theorem TauCeti.two_rpow_mul_norm_tsum_le {G : Type*} [NormedAddCommGroup G]
    {s K T : ℝ} (hK : 0 ≤ K) {k N : ℕ} {g : ℕ → G} {x a : ℕ → ℝ}
    (hg0 : ∀ j, j + N ≤ k → g j = 0) (hgx : ∀ j, ‖g j‖ ≤ K * x j)
    (hxa : ∀ j : ℕ, 2 ^ (s * j) * x j ≤ a j)
    (hT : HasSum (fun d ↦ ((2 : ℝ) ^ (-s)) ^ d • a (d + k)) T) :
    2 ^ (s * k) * ‖∑' j, g j‖ ≤
      K * 2 ^ (|s| * N) * ∑ j ∈ Finset.Ico (k - N) (k + N), a j + K * T := by
  rcases hK.eq_or_lt with rfl | hKpos
  · -- `K = 0` forces `g = 0`.
    have hg : ∀ j, g j = 0 := fun j ↦ norm_le_zero_iff.1 (by simpa using hgx j)
    simp [hg]
  have hx0 (j : ℕ) : 0 ≤ x j :=
    (mul_nonneg_iff_of_pos_left hKpos).1 ((norm_nonneg _).trans (hgx j))
  by_cases hgs : Summable g
  swap
  · -- A non-summable family has `tsum` zero, and the right-hand side is nonnegative.
    have ha0 (j : ℕ) : 0 ≤ a j := (mul_nonneg (by positivity) (hx0 j)).trans (hxa j)
    have hT0 : 0 ≤ T := hT.nonneg fun d ↦ by
      rw [smul_eq_mul]
      exact mul_nonneg (by positivity) (ha0 _)
    rw [tsum_eq_zero_of_not_summable hgs, norm_zero, mul_zero]
    exact add_nonneg (mul_nonneg (mul_nonneg hK (by positivity))
      (Finset.sum_nonneg fun j _ ↦ ha0 j)) (mul_nonneg hK hT0)
  -- The terms below `k`, a window sum around `k`.
  have hlow : 2 ^ (s * k) * ‖∑ j ∈ Finset.range k, g j‖ ≤
      K * 2 ^ (|s| * N) * ∑ j ∈ Finset.Ico (k - N) (k + N), a j := by
    have hwin : ∑ j ∈ Finset.range k, g j =
        ∑ j ∈ Finset.Ico (k - N) (k + N), if j < k then g j else 0 := by
      rw [← Finset.sum_filter]
      refine (Finset.sum_subset (fun j hj ↦ ?_) fun j hj hj' ↦ hg0 j ?_).symm
      · simp only [Finset.mem_filter, Finset.mem_Ico] at hj
        exact Finset.mem_range.2 hj.2
      · simp only [Finset.mem_range, Finset.mem_filter, Finset.mem_Ico] at hj hj'
        omega
    have hg' (j : ℕ) : ‖if j < k then g j else 0‖ ≤ K * ‖x j‖ := by
      rw [Real.norm_of_nonneg (hx0 j)]
      split_ifs
      · exact hgx j
      · rw [norm_zero]
        exact mul_nonneg hK (hx0 j)
    rw [hwin]
    refine (TauCeti.two_rpow_mul_norm_sum_Ico_le s hg' k N).trans ?_
    rw [max_eq_left hK]
    gcongr with j
    rw [Real.norm_of_nonneg (hx0 j)]
    exact hxa j
  -- The terms above `k`.
  have hhigh : 2 ^ (s * k) * ‖∑' d, g (d + k)‖ ≤ K * T := by
    have hterm (d : ℕ) : 2 ^ (s * k) * ‖g (d + k)‖ ≤ K * (((2 : ℝ) ^ (-s)) ^ d • a (d + k)) :=
      calc 2 ^ (s * k) * ‖g (d + k)‖
          ≤ ((2 : ℝ) ^ (-s)) ^ d * 2 ^ (s * (d + k : ℕ)) * (K * x (d + k)) := by
            rw [Real.rpow_neg_pow_mul_rpow_mul_natCast_add two_pos]
            exact mul_le_mul_of_nonneg_left (hgx _) (by positivity)
        _ = K * (((2 : ℝ) ^ (-s)) ^ d * (2 ^ (s * (d + k : ℕ)) * x (d + k))) := by ring
        _ ≤ K * (((2 : ℝ) ^ (-s)) ^ d • a (d + k)) := by rw [smul_eq_mul]; gcongr; exact hxa _
    have hsum' : Summable fun d ↦ ‖g (d + k)‖ :=
      Summable.of_nonneg_of_le (fun d ↦ norm_nonneg _)
        (fun d ↦ (le_inv_mul_iff₀ (by positivity)).2 (hterm d))
        ((hT.summable.mul_left K).mul_left (2 ^ (s * k) : ℝ)⁻¹)
    refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsum') (by positivity)).trans ?_
    exact hasSum_le hterm (hsum'.hasSum.mul_left _) (hT.mul_left K)
  calc 2 ^ (s * k) * ‖∑' j, g j‖
      = 2 ^ (s * k) * ‖∑ j ∈ Finset.range k, g j + ∑' d, g (d + k)‖ := by
        rw [hgs.sum_add_tsum_nat_add k]
    _ ≤ 2 ^ (s * k) * ‖∑ j ∈ Finset.range k, g j‖ + 2 ^ (s * k) * ‖∑' d, g (d + k)‖ := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ ≤ _ := add_le_add hlow hhigh
