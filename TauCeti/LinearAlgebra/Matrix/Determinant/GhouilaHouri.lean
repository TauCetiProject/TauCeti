/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular

/-!
# Signed row sums and total unimodularity

Ghouila-Houri's criterion says that an integer matrix `A` is totally unimodular if and only if
every finite set `R` of rows has signs `ε i ∈ {1, -1}` (`i ∈ R`) such that the signed row sum
`∑ i ∈ R, ε i * A i j` is `0`, `1` or `-1` in every column `j`. This file proves that the
condition is sufficient.

The proof is by induction on the order `k` of a square submatrix `B`. The entries of the
adjugate of `B` are signed minors of order `k - 1`, so they are `0`, `1` or `-1`. Let `ρ` be a
row of the adjugate and `K` its support, so that `ρ B = det B • eᵢ₀`. Sign the rows of `B` in `K`
and let `s` be the signed row sum. Then `s - ρ B` is even in each column, so `s` vanishes outside
the column `i₀`. Multiplying by the adjugate gives `det B * ε l = s i₀ * ρ l` for `l ∈ K`, so
`det B` is `0`, `1` or `-1`.

## Main statements

* `Matrix.det_mem_range_signType_cast_of_adjugate_mem_of_signs`: the induction step. If one row
  of the adjugate of a square integer matrix `B` has all entries in `{0, 1, -1}`, and the rows in
  the support of this row can be signed so that the signed row sum has all entries in
  `{0, 1, -1}`, then `det B` is `0`, `1` or `-1`.
* `Matrix.IsTotallyUnimodular.of_forall_finset_signs`: an integer matrix in which every finite set
  of rows can be signed in this way is totally unimodular.

## References

* The characterisation is due to Ghouila-Houri.
-/

public section

open Finset

namespace Matrix

/-- If `u` and `v` are sign vectors on `K`, they agree modulo `2` there. So when
`∑ i ∈ K, v i * w i = 0`, the sum `∑ i ∈ K, u i * w i` is even, and when it is also `0`, `1` or
`-1`, it is `0`. -/
private theorem sum_mul_eq_zero_of_sum_mul_eq_zero {ι : Type*} {K : Finset ι} {u v w : ι → ℤ}
    (hu : ∀ i ∈ K, u i = 1 ∨ u i = -1) (hv : ∀ i ∈ K, v i = 1 ∨ v i = -1)
    (hv0 : ∑ i ∈ K, v i * w i = 0) (hu1 : ∑ i ∈ K, u i * w i ∈ Set.range SignType.cast) :
    ∑ i ∈ K, u i * w i = 0 := by
  have heven : 2 ∣ ∑ i ∈ K, u i * w i := by
    have : ∑ i ∈ K, u i * w i = ∑ i ∈ K, (u i - v i) * w i := by
      simp [sub_mul, sum_sub_distrib, hv0]
    rw [this]
    refine dvd_sum fun i hi ↦ Dvd.dvd.mul_right ?_ _
    rcases hu i hi with h | h <;> rcases hv i hi with h' | h' <;> norm_num [h, h']
  obtain ⟨t, ht⟩ := hu1
  rw [← ht] at heven ⊢
  cases t
  · simp
  · norm_num at heven
  · norm_num at heven

/-- The induction step of Ghouila-Houri's criterion. Let `B` be a square integer matrix and `i₀`
a row index such that the row `i₀` of the adjugate of `B` has all entries `0`, `1` or `-1`.
Suppose that the rows `i` of `B` with `B.adjugate i₀ i ≠ 0` carry signs `ε i ∈ {1, -1}` such
that the signed row sum `∑ i, ε i * B i j` over these rows is `0`, `1` or `-1` in every column
`j`. Then `det B` is `0`, `1` or `-1`. -/
theorem det_mem_range_signType_cast_of_adjugate_mem_of_signs {ι : Type*} [Fintype ι]
    [DecidableEq ι] {B : Matrix ι ι ℤ} (i₀ : ι)
    (hadj : ∀ i, B.adjugate i₀ i ∈ Set.range SignType.cast) {ε : ι → ℤ}
    (hε : ∀ i, B.adjugate i₀ i ≠ 0 → ε i = 1 ∨ ε i = -1)
    (hs : ∀ j, ∑ i with B.adjugate i₀ i ≠ 0, ε i * B i j ∈ Set.range SignType.cast) :
    B.det ∈ Set.range SignType.cast := by
  by_cases hdet : B.det = 0
  · exact ⟨0, by simp [hdet]⟩
  obtain ⟨K, hK⟩ : ∃ K : Finset ι, K = univ.filter fun i ↦ B.adjugate i₀ i ≠ 0 := ⟨_, rfl⟩
  rw [← hK] at hs
  have hmem : ∀ i, i ∈ K ↔ B.adjugate i₀ i ≠ 0 := by simp [hK]
  -- a nonzero entry of the adjugate is `1` or `-1`
  have hρ : ∀ i ∈ K, B.adjugate i₀ i = 1 ∨ B.adjugate i₀ i = -1 := by
    intro i hi
    obtain ⟨t, ht⟩ := hadj i
    have hne := (hmem i).1 hi
    rw [← ht] at hne ⊢
    cases t <;> simp_all
  -- the row `i₀` of `adjugate B * B` is `det B` times the unit row `i₀`
  have hrow : ∀ j, ∑ i ∈ K, B.adjugate i₀ i * B i j = if i₀ = j then B.det else 0 := by
    intro j
    rw [hK, sum_filter_of_ne fun i _ h ↦ left_ne_zero_of_mul h]
    have h1 : (B.adjugate * B) i₀ j = (B.det • (1 : Matrix ι ι ℤ)) i₀ j := by
      rw [adjugate_mul]
    simpa [Matrix.mul_apply, Matrix.one_apply] using h1
  obtain ⟨l, hl⟩ : K.Nonempty :=
    nonempty_of_ne_empty fun hK0 ↦ hdet (by simpa [hK0, eq_comm] using hrow i₀)
  -- outside the column `i₀` the signed row sum is even, so it vanishes
  have hzero : ∀ j ≠ i₀, ∑ i ∈ K, ε i * B i j = 0 := fun j hj ↦
    sum_mul_eq_zero_of_sum_mul_eq_zero (fun i hi ↦ hε i ((hmem i).1 hi)) hρ
      (by simpa [Ne.symm hj] using hrow j) (hs j)
  -- multiplying the signed row sum by the adjugate recovers `det B * ε l`
  have key : (∑ i ∈ K, ε i * B i i₀) * B.adjugate i₀ l = B.det * ε l := by
    calc (∑ i ∈ K, ε i * B i i₀) * B.adjugate i₀ l
        = ∑ j, (∑ i ∈ K, ε i * B i j) * B.adjugate j l :=
          (sum_eq_single (f := fun j ↦ (∑ i ∈ K, ε i * B i j) * B.adjugate j l) i₀
            (fun j _ hj ↦ by rw [hzero j hj, zero_mul]) fun h ↦ absurd (mem_univ _) h).symm
      _ = ∑ i ∈ K, ε i * ∑ j, B i j * B.adjugate j l := by
          simp only [sum_mul, mul_sum, mul_assoc]
          exact sum_comm
      _ = ∑ i ∈ K, ε i * if i = l then B.det else 0 := by
          refine sum_congr rfl fun i _ ↦ congrArg (ε i * ·) ?_
          have h1 : (B * B.adjugate) i l = (B.det • (1 : Matrix ι ι ℤ)) i l := by
            rw [mul_adjugate]
          simpa [Matrix.mul_apply, Matrix.one_apply] using h1
      _ = B.det * ε l := by
          simp [hl, mul_comm]
  obtain ⟨t, ht⟩ := hs i₀
  rw [← ht] at key
  rcases hε l ((hmem l).1 hl) with h | h <;> rcases hρ l hl with h' | h' <;>
    rw [h, h'] at key
  · exact ⟨t, by linarith⟩
  · exact ⟨-t, by simp only [SignType.coe_neg]; linarith⟩
  · exact ⟨-t, by simp only [SignType.coe_neg]; linarith⟩
  · exact ⟨t, by linarith⟩

/-- **Ghouila-Houri's criterion**, the sufficient direction: an integer matrix `A` is totally
unimodular if every finite set `R` of rows has signs `ε i ∈ {1, -1}` (`i ∈ R`) such that the
signed row sum `∑ i ∈ R, ε i * A i j` is `0`, `1` or `-1` in every column `j`. -/
theorem IsTotallyUnimodular.of_forall_finset_signs {m n : Type*} {A : Matrix m n ℤ}
    (h : ∀ R : Finset m, ∃ ε : m → ℤ, (∀ i ∈ R, ε i = 1 ∨ ε i = -1) ∧
      ∀ j, ∑ i ∈ R, ε i * A i j ∈ Set.range SignType.cast) :
    A.IsTotallyUnimodular := by
  classical
  suffices hk : ∀ k (f : Fin k → m) (g : Fin k → n), f.Injective →
      (A.submatrix f g).det ∈ Set.range SignType.cast from
    fun k f g hf _ ↦ hk k f g hf
  intro k
  induction k with
  | zero => exact fun f g _ ↦ ⟨1, by simp⟩
  | succ k ih =>
    intro f g hf
    obtain ⟨ε, hε, hs⟩ :=
      h ((univ.filter fun i ↦ (A.submatrix f g).adjugate 0 i ≠ 0).map ⟨f, hf⟩)
    refine det_mem_range_signType_cast_of_adjugate_mem_of_signs 0 (fun i ↦ ?_) (ε := ε ∘ f)
      (fun i hi ↦ hε _ (mem_map_of_mem _ (mem_filter.2 ⟨mem_univ _, hi⟩))) fun j ↦ ?_
    · rw [adjugate_fin_succ_eq_det_submatrix, submatrix_submatrix]
      obtain ⟨s, hs⟩ := ih _ _ (hf.comp Fin.succAbove_right_injective)
      rcases neg_one_pow_eq_or ℤ ((i : ℕ) + ((0 : Fin (k + 1)) : ℕ)) with h1 | h1 <;> rw [h1, ← hs]
      · exact ⟨s, by simp⟩
      · exact ⟨-s, by simp⟩
    · simpa [sum_map] using hs (g j)

end Matrix
