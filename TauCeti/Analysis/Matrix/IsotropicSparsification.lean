/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.Analysis.Matrix.BarrierPotential
import TauCeti.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.QR
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Linear-size reweighting of vectors

Let `v₁, …, v_m` be vectors in `ℝⁿ` in isotropic position, `∑ᵢ vᵢ vᵢᵀ = I`. For every `d > 1`,
Batson, Spielman and Srivastava find weights `sᵢ ≥ 0`, at most `⌈d n⌉` of them nonzero, with
`I ≤ ∑ᵢ sᵢ vᵢ vᵢᵀ ≤ κ_d I` in the Loewner order, where
`κ_d = (d + 1 + 2 √d) / (d + 1 - 2 √d) = ((√d + 1) / (√d - 1)) ^ 2`
(`Matrix.exists_sparse_weights_isotropic`). The number of weights is linear in the dimension and
independent of `m`, and the ratio `κ_d` tends to `1` as `d` grows. Applied to the whitened edge
vectors of a network, this gives spectral sparsifiers with linearly many edges.

The weights come from `⌈d n⌉` barrier steps starting from the zero matrix
(`Matrix.exists_barrier_steps`), with the barrier shifts `δ_L = 1` and
`δ_U = (√d + 1) / (√d - 1)` and the potential bounds `ε_L = 1 / √d` and
`ε_U = (√d - 1) / (d + √d)`, which satisfy `1 / δ_U + ε_U = 1 / δ_L - ε_L`. After `Q ≥ d n` steps
the barriers are `l_Q = Q - n √d > 0` and `u_Q = n / ε_U + Q δ_U`, and `u_Q ≤ κ_d l_Q`; dividing
the accumulated weights by `l_Q` gives the theorem. For `dn` not an integer the source runs `dn`
steps; the count here is `⌈d n⌉`.

Isotropic position is a normalization, not a restriction. For arbitrary vectors with
`M = ∑ᵢ vᵢ vᵢᵀ` there are weights `sᵢ ≥ 0`, at most `⌈d rank M⌉` of them nonzero, with
`M ≤ ∑ᵢ sᵢ vᵢ vᵢᵀ ≤ κ_d M` (`Matrix.exists_sparse_weights`). Let the matrix `A` with rows `vᵢ` have
rank `r`. Then `A = Q R`, where `Q` has `r` orthonormal columns and `R` has `r` rows. The rows of
`Q` are in isotropic position in `ℝʳ`, and passing from `B` to `Rᵀ B R` turns the bounds for them
into the bounds for the `vᵢ`. Batson, Spielman and Srivastava make this reduction for the edge
vectors of a graph, multiplying by the square root of the pseudoinverse of `M`. With an orthonormal
basis of the column space of `A` instead, no spectral decomposition of `M` is needed.

## References

* J. Batson, D. A. Spielman, N. Srivastava, *Twice-Ramanujan sparsifiers*, SIAM J. Comput. 41
  (2012), 1704–1721, Theorem 3.1 and its proof, and the proof of Theorem 1.1 for the reduction to
  isotropic position; in the preprint arXiv:0808.0163v3, Theorem 3.1 (p. 5), its proof (p. 15) and
  the proof of Theorem 1.1 (pp. 5–6).
* D. A. Spielman, *Spectral and Algebraic Graph Theory*, 2019, Theorem 33.3.1.
-/

public section

open scoped MatrixOrder

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The scalar inequality behind `Matrix.exists_sparse_weights_isotropic`. For `r > 1`, `N > 0`
and `Q ≥ r² N`, the final lower barrier `l_Q = Q - N r` is positive, and the final upper barrier
`u_Q = N / ε_U + Q δ_U`, where `δ_U = (r + 1) / (r - 1)` and `ε_U = (r - 1) / (r (r + 1))`, is at
most `δ_U² l_Q`. -/
private theorem barrier_ratio_le {r N Q : ℝ} (hr : 1 < r) (hN : 0 < N) (hQ : r ^ 2 * N ≤ Q) :
    0 < -(N * r) + Q ∧
      N / ((r - 1) / (r * (r + 1))) + Q * ((r + 1) / (r - 1)) ≤
        ((r + 1) / (r - 1)) ^ 2 * (-(N * r) + Q) := by
  have hr1 : 0 < r - 1 := by linarith
  refine ⟨by nlinarith [mul_pos (mul_pos hN (by linarith : (0 : ℝ) < r)) hr1], ?_⟩
  -- The difference is `2 (r + 1) / (r - 1)² · (Q - r² N) ≥ 0`.
  have h : ((r + 1) / (r - 1)) ^ 2 * (-(N * r) + Q) -
      (N / ((r - 1) / (r * (r + 1))) + Q * ((r + 1) / (r - 1))) =
        2 * (r + 1) / (r - 1) ^ 2 * (Q - r ^ 2 * N) := by
    field_simp; ring
  nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (r + 1) / (r - 1) ^ 2) (sub_nonneg.mpr hQ)]

open Finset in
/-- **Linear-size reweighting of vectors in isotropic position** (Batson–Spielman–Srivastava).
If `v : m → n → ℝ` is in isotropic position, `∑ᵢ vᵢ vᵢᵀ = 1`, and `d > 1`, there are weights
`sᵢ ≥ 0`, at most `⌈d n⌉` of them nonzero, with `1 ≤ ∑ᵢ sᵢ vᵢ vᵢᵀ ≤ κ_d • 1` in the Loewner
order, where `κ_d = (d + 1 + 2 √d) / (d + 1 - 2 √d)` and `n` is the dimension. -/
theorem exists_sparse_weights_isotropic {m : Type*} [Fintype m] {v : m → n → ℝ}
    (hv : ∑ i, vecMulVec (v i) (v i) = 1) {d : ℝ} (hd : 1 < d) :
    ∃ s : m → ℝ, (∀ i, 0 ≤ s i) ∧ #{i | s i ≠ 0} ≤ ⌈d * Fintype.card n⌉₊ ∧
      1 ≤ ∑ i, s i • vecMulVec (v i) (v i) ∧
      ∑ i, s i • vecMulVec (v i) (v i) ≤ ((d + 1 + 2 * √d) / (d + 1 - 2 * √d)) • 1 := by
  rcases isEmpty_or_nonempty n with hn | hn
  · -- Over an empty index type all matrices are equal.
    exact ⟨0, fun _ => le_rfl, by simp, (Subsingleton.elim _ _).le, (Subsingleton.elim _ _).le⟩
  -- The parameters of Batson, Spielman and Srivastava, written with `r = √d > 1`.
  set N : ℝ := (Fintype.card n : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  set r := √d with hr_def
  have hr : 1 < r := by rw [hr_def, Real.lt_sqrt zero_le_one]; simpa using hd
  have hrd : r ^ 2 = d := Real.sq_sqrt (by linarith)
  set δU := (r + 1) / (r - 1) with hδU_def
  set εU := (r - 1) / (r * (r + 1)) with hεU_def
  have hδU : 0 < δU := div_pos (by linarith) (by linarith)
  set Q := ⌈d * N⌉₊
  -- Run `Q` barrier steps from the zero matrix.
  obtain ⟨s, hs0, hcard, hU, hL, -, -⟩ := exists_barrier_steps hv (A := 0) (u := N / εU)
    (l := -(N * r)) (δU := δU) (δL := 1) (εU := εU) (εL := 1 / r)
    (by rw [sub_zero]; exact PosDef.one.smul (div_pos hN0 (by positivity)))
    (by rw [zero_sub, ← neg_smul, neg_neg]; exact PosDef.one.smul (by positivity))
    (by rw [upperPotential_zero, div_div_cancel₀ hN0.ne'])
    (by rw [lowerPotential_zero, div_neg, neg_neg, ← hN, div_mul_cancel_left₀ hN0.ne', one_div])
    hδU (le_of_eq (by rw [hδU_def, hεU_def]; field_simp)) Q
  rw [zero_add] at hU
  rw [zero_add, mul_one] at hL
  -- The final barriers are `l_Q > 0` and `u_Q ≤ κ_d l_Q`, where `κ_d = δ_U ^ 2`.
  set lQ := -(N * r) + Q
  set uQ := N / εU + Q * δU
  obtain ⟨hlQ, hratio⟩ : 0 < lQ ∧ uQ ≤ δU ^ 2 * lQ :=
    barrier_ratio_le hr hN0 (by rw [hrd]; exact Nat.le_ceil _)
  rw [← div_le_iff₀ hlQ] at hratio
  have hκ : (d + 1 + 2 * r) / (d + 1 - 2 * r) = δU ^ 2 := by
    rw [← hrd, hδU_def, div_pow]; congr 1 <;> ring
  -- Divide the weights by `l_Q`.
  have hB : ∑ i, (s i / lQ) • vecMulVec (v i) (v i) =
      lQ⁻¹ • ∑ i, s i • vecMulVec (v i) (v i) := by
    simp only [smul_sum, smul_smul, div_eq_inv_mul]
  have hlQ' : 0 ≤ lQ⁻¹ := inv_nonneg.mpr hlQ.le
  refine ⟨fun i => s i / lQ, fun i => div_nonneg (hs0 i) hlQ.le, by simpa [hlQ.ne'] using hcard,
    ?_, ?_⟩
  · -- `I = l_Q⁻¹ (l_Q I) ≤ l_Q⁻¹ B`.
    rw [hB, ← inv_smul_smul₀ hlQ.ne' (1 : Matrix n n ℝ)]
    exact smul_le_smul_of_nonneg_left (le_iff.mpr hL.posSemidef) hlQ'
  · -- `l_Q⁻¹ B ≤ l_Q⁻¹ (u_Q I) = (u_Q / l_Q) I ≤ κ_d I`.
    rw [hB, hκ]
    calc lQ⁻¹ • ∑ i, s i • vecMulVec (v i) (v i) ≤ lQ⁻¹ • uQ • (1 : Matrix n n ℝ) :=
          smul_le_smul_of_nonneg_left (le_iff.mpr hU.posSemidef) hlQ'
      _ = (uQ / lQ) • 1 := by rw [smul_smul, div_eq_inv_mul]
      _ ≤ δU ^ 2 • 1 := smul_le_smul_of_nonneg_right hratio zero_le_one

open Finset in
/-- **Linear-size reweighting of arbitrary vectors.** For every finite family `v : m → n → ℝ` and
every `d > 1` there are weights `sᵢ ≥ 0`, at most `⌈d r⌉` of them nonzero, where `r` is the rank of
`∑ᵢ vᵢ vᵢᵀ`, with `∑ᵢ vᵢ vᵢᵀ ≤ ∑ᵢ sᵢ vᵢ vᵢᵀ ≤ κ_d • ∑ᵢ vᵢ vᵢᵀ` in the Loewner order, where
`κ_d = (d + 1 + 2 √d) / (d + 1 - 2 √d)`. -/
theorem exists_sparse_weights {m n : Type*} [Fintype m] [Finite n] (v : m → n → ℝ) {d : ℝ}
    (hd : 1 < d) :
    ∃ s : m → ℝ, (∀ i, 0 ≤ s i) ∧
      #{i | s i ≠ 0} ≤ ⌈d * (∑ i, vecMulVec (v i) (v i)).rank⌉₊ ∧
      ∑ i, vecMulVec (v i) (v i) ≤ ∑ i, s i • vecMulVec (v i) (v i) ∧
      ∑ i, s i • vecMulVec (v i) (v i) ≤
        ((d + 1 + 2 * √d) / (d + 1 - 2 * √d)) • ∑ i, vecMulVec (v i) (v i) := by
  classical
  -- Factor the matrix with rows `v i` as `Q * R`, where `Q` has orthonormal columns and as many
  -- columns as the rank.
  obtain ⟨L, C, hLC⟩ := (of v).exists_eq_mul_fin_rank
  obtain ⟨⟨Q, S⟩, ⟨hQS, -⟩, -⟩ := existsUnique_isReducedQR L
    ((rank_left_factor_eq (Fintype.card_fin _).symm hLC).trans (Fintype.card_fin _))
  set R := S * C
  have hvR : of v = Q * R := hLC.trans (by rw [hQS.eq_mul, Matrix.mul_assoc])
  -- Every weighted sum for the `v i` is the congruence by `R` of the one for the rows of `Q`.
  have hsum (s : m → ℝ) : ∑ i, s i • vecMulVec (v i) (v i) =
      Rᴴ * (∑ i, s i • vecMulVec (Q i) (Q i)) * R := by
    have hv (i : m) : v i = (Q * R) i := funext fun j ↦ by rw [← hvR, of_apply]
    simp only [hv, sum_smul_vecMulVec, transpose_mul, conjTranspose_eq_transpose_of_trivial,
      Matrix.mul_assoc]
  have hQ : ∑ i, vecMulVec (Q i) (Q i) = 1 := by
    simpa only [one_smul, diagonal_one, Matrix.mul_one, ← conjTranspose_eq_transpose_of_trivial,
      hQS.conjTranspose_mul_self_eq_one] using sum_smul_vecMulVec (fun _ ↦ 1) Q Q
  have hone : ∑ i, vecMulVec (v i) (v i) = Rᴴ * (1 : Matrix _ _ ℝ) * R := by
    simpa only [Pi.one_apply, one_smul, hQ] using hsum 1
  have hrank : (of v).rank ≤ (∑ i, vecMulVec (v i) (v i)).rank := by
    rw [hone, Matrix.mul_one, rank_conjTranspose_mul_self]
    exact (congrArg rank hvR).trans_le (rank_mul_le_right Q R)
  obtain ⟨s, hs, hcard, hl, hu⟩ := exists_sparse_weights_isotropic hQ hd
  refine ⟨s, hs, hcard.trans ?_, ?_, ?_⟩
  · rw [Fintype.card_fin]
    gcongr
  · rw [hsum, hone]
    exact conjTranspose_mul_mul_le_conjTranspose_mul_mul R hl
  · rw [hsum, hone, ← Matrix.smul_mul, ← Matrix.mul_smul]
    exact conjTranspose_mul_mul_le_conjTranspose_mul_mul R hu

end Matrix
