/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Order.LocalExtr
public import TauCeti.Geometry.Neuromanifold.LinearAutoencoder.CriticalPoint
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Analysis.Matrix.Frobenius.Projection

/-!
# Local minima of the square loss of a linear autoencoder are global

Let `X` be a real `n × m` data matrix and `linearAutoencoderLoss X q = ‖X - B A X‖²` the square
loss of the linear autoencoder `q = (A, B)` of hidden width `p`. This file proves that the loss
has no spurious local minima: every local minimum is a global minimum
(`IsLocalMin.isMinOn_linearAutoencoderLoss`), with no assumption on the data or the sizes. In
particular `X Xᴴ` may be singular and `p` may exceed `n`.

A local minimum is a critical point, since the Fréchet derivative of the loss vanishes there, so
the network sends the data to `P X`, where `P` is the orthogonal projection onto the column space of
`B`, and `P` commutes with `X Xᴴ`. The second-order condition along a line `s ↦ q + s • d`
(`IsLocalMin.two_mul_inner_le_norm_sq_linearAutoencoder`) is tested on rank-one directions
`dA = c wᵀ`, `dB = w vᵀ` with `w` orthogonal to the column space of `B`. It gives two facts.

* For `u` in the column space of `B` and `w` orthogonal to it,
  `‖u‖² ‖wᵀ X‖² ≤ ‖w‖² ‖uᵀ X‖²`: the Rayleigh quotients of `X Xᴴ` on the column space dominate
  those on its orthogonal complement.
* If `B` has a nonzero kernel vector, then `wᵀ X = 0` for every such `w`, so `P X = X` and the
  loss is `0`.

Otherwise `rank B = p`. Summing the first inequality over the rows of `P - Q P` and
`Q - Q P`, and using the rank balance and the exchange identity for pairs of orthogonal
projections (`IsStarProjection.frobenius_norm_sub_mul_sq_add_rank`,
`IsStarProjection.frobenius_norm_sub_mul_sq_add_of_commute`), shows that `P` leaves a residual
`‖X - P X‖²` no larger than that of any orthogonal projection `Q` of rank at most `p`. The
residual of a parameter `(A', B')` is at least that of the projection onto the column space of
`B'`, which has rank at most `p`. The argument does not use the eigenvalues of `X Xᴴ`.

## Main statements

* `IsLocalMin.two_mul_inner_le_norm_sq_linearAutoencoder`: at a local minimum `(A, B)`, for every
  direction `d = (dA, dB)`, `2 ⟪X - B A X, dB dA X⟫ ≤ ‖(dB A + B dA) X‖²`.
* `IsLocalMin.isMinOn_linearAutoencoderLoss`: every local minimum of the loss is a global
  minimum.

## References

* Yi Zhou and Yingbin Liang, *Critical points of neural networks: analytical forms and landscape
  properties*, arXiv:1710.11205v1 (2017), Proposition 3 and Theorem 2, which also record the
  earlier result of Baldi and Hornik for invertible `X Xᴴ`.
* Pierre Baldi and Kurt Hornik, *Neural networks and principal component analysis: learning from
  examples without local minima*, Neural Networks 2(1) (1989), 53–58.
-/

public section

open Filter Matrix Topology
open scoped Matrix.Norms.Frobenius

namespace TauCeti.Neuromanifold

variable {n p : ℕ} {ι : Type*} [Fintype ι]

/-- **Second-order condition.** At a local minimum `(A, B)` of the loss, along every direction
`d = (dA, dB)` the coefficient of `s²` in the loss along `s ↦ (A, B) + s • d` is nonnegative:
`2 ⟪X - B A X, dB dA X⟫ ≤ ‖(dB A + B dA) X‖²` for the Frobenius inner product. -/
theorem _root_.IsLocalMin.two_mul_inner_le_norm_sq_linearAutoencoder {X : Matrix (Fin n) ι ℝ}
    {q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ}
    (h : IsLocalMin (linearAutoencoderLoss X) q)
    (d : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ) :
    2 * inner ℝ (X - q.2 * q.1 * X) (d.2 * d.1 * X) ≤ ‖(d.2 * q.1 + q.2 * d.1) * X‖ ^ 2 := by
  set c := ‖(d.2 * q.1 + q.2 * d.1) * X‖ ^ 2 - 2 * inner ℝ (X - q.2 * q.1 * X) (d.2 * d.1 * X)
  -- The symmetric second difference of `s ↦ ‖R - s • L - s² • Q‖²` at `0`.
  have hpoly (R L Q : Matrix (Fin n) ι ℝ) (s : ℝ) :
      ‖R - s • L - s ^ 2 • Q‖ ^ 2 + ‖R - (-s) • L - (-s) ^ 2 • Q‖ ^ 2 - 2 * ‖R‖ ^ 2 =
        2 * s ^ 2 * (‖L‖ ^ 2 - 2 * inner ℝ R Q + s ^ 2 * ‖Q‖ ^ 2) := by
    simp only [norm_sub_sq_real, inner_sub_left, real_inner_smul_left, real_inner_smul_right,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hsum (s : ℝ) : linearAutoencoderLoss X (q + s • d) + linearAutoencoderLoss X (q + (-s) • d)
      - 2 * linearAutoencoderLoss X q = 2 * s ^ 2 * (c + s ^ 2 * ‖d.2 * d.1 * X‖ ^ 2) := by
    rw [linearAutoencoderLoss_add_smul, linearAutoencoderLoss_add_smul,
      linearAutoencoderLoss_eq_frobenius_norm_sq, hpoly]
  rw [← add_zero q, ← zero_smul ℝ d] at h
  have hmin : ∀ᶠ s in 𝓝 (0 : ℝ),
      linearAutoencoderLoss X (q + (0 : ℝ) • d) ≤ linearAutoencoderLoss X (q + s • d) :=
    h.comp_continuous (g := fun s : ℝ => q + s • d) (by fun_prop)
  simp only [zero_smul, add_zero] at hmin
  have hmin' : ∀ᶠ s in 𝓝 (0 : ℝ), linearAutoencoderLoss X q ≤
      linearAutoencoderLoss X (q + (-s) • d) :=
    (continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually hmin
  have hev : ∀ᶠ s in 𝓝[≠] (0 : ℝ), 0 ≤ c + s ^ 2 * ‖d.2 * d.1 * X‖ ^ 2 := by
    filter_upwards [nhdsWithin_le_nhds (hmin.and hmin'), self_mem_nhdsWithin] with s hs hs0
    have hs0 : s ≠ 0 := hs0
    have h2 : 0 < 2 * s ^ 2 := by positivity
    have := hsum s
    exact nonneg_of_mul_nonneg_right (by linarith [hs.1, hs.2]) h2
  have ht : Tendsto (fun s : ℝ => c + s ^ 2 * ‖d.2 * d.1 * X‖ ^ 2) (𝓝[≠] 0) (𝓝 c) := by
    have : Tendsto (fun s : ℝ => c + s ^ 2 * ‖d.2 * d.1 * X‖ ^ 2) (𝓝 0)
        (𝓝 (c + 0 ^ 2 * ‖d.2 * d.1 * X‖ ^ 2)) :=
      (continuous_const.add ((continuous_pow 2).mul continuous_const)).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have := ge_of_tendsto ht hev
  simp only [c] at this
  linarith

/-- The second-order condition along the rank-one direction `dA = c wᵀ`, `dB = w vᵀ`, at a local
minimum `(A, B)`, for a row vector `w` with `wᵀ B = 0`. -/
private theorem _root_.IsLocalMin.linearAutoencoder_rankOne {X : Matrix (Fin n) ι ℝ}
    {q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ}
    (h : IsLocalMin (linearAutoencoderLoss X) q) {w : Fin n → ℝ} (hw : w ᵥ* q.2 = 0)
    (c v : Fin p → ℝ) :
    2 * (v ⬝ᵥ c) * (w ᵥ* X ⬝ᵥ w ᵥ* X) ≤
      (w ⬝ᵥ w) * ((v ᵥ* q.1) ᵥ* X ⬝ᵥ (v ᵥ* q.1) ᵥ* X) +
        (q.2 *ᵥ c ⬝ᵥ q.2 *ᵥ c) * (w ᵥ* X ⬝ᵥ w ᵥ* X) := by
  -- The Frobenius inner product with a rank-one matrix: `⟪M, a bᵀ⟫ = (aᵀ M) b`.
  have hin (M : Matrix (Fin n) ι ℝ) (a : Fin n → ℝ) (b : ι → ℝ) :
      inner ℝ M (vecMulVec a b) = a ᵥ* M ⬝ᵥ b := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, mul_vecMulVec, trace_vecMulVec,
      conjTranspose_eq_transpose_of_trivial, mulVec_transpose]
  have h2 := h.two_mul_inner_le_norm_sq_linearAutoencoder (vecMulVec c w, vecMulVec w v)
  dsimp only at h2
  have hR : w ᵥ* (X - q.2 * q.1 * X) = w ᵥ* X := by
    rw [vecMul_sub, ← vecMul_vecMul, ← vecMul_vecMul, hw, zero_vecMul, zero_vecMul, sub_zero]
  have hwu : q.2 *ᵥ c ⬝ᵥ w = 0 := by
    rw [dotProduct_comm, dotProduct_mulVec, hw, zero_dotProduct]
  have hQ : vecMulVec w v * vecMulVec c w * X = vecMulVec w (((v ⬝ᵥ c) • w) ᵥ* X) := by
    rw [vecMulVec_mul_vecMulVec, vecMulVec_mul]
  have hL : (vecMulVec w v * q.1 + q.2 * vecMulVec c w) * X =
      vecMulVec w ((v ᵥ* q.1) ᵥ* X) + vecMulVec (q.2 *ᵥ c) (w ᵥ* X) := by
    rw [Matrix.add_mul, vecMulVec_mul, vecMulVec_mul, mul_vecMulVec, vecMulVec_mul]
  rw [hQ, hL, hin, hR, norm_add_sq_real, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, hin, hin, hin, vecMul_vecMulVec, vecMul_vecMulVec,
    vecMul_vecMulVec, smul_vecMul, hwu] at h2
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, zero_mul, mul_zero, add_zero] at h2
  linarith

/-- At a local minimum `(A, B)`, for a row vector `u` in the column space of `B` and a row vector
`w` orthogonal to it, `‖u‖² ‖wᵀ X‖² ≤ ‖w‖² ‖uᵀ X‖²`: the Rayleigh quotients of `X Xᴴ` on the
column space of `B` dominate those on its orthogonal complement. -/
private theorem _root_.IsLocalMin.linearAutoencoder_dotProduct_le {X : Matrix (Fin n) ι ℝ}
    {q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ}
    (h : IsLocalMin (linearAutoencoderLoss X) q) {u w : Fin n → ℝ}
    (hu : u ᵥ* rangeProj q.2 = u) (hw : w ᵥ* q.2 = 0) :
    (u ⬝ᵥ u) * (w ᵥ* X ⬝ᵥ w ᵥ* X) ≤ (w ⬝ᵥ w) * (u ᵥ* X ⬝ᵥ u ᵥ* X) := by
  obtain ⟨M, hM⟩ := exists_rangeProj_eq_mul q.2
  have hPt : (rangeProj q.2)ᵀ = rangeProj q.2 := by
    rw [← conjTranspose_eq_transpose_of_trivial, conjTranspose_rangeProj]
  -- `u = B c` with `c = M u`, and the network sends `uᵀ X` to itself.
  have huc : q.2 *ᵥ (M *ᵥ u) = u := by
    rw [mulVec_mulVec, ← hM, ← hPt, mulVec_transpose, hu]
  have hq := isLinearAutoencoderCriticalPoint_iff_fderiv_eq_zero.2 h.fderiv_eq_zero
  have hAX : (u ᵥ* q.2) ᵥ* q.1 ᵥ* X = u ᵥ* X := by
    rw [vecMul_vecMul, vecMul_vecMul, ← Matrix.mul_assoc, hq.mul_mul_eq_rangeProj_mul,
      ← vecMul_vecMul, hu]
  have h2 := h.linearAutoencoder_rankOne hw (M *ᵥ u) (u ᵥ* q.2)
  rw [← dotProduct_mulVec, huc, hAX] at h2
  linarith

/-- At a local minimum `(A, B)` whose decoder `B` has a nonzero kernel vector, every row vector `w`
orthogonal to the column space of `B` annihilates the data: `wᵀ X = 0`. -/
private theorem _root_.IsLocalMin.linearAutoencoder_vecMul_eq_zero {X : Matrix (Fin n) ι ℝ}
    {q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ}
    (h : IsLocalMin (linearAutoencoderLoss X) q) {c : Fin p → ℝ} (hc : c ≠ 0)
    (hBc : q.2 *ᵥ c = 0) {w : Fin n → ℝ} (hw : w ᵥ* q.2 = 0) : w ᵥ* X = 0 := by
  have hcc : 0 < c ⬝ᵥ c :=
    lt_of_le_of_ne (by simpa only [star_trivial] using dotProduct_self_star_nonneg c)
      (Ne.symm (dotProduct_self_eq_zero.not.2 hc))
  have hb : 0 ≤ w ᵥ* X ⬝ᵥ w ᵥ* X := by
    simpa only [star_trivial] using dotProduct_self_star_nonneg (w ᵥ* X)
  set a := (w ⬝ᵥ w) * ((c ᵥ* q.1) ᵥ* X ⬝ᵥ (c ᵥ* q.1) ᵥ* X)
  -- Along `dA = s c wᵀ`, `dB = w cᵀ` the second-order coefficient is
  -- `a - 2 s ‖c‖² ‖wᵀ X‖²`, which is negative for large `s` unless `wᵀ X = 0`.
  have hs (s : ℝ) : 2 * s * (c ⬝ᵥ c) * (w ᵥ* X ⬝ᵥ w ᵥ* X) ≤ a := by
    have h2 := h.linearAutoencoder_rankOne hw (s • c) c
    rw [mulVec_smul, hBc, smul_zero, zero_dotProduct, zero_mul, add_zero, dotProduct_smul,
      smul_eq_mul] at h2
    linarith
  rw [← dotProduct_self_eq_zero]
  by_contra hne
  have hden : 2 * (c ⬝ᵥ c) * (w ᵥ* X ⬝ᵥ w ᵥ* X) ≠ 0 :=
    (mul_pos (mul_pos two_pos hcc) (lt_of_le_of_ne hb (Ne.symm hne))).ne'
  have := hs ((a + 1) / (2 * (c ⬝ᵥ c) * (w ᵥ* X ⬝ᵥ w ᵥ* X)))
  rw [show 2 * ((a + 1) / (2 * (c ⬝ᵥ c) * (w ᵥ* X ⬝ᵥ w ᵥ* X))) * (c ⬝ᵥ c) *
      (w ᵥ* X ⬝ᵥ w ᵥ* X) = a + 1 by field_simp [hden]] at this
  linarith

/-- At a local minimum `(A, B)` with `rank B = p`, the projection `P = rangeProj B` onto the column
space of `B` leaves a residual `‖X - P X‖²` no larger than that of any star projection `Q` of rank
at most `p`. -/
private theorem _root_.IsLocalMin.linearAutoencoder_norm_sub_rangeProj_mul_le
    {X : Matrix (Fin n) ι ℝ} {q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ}
    (h : IsLocalMin (linearAutoencoderLoss X) q) (hB : q.2.rank = p)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : IsStarProjection Q) (hQr : Q.rank ≤ p) :
    ‖X - rangeProj q.2 * X‖ ^ 2 ≤ ‖X - Q * X‖ ^ 2 := by
  set P := rangeProj q.2
  have hP : IsStarProjection P := isStarProjection_rangeProj q.2
  -- With `U = P - Q P` and `W = Q - Q P`, the exchange identity reduces the claim to
  -- `‖W X‖² ≤ ‖U X‖²`, and the rank balance gives `‖W‖² ≤ ‖U‖²`.
  set U := P - Q * P
  set W := Q - Q * P
  have hex : ‖X - Q * X‖ ^ 2 + ‖W * X‖ ^ 2 = ‖X - P * X‖ ^ 2 + ‖U * X‖ ^ 2 := by
    simpa only [U, W, Matrix.sub_mul, Matrix.mul_assoc] using
      hP.frobenius_norm_sub_mul_sq_add_of_commute hQ
        (isLinearAutoencoderCriticalPoint_iff_fderiv_eq_zero.2 h.fderiv_eq_zero).rangeProj_mul_comm
  have hrank : ‖W‖ ^ 2 ≤ ‖U‖ ^ 2 := by
    have hbal := hP.frobenius_norm_sub_mul_sq_add_rank hQ
    rw [rank_rangeProj, hB] at hbal
    have : (Q.rank : ℝ) ≤ p := by exact_mod_cast hQr
    linarith
  -- Summing the dominance of Rayleigh quotients over the rows of `U` and `W`.
  have hrows (N : Matrix (Fin n) (Fin n) ℝ) : ‖N‖ ^ 2 = ∑ i, N i ⬝ᵥ N i := by
    simp only [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul, dotProduct]
  have hrowsX (N : Matrix (Fin n) ι ℝ) : ‖N‖ ^ 2 = ∑ i, N i ⬝ᵥ N i := by
    simp only [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul, dotProduct]
  have hUP : U * P = U := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, hP.isIdempotentElem.eq]
  have hWB : W * q.2 = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, rangeProj_mul_self, sub_self]
  have hpair : ‖U‖ ^ 2 * ‖W * X‖ ^ 2 ≤ ‖U * X‖ ^ 2 * ‖W‖ ^ 2 := by
    simp only [hrows, hrowsX, Finset.sum_mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have := h.linearAutoencoder_dotProduct_le (u := U i) (w := W j)
      (by rw [← mul_apply_eq_vecMul, hUP]) (by rw [← mul_apply_eq_vecMul, hWB]; rfl)
    simp only [mul_apply_eq_vecMul]
    linarith
  -- Hence `‖W X‖² ≤ ‖U X‖²`: trivially if `W = 0`, and otherwise after dividing by `‖W‖²`.
  have hb : ‖W * X‖ ^ 2 ≤ ‖U * X‖ ^ 2 := by
    rcases (sq_nonneg ‖W‖).eq_or_lt with hy | hy
    · rw [eq_comm, sq_eq_zero_iff, norm_eq_zero] at hy
      rw [hy, Matrix.zero_mul, norm_zero, zero_pow two_ne_zero]
      positivity
    · have := mul_le_mul_of_nonneg_left hrank (sq_nonneg ‖W * X‖)
      exact le_of_mul_le_mul_right (by linarith) hy
  linarith

/-- **No spurious local minima.** Every local minimum of the square loss of a linear autoencoder
is a global minimum. There is no assumption on the data `X` or on the sizes: `X Xᴴ` may be
singular and the hidden width `p` may exceed `n`. -/
theorem _root_.IsLocalMin.isMinOn_linearAutoencoderLoss {X : Matrix (Fin n) ι ℝ}
    {q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ}
    (h : IsLocalMin (linearAutoencoderLoss X) q) :
    IsMinOn (linearAutoencoderLoss X) Set.univ q := by
  refine isMinOn_univ_iff.2 fun q' => ?_
  -- A local minimum is a critical point, so the network sends the data to `rangeProj B * X`.
  have hq := isLinearAutoencoderCriticalPoint_iff_fderiv_eq_zero.2 h.fderiv_eq_zero
  rw [linearAutoencoderLoss_eq_frobenius_norm_sq X q, hq.mul_mul_eq_rangeProj_mul,
    linearAutoencoderLoss_eq_frobenius_norm_sq X q']
  by_cases hinj : Function.Injective q.2.mulVecLin
  · -- The decoder has rank `p`: compare with the projection `Q` onto the column space of `B'`.
    have hB : q.2.rank = p := by
      rw [← finrank_range_mulVecLin, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
    set Q := rangeProj q'.2
    have hQ : IsStarProjection Q := isStarProjection_rangeProj q'.2
    have hQX : X - q'.2 * q'.1 * X - Q * (X - q'.2 * q'.1 * X) = X - Q * X := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, rangeProj_mul_self]
      abel
    calc ‖X - rangeProj q.2 * X‖ ^ 2 ≤ ‖X - Q * X‖ ^ 2 :=
          h.linearAutoencoder_norm_sub_rangeProj_mul_le hB hQ
            ((rank_rangeProj q'.2).trans_le (rank_le_width q'.2))
      _ ≤ ‖X - q'.2 * q'.1 * X‖ ^ 2 := by
          rw [hQ.frobenius_norm_sq_eq_add (X - q'.2 * q'.1 * X), hQX]
          exact le_add_of_nonneg_left (sq_nonneg _)
  · -- The decoder has a nonzero kernel vector: the network reproduces the data.
    rw [injective_iff_map_eq_zero] at hinj
    push Not at hinj
    obtain ⟨c, hBc, hc⟩ := hinj
    rw [mulVecLin_apply] at hBc
    have hw (i : Fin n) : (1 - rangeProj q.2) i ᵥ* q.2 = 0 := by
      rw [← mul_apply_eq_vecMul, Matrix.sub_mul, Matrix.one_mul, rangeProj_mul_self, sub_self]
      rfl
    have hX : X - rangeProj q.2 * X = 0 := by
      rw [show X - rangeProj q.2 * X = (1 - rangeProj q.2) * X by
        rw [Matrix.sub_mul, Matrix.one_mul]]
      refine funext fun i => ?_
      rw [mul_apply_eq_vecMul, h.linearAutoencoder_vecMul_eq_zero hc hBc (hw i)]
      rfl
    rw [hX, norm_zero, zero_pow two_ne_zero]
    positivity

end TauCeti.Neuromanifold
