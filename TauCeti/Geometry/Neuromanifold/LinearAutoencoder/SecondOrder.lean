/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Neuromanifold.LinearAutoencoder.CriticalPoint
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Analysis.Matrix.RangeFinder
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# Local minima of the square loss of a linear autoencoder are global

Let `X` be a real `n × m` data matrix whose columns are the samples, and let
`linearAutoencoderLoss X (A, B) = ‖X - B A X‖²` be the square loss of the linear autoencoder of
hidden width `p`. This file proves that the loss has no spurious local minima: every local
minimum is a global minimum.

## Main statements

* `TauCeti.Neuromanifold.two_mul_inner_le_norm_sq_of_isLocalMin_linearAutoencoderLoss`: the
  second-order necessary condition. At a local minimum `q = (A, B)`, along every direction
  `d = (dA, dB)` the coefficient `‖(dB A + B dA) X‖² - 2 ⟪X - B A X, dB dA X⟫` of `s²` in the loss
  along the line `s ↦ q + s • d` is nonnegative.
* `TauCeti.Neuromanifold.isMinOn_linearAutoencoderLoss_of_isLocalMin`: every local minimum of the
  loss is a global minimum.

## Implementation notes

A local minimum `(A, B)` is a critical point, so the network sends the data to `P X`, where `P`
is the orthogonal projection onto the column space `S` of `B`, and `P` commutes with `X Xᴴ`. The
second-order condition along rank-one directions gives two facts.

* For `u ∈ S` and `w ∈ Sᗮ`, `‖u‖² ‖Xᴴ w‖² ≤ ‖w‖² ‖Xᴴ u‖²`: the Rayleigh quotients of `X Xᴴ` on
  `Sᗮ` are at most those on `S`.
* If `B` has a nonzero kernel vector, then `Xᴴ w = 0` for every `w ∈ Sᗮ`, so `P X = X` and the
  loss is `0`.

Otherwise `B` has rank `p`. For another parameter `(A', B')`, let `Q` be the projection
onto the column space of `B'`, of rank at most `p`. Its loss is at least `‖X - Q X‖²`, and summing
the comparison of Rayleigh quotients over the rows of `(1 - Q) P` and of `Q (1 - P)` shows
`‖Q X‖ ≤ ‖P X‖`, so the loss at `(A, B)`, which is `‖X‖² - ‖P X‖²`, is at most `‖X - Q X‖²`.
Unlike the classical argument, this comparison needs no ordering of the eigenvalues of `X Xᴴ`.

## References

* Yi Zhou and Yingbin Liang, *Critical points of neural networks: analytical forms and landscape
  properties*, arXiv:1710.11205v1 (2017), Theorem 2 and its proof.
* Pierre Baldi and Kurt Hornik, *Neural networks and principal component analysis: learning from
  examples without local minima*, Neural Networks 2 (1989), 53–58, for the statement when `X Xᴴ`
  is invertible.
-/

public section

namespace TauCeti.Neuromanifold

open Matrix Filter Topology
open scoped InnerProductSpace Matrix.Norms.Frobenius

variable {n p : ℕ} {ι : Type*} [Fintype ι]

/-- At a local minimum `q`, the loss along each line `s ↦ q + s • d` is eventually at least its
value at `q`. -/
private theorem eventually_le_linearAutoencoderLoss_add_smul {X : Matrix (Fin n) ι ℝ}
    {q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ}
    (hq : IsLocalMin (linearAutoencoderLoss X) q)
    (d : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ) :
    ∀ᶠ s in 𝓝 (0 : ℝ), linearAutoencoderLoss X q ≤ linearAutoencoderLoss X (q + s • d) := by
  have hcont : Continuous fun s : ℝ => q + s • d := by fun_prop
  have hline : Tendsto (fun s : ℝ => q + s • d) (𝓝 0) (𝓝 q) := by
    simpa using hcont.tendsto 0
  exact hline.eventually (p := fun y => linearAutoencoderLoss X q ≤ linearAutoencoderLoss X y) hq

/-- A local minimum of the loss is a critical point. -/
private theorem isLinearAutoencoderCriticalPoint_of_isLocalMin {X : Matrix (Fin n) ι ℝ}
    {q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ}
    (hq : IsLocalMin (linearAutoencoderLoss X) q) : IsLinearAutoencoderCriticalPoint X q := by
  refine isLinearAutoencoderCriticalPoint_def.2 fun d => ?_
  have hmin : IsLocalMin (fun s : ℝ => linearAutoencoderLoss X (q + s • d)) 0 := by
    simpa only [IsLocalMin, IsMinFilter, zero_smul, add_zero] using
      eventually_le_linearAutoencoderLoss_add_smul hq d
  have hd := hasDerivAt_linearAutoencoderLoss_add_smul X q d
  exact hd.congr_deriv (hmin.hasDerivAt_eq_zero hd)

/-- **The second-order necessary condition.** At a local minimum `q = (A, B)` of the loss, for
every direction `d = (dA, dB)`, `2 ⟪X - B A X, dB dA X⟫ ≤ ‖(dB A + B dA) X‖²`: the coefficient of
`s²` in the loss along the line `s ↦ q + s • d` is nonnegative. -/
theorem two_mul_inner_le_norm_sq_of_isLocalMin_linearAutoencoderLoss {X : Matrix (Fin n) ι ℝ}
    {q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ}
    (hq : IsLocalMin (linearAutoencoderLoss X) q)
    (d : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ) :
    2 * ⟪X - q.2 * q.1 * X, d.2 * d.1 * X⟫_ℝ ≤ ‖(d.2 * q.1 + q.2 * d.1) * X‖ ^ 2 := by
  -- The even part of `s ↦ ‖R - s L - s² Q‖²` is `‖R‖² + s² (‖L‖² - 2 ⟪R, Q⟫ + s² ‖Q‖²)`.
  have heven (R L Q : Matrix (Fin n) ι ℝ) (s : ℝ) :
      ‖R - s • L - s ^ 2 • Q‖ ^ 2 + ‖R - (-s) • L - (-s) ^ 2 • Q‖ ^ 2 =
        2 * ‖R‖ ^ 2 + 2 * s ^ 2 * (‖L‖ ^ 2 - 2 * ⟪R, Q⟫_ℝ + s ^ 2 * ‖Q‖ ^ 2) := by
    simp only [norm_sub_sq_real, inner_sub_left, real_inner_smul_left, real_inner_smul_right,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  set c := ‖(d.2 * q.1 + q.2 * d.1) * X‖ ^ 2 - 2 * ⟪X - q.2 * q.1 * X, d.2 * d.1 * X⟫_ℝ
  set K := ‖d.2 * d.1 * X‖ ^ 2
  have hneg : Tendsto (fun s : ℝ => -s) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : ℝ))
  have hev : ∀ᶠ s in 𝓝[≠] (0 : ℝ), 0 ≤ c + s ^ 2 * K := by
    filter_upwards [nhdsWithin_le_nhds (eventually_le_linearAutoencoderLoss_add_smul hq d),
      nhdsWithin_le_nhds (hneg.eventually (eventually_le_linearAutoencoderLoss_add_smul hq d)),
      self_mem_nhdsWithin] with s h₁ h₂ hs
    have hsum := heven (X - q.2 * q.1 * X) ((d.2 * q.1 + q.2 * d.1) * X) (d.2 * d.1 * X) s
    rw [← linearAutoencoderLoss_add_smul, ← linearAutoencoderLoss_add_smul,
      ← linearAutoencoderLoss_eq_frobenius_norm_sq] at hsum
    have hs0 : s ≠ 0 := hs
    have hs2 : 0 < s ^ 2 := by positivity
    exact (mul_nonneg_iff_of_pos_left (mul_pos two_pos hs2)).1 (by linarith)
  have ht : Tendsto (fun s : ℝ => c + s ^ 2 * K) (𝓝[≠] 0) (𝓝 c) := by
    have hcont : Continuous (fun s : ℝ => c + s ^ 2 * K) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  linarith [ge_of_tendsto ht hev]

/-- The second-order condition at a local minimum `(A, B)` along the rank-one direction
`dA = c wᵀ`, `dB = w gᵀ`, for `w` orthogonal to the column space of `B` and to `B c`. -/
private theorem two_mul_dotProduct_le_of_isLocalMin {X : Matrix (Fin n) ι ℝ}
    {q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ}
    (hq : IsLocalMin (linearAutoencoderLoss X) q) {w : Fin n → ℝ}
    (hw : w ᵥ* rangeProj q.2 = 0) (c g : Fin p → ℝ) (hwc : w ⬝ᵥ (q.2 *ᵥ c) = 0) :
    2 * (g ⬝ᵥ c) * ((w ᵥ* X) ⬝ᵥ (w ᵥ* X)) ≤
      (w ⬝ᵥ w) * ((g ᵥ* (q.1 * X)) ⬝ᵥ (g ᵥ* (q.1 * X))) +
        ((q.2 *ᵥ c) ⬝ᵥ (q.2 *ᵥ c)) * ((w ᵥ* X) ⬝ᵥ (w ᵥ* X)) := by
  have h := two_mul_inner_le_norm_sq_of_isLocalMin_linearAutoencoderLoss hq
    (vecMulVec c w, vecMulVec w g)
  have hX := (isLinearAutoencoderCriticalPoint_of_isLocalMin hq).mul_mul_eq_rangeProj_mul
  have hinner (M : Matrix (Fin n) ι ℝ) (v : ι → ℝ) : ⟪M, vecMulVec w v⟫_ℝ = (w ᵥ* M) ⬝ᵥ v := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, mul_vecMulVec, trace_vecMulVec,
      conjTranspose_eq_transpose_of_trivial, mulVec_transpose]
  have hres : w ᵥ* (X - q.2 * q.1 * X) = w ᵥ* X := by
    rw [hX, vecMul_sub, ← vecMul_vecMul, hw, zero_vecMul, sub_zero]
  have hQ : vecMulVec w g * vecMulVec c w * X = (g ⬝ᵥ c) • vecMulVec w (w ᵥ* X) := by
    rw [vecMulVec_mul_vecMulVec, vecMulVec_mul, smul_vecMul, vecMulVec_smul]
  have hL : (vecMulVec w g * q.1 + q.2 * vecMulVec c w) * X =
      vecMulVec w (g ᵥ* (q.1 * X)) + vecMulVec (q.2 *ᵥ c) (w ᵥ* X) := by
    simp only [Matrix.add_mul, vecMulVec_mul, mul_vecMulVec, vecMul_vecMul]
  -- The two rank-one summands of `(dB A + B dA) X` are orthogonal, since `w ⟂ B c`.
  have hnorm (a b : Fin n → ℝ) (x y : ι → ℝ) (hab : a ⬝ᵥ b = 0) :
      ‖vecMulVec a x + vecMulVec b y‖ ^ 2 = (a ⬝ᵥ a) * (x ⬝ᵥ x) + (b ⬝ᵥ b) * (y ⬝ᵥ y) := by
    have hexp : (a ⬝ᵥ a) * (x ⬝ᵥ x) + (b ⬝ᵥ b) * (y ⬝ᵥ y) =
        (a ⬝ᵥ a) * (x ⬝ᵥ x) + 2 * ((a ⬝ᵥ b) * (x ⬝ᵥ y)) + (b ⬝ᵥ b) * (y ⬝ᵥ y) := by
      rw [hab]
      ring
    rw [hexp, frobenius_norm_sq_eq_sum_norm_sq]
    simp only [Matrix.add_apply, Matrix.vecMulVec_apply, Real.norm_eq_abs, sq_abs, dotProduct]
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_mul_sum]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  dsimp only at h
  rw [hQ, hL, real_inner_smul_right, hinner, hres, hnorm _ _ _ _ hwc] at h
  linarith

/-- At a local minimum `(A, B)`, the Rayleigh quotients of `X Xᴴ` on the orthogonal complement of
the column space `S` of `B` are at most those on `S`: `‖u‖² ‖Xᴴ w‖² ≤ ‖w‖² ‖Xᴴ u‖²` for `u ∈ S` and
`w ∈ Sᗮ`, written with row vectors. -/
private theorem dotProduct_mul_le_of_isLocalMin {X : Matrix (Fin n) ι ℝ}
    {q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ}
    (hq : IsLocalMin (linearAutoencoderLoss X) q) {u w : Fin n → ℝ}
    (hu : u ᵥ* rangeProj q.2 = u) (hw : w ᵥ* rangeProj q.2 = 0) :
    (u ⬝ᵥ u) * ((w ᵥ* X) ⬝ᵥ (w ᵥ* X)) ≤ (w ⬝ᵥ w) * ((u ᵥ* X) ⬝ᵥ (u ᵥ* X)) := by
  have hX := (isLinearAutoencoderCriticalPoint_of_isLocalMin hq).mul_mul_eq_rangeProj_mul
  obtain ⟨M, hM⟩ := exists_rangeProj_eq_mul q.2
  have hPt : (rangeProj q.2)ᵀ = rangeProj q.2 := by
    rw [← conjTranspose_eq_transpose_of_trivial, conjTranspose_rangeProj]
  -- `u = B (M u)` lies in the column space of `B`.
  have hBc : q.2 *ᵥ (M *ᵥ u) = u := by
    rw [mulVec_mulVec, ← hM, ← hPt, mulVec_transpose, hu]
  have hg : (u ᵥ* q.2) ᵥ* (q.1 * X) = u ᵥ* X := by
    rw [vecMul_vecMul, ← Matrix.mul_assoc, hX, ← vecMul_vecMul, hu]
  have hgc : (u ᵥ* q.2) ⬝ᵥ (M *ᵥ u) = u ⬝ᵥ u := by
    rw [← dotProduct_mulVec, hBc]
  have hwu : w ⬝ᵥ (q.2 *ᵥ (M *ᵥ u)) = 0 := by
    rw [hBc, ← hu, ← mulVec_transpose, hPt, dotProduct_mulVec, hw, zero_dotProduct]
  have h := two_mul_dotProduct_le_of_isLocalMin hq hw (M *ᵥ u) (u ᵥ* q.2) hwu
  rw [hg, hgc, hBc] at h
  linarith

/-- At a local minimum `(A, B)` at which `B` has a nonzero kernel vector, `Xᴴ w = 0` for every `w`
orthogonal to the column space of `B`, written with row vectors. -/
private theorem vecMul_eq_zero_of_isLocalMin {X : Matrix (Fin n) ι ℝ}
    {q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ}
    (hq : IsLocalMin (linearAutoencoderLoss X) q) {c : Fin p → ℝ} (hc : c ≠ 0)
    (hBc : q.2 *ᵥ c = 0) {w : Fin n → ℝ} (hw : w ᵥ* rangeProj q.2 = 0) : w ᵥ* X = 0 := by
  set K := (w ⬝ᵥ w) * ((c ᵥ* (q.1 * X)) ⬝ᵥ (c ᵥ* (q.1 * X)))
  set a := 2 * (c ⬝ᵥ c) * ((w ᵥ* X) ⬝ᵥ (w ᵥ* X))
  -- Along `dA = s c wᵀ`, `dB = w cᵀ`, the second-order condition reads `s a ≤ K` for all `s`.
  have h (s : ℝ) : s * a ≤ K := by
    have hsc : q.2 *ᵥ (s • c) = 0 := by rw [mulVec_smul, hBc, smul_zero]
    have := two_mul_dotProduct_le_of_isLocalMin hq hw (s • c) c (by rw [hsc, dotProduct_zero])
    rw [hsc, dotProduct_zero, zero_mul, add_zero, dotProduct_smul, smul_eq_mul] at this
    linarith
  have hnn (v : Fin p → ℝ) : 0 ≤ v ⬝ᵥ v := by
    simp only [dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  have hnn' (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v := by
    simp only [dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  have ha : a = 0 := by
    by_contra hne
    have hpos : 0 < a := lt_of_le_of_ne (by have := hnn c; have := hnn' (w ᵥ* X); positivity)
      (Ne.symm hne)
    have := h ((K + 1) / a)
    rw [div_mul_cancel₀ _ hpos.ne'] at this
    linarith
  rcases mul_eq_zero.1 ha with h₁ | h₂
  · rcases mul_eq_zero.1 h₁ with h₃ | h₃
    · norm_num at h₃
    · exact absurd (dotProduct_self_eq_zero.1 h₃) hc
  · exact dotProduct_self_eq_zero.1 h₂

/-- At a local minimum `(A, B)` at which `B` has rank less than `p`, the network reproduces the
data: `P X = X` for the projection `P` onto the column space of `B`. -/
private theorem sub_rangeProj_mul_eq_zero_of_isLocalMin {X : Matrix (Fin n) ι ℝ}
    {q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ}
    (hq : IsLocalMin (linearAutoencoderLoss X) q) (hrank : q.2.rank < p) :
    X - rangeProj q.2 * X = 0 := by
  obtain ⟨c, hc, hBc⟩ := (rank_lt_card_iff_exists_mulVec_eq_zero q.2).1 (by simpa using hrank)
  have hPP := rangeProj_mul_rangeProj q.2
  -- For every `v`, the vector `v (1 - P)` is orthogonal to the column space of `B`.
  have h : (1 - rangeProj q.2) * X = 0 := by
    refine ext_iff_vecMul.2 fun v => ?_
    rw [vecMul_zero, ← vecMul_vecMul]
    refine vecMul_eq_zero_of_isLocalMin hq hc hBc ?_
    rw [vecMul_vecMul, Matrix.sub_mul, Matrix.one_mul, hPP, sub_self, vecMul_zero]
  rwa [Matrix.sub_mul, Matrix.one_mul] at h

/-- The comparison of Rayleigh quotients, summed over the rows of `U` and `V`. -/
private theorem norm_sq_mul_norm_mul_sq_le_of_isLocalMin {X : Matrix (Fin n) ι ℝ}
    {q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ}
    (hq : IsLocalMin (linearAutoencoderLoss X) q) {U V : Matrix (Fin n) (Fin n) ℝ}
    (hU : U * rangeProj q.2 = U) (hV : V * rangeProj q.2 = 0) :
    ‖U‖ ^ 2 * ‖V * X‖ ^ 2 ≤ ‖V‖ ^ 2 * ‖U * X‖ ^ 2 := by
  have hsq₁ (M : Matrix (Fin n) (Fin n) ℝ) : ‖M‖ ^ 2 = ∑ i, M i ⬝ᵥ M i := by
    rw [frobenius_norm_sq_eq_sum_norm_sq]
    simp only [Real.norm_eq_abs, sq, abs_mul_abs_self, dotProduct]
  have hsq₂ (M : Matrix (Fin n) ι ℝ) : ‖M‖ ^ 2 = ∑ i, M i ⬝ᵥ M i := by
    rw [frobenius_norm_sq_eq_sum_norm_sq]
    simp only [Real.norm_eq_abs, sq, abs_mul_abs_self, dotProduct]
  rw [hsq₁ U, hsq₁ V, hsq₂ (V * X), hsq₂ (U * X), mul_comm (∑ i, V i ⬝ᵥ V i),
    Finset.sum_mul_sum, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [mul_apply_eq_vecMul, mul_apply_eq_vecMul, mul_comm ((U i ᵥ* X) ⬝ᵥ _)]
  refine dotProduct_mul_le_of_isLocalMin hq ?_ ?_
  · rw [← mul_apply_eq_vecMul, hU]
  · funext k
    rw [← mul_apply_eq_vecMul, hV, Matrix.zero_apply, Pi.zero_apply]

/-- At a local minimum `(A, B)` at which `B` has rank `p`, let `P` be the projection onto the
column space of `B` and `Q` a star projection of rank at most `p`. Then `(Q - Q P) X`, the image
under `Q` of the part of the data orthogonal to the column space, is no larger than
`(P - Q P) X`, the part of `P X` that `Q` misses. -/
private theorem norm_sub_mul_mul_sq_le_of_isLocalMin {X : Matrix (Fin n) ι ℝ}
    {q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ}
    (hq : IsLocalMin (linearAutoencoderLoss X) q) (hrank : q.2.rank = p)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : IsStarProjection Q) (hQr : Q.rank ≤ p) :
    ‖(Q - Q * rangeProj q.2) * X‖ ^ 2 ≤ ‖(rangeProj q.2 - Q * rangeProj q.2) * X‖ ^ 2 := by
  set P := rangeProj q.2 with hPdef
  have hP : IsStarProjection P := isStarProjection_rangeProj q.2
  have hPP : P * P = P := hP.isIdempotentElem.eq
  set U := P - Q * P
  set V := Q - Q * P
  have hUV := norm_sq_mul_norm_mul_sq_le_of_isLocalMin hq
    (by rw [Matrix.sub_mul, hPP, Matrix.mul_assoc, hPP] : U * P = U)
    (by rw [Matrix.sub_mul, Matrix.mul_assoc, hPP, sub_self] : V * P = 0)
  -- `‖V‖² = ‖Q‖² - ‖Q P‖² ≤ ‖P‖² - ‖Q P‖² = ‖U‖²`, by Pythagoras and `rank Q ≤ rank P`.
  have hUn : ‖P‖ ^ 2 = ‖Q * P‖ ^ 2 + ‖U‖ ^ 2 := hQ.frobenius_norm_sq_eq_add P
  have hVn : ‖Q‖ ^ 2 = ‖Q * P‖ ^ 2 + ‖V‖ ^ 2 := by
    have hPh : Pᴴ = P := hP.isSelfAdjoint.star_eq
    have hQh : Qᴴ = Q := hQ.isSelfAdjoint.star_eq
    rw [hP.frobenius_norm_sq_eq_add Q, ← frobenius_norm_conjTranspose (P * Q),
      ← frobenius_norm_conjTranspose (Q - P * Q), conjTranspose_mul, conjTranspose_sub,
      conjTranspose_mul, hPh, hQh]
  -- The squared Frobenius norm of a star projection is its trace, which is its rank.
  have hrk {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsStarProjection M) : ‖M‖ ^ 2 = M.rank := by
    have hMh : Mᴴ = M := hM.isSelfAdjoint.star_eq
    rw [← re_trace_conjTranspose_mul_self, RCLike.re_to_real, hMh, hM.isIdempotentElem.eq,
      hM.isIdempotentElem.trace_eq_rank]
  have hQP : ‖Q‖ ^ 2 ≤ ‖P‖ ^ 2 := by
    rw [hrk hQ, hrk hP, hPdef, rank_rangeProj, hrank]
    exact_mod_cast hQr
  -- With `‖U‖² ‖V X‖² ≤ ‖V‖² ‖U X‖²` and `‖V‖ ≤ ‖U‖`, this gives `‖V X‖ ≤ ‖U X‖`.
  rcases (sq_nonneg ‖U‖).eq_or_lt with h0 | hpos
  · have hV0 : V = 0 :=
      norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (by linarith [sq_nonneg ‖V‖]))
    rw [hV0, Matrix.zero_mul, norm_zero, zero_pow two_ne_zero]
    positivity
  · refine le_of_mul_le_mul_left ?_ hpos
    nlinarith [sq_nonneg ‖U * X‖]

/-- At a local minimum `(A, B)` at which `B` has rank `p`, every star projection `Q` of rank at
most `p` satisfies `‖Q X‖ ≤ ‖P X‖`, for `P` the projection onto the column space of `B`. -/
private theorem norm_mul_sq_le_of_isLocalMin {X : Matrix (Fin n) ι ℝ}
    {q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ}
    (hq : IsLocalMin (linearAutoencoderLoss X) q) (hrank : q.2.rank = p)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : IsStarProjection Q) (hQr : Q.rank ≤ p) :
    ‖Q * X‖ ^ 2 ≤ ‖rangeProj q.2 * X‖ ^ 2 := by
  have h := norm_sub_mul_mul_sq_le_of_isLocalMin hq hrank hQ hQr
  set P := rangeProj q.2
  have hP : IsStarProjection P := isStarProjection_rangeProj q.2
  have hPh : Pᴴ = P := hP.isSelfAdjoint.star_eq
  have hPS : P * (X * Xᴴ) = X * Xᴴ * P :=
    (isLinearAutoencoderCriticalPoint_of_isLocalMin hq).rangeProj_mul_comm
  -- The rows of `P X` are orthogonal to those of `X - P X`, because `P` commutes with `X Xᴴ`.
  have horth : Q * (P * X) * (Q * (X - P * X))ᴴ = 0 := by
    have h' : P * X * (X - P * X)ᴴ = P * (X * Xᴴ) - P * (X * Xᴴ) * P := by
      simp only [conjTranspose_sub, conjTranspose_mul, hPh, Matrix.mul_sub, Matrix.mul_assoc]
    rw [hPS, Matrix.mul_assoc (X * Xᴴ) P P, hP.isIdempotentElem.eq, sub_self] at h'
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (P * X), h', Matrix.zero_mul,
      Matrix.mul_zero]
  -- Pythagoras: `‖P X‖² = ‖Q P X‖² + ‖(P - Q P) X‖²` and `‖Q X‖² = ‖Q P X‖² + ‖(Q - Q P) X‖²`.
  have hPX : ‖P * X‖ ^ 2 = ‖Q * (P * X)‖ ^ 2 + ‖(P - Q * P) * X‖ ^ 2 := by
    rw [Matrix.sub_mul, Matrix.mul_assoc]
    exact hQ.frobenius_norm_sq_eq_add (P * X)
  have hQX : ‖Q * X‖ ^ 2 = ‖Q * (P * X)‖ ^ 2 + ‖(Q - Q * P) * X‖ ^ 2 := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, ← Matrix.mul_sub,
      ← frobenius_norm_add_sq_of_mul_conjTranspose_eq_zero horth, ← Matrix.mul_add,
      add_sub_cancel]
  linarith

/-- **No spurious local minima.** Every local minimum of the square loss of a linear autoencoder
is a global minimum. -/
theorem isMinOn_linearAutoencoderLoss_of_isLocalMin {X : Matrix (Fin n) ι ℝ}
    {q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ}
    (hq : IsLocalMin (linearAutoencoderLoss X) q) :
    IsMinOn (linearAutoencoderLoss X) Set.univ q := by
  refine isMinOn_univ_iff.2 fun q' => ?_
  have hX := (isLinearAutoencoderCriticalPoint_of_isLocalMin hq).mul_mul_eq_rangeProj_mul
  rw [linearAutoencoderLoss_eq_frobenius_norm_sq, linearAutoencoderLoss_eq_frobenius_norm_sq, hX]
  rcases (rank_le_width q.2).lt_or_eq with hrank | hrank
  · rw [sub_rangeProj_mul_eq_zero_of_isLocalMin hq hrank, norm_zero, zero_pow two_ne_zero]
    positivity
  · -- The loss at `(A', B')` is at least `‖X - Q X‖²` for the projection `Q` onto the column
    -- space of `B'`, and `‖X - P X‖² = ‖X‖² - ‖P X‖² ≤ ‖X‖² - ‖Q X‖² = ‖X - Q X‖²`.
    have hQ := isStarProjection_rangeProj q'.2
    have hle := frobenius_norm_sub_rangeProj_mul_le X q'.2 (q'.1 * X)
    rw [← Matrix.mul_assoc] at hle
    have hcmp := norm_mul_sq_le_of_isLocalMin hq hrank hQ
      ((rank_rangeProj q'.2).trans_le (rank_le_width q'.2))
    have h₁ := (isStarProjection_rangeProj q.2).frobenius_norm_sq_eq_add X
    have h₂ := hQ.frobenius_norm_sq_eq_add X
    nlinarith [norm_nonneg (X - rangeProj q'.2 * X)]

end TauCeti.Neuromanifold
