/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.Matrix.Eigenvalues.PrincipalProjection
public import TauCeti.Geometry.Neuromanifold.LinearAutoencoder.Fiber
public import TauCeti.Geometry.Neuromanifold.LinearAutoencoder.Loss
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Algebra.Star.SelfAdjoint
import TauCeti.Analysis.InnerProductSpace.Euclidean.Space
import TauCeti.Analysis.Matrix.EuclideanLin.Projection
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# The global minimizers of the square loss of a linear autoencoder

Let `X` be a real `n × m` data matrix whose columns are the samples, and let `Σ = X Xᴴ` be its
second-moment matrix, with eigenvalues `λᵢ ≥ 0`. For a threshold `c`, the principal projection
`P = Matrix.principalProjection Σ c` of `Σ` is the orthogonal projection onto the sum of the
eigenspaces of `Σ` for the eigenvalues at least `c`.

If exactly `p` eigenvalues of `Σ`, counted with multiplicity, are at least `c` (for `0 < p < n`
this says that the `p`-th and `(p + 1)`-st largest eigenvalues are separated by `c`), then a
parameter `(A, B)` of the linear autoencoder of hidden width `p` is a global minimizer of the
square loss exactly when the network sends the data to their principal projections: `B A X = P X`.
When `X` has rank `n` the condition reads `B A = P`, and the global minimizers form a single orbit
of the general linear group `GL_p` acting by `(A, B) ↦ (C A, B C⁻¹)`.
For hidden width one, when the largest eigenvalue of `Σ` is simple with unit eigenvector `θ`,
the principal projection is `θ θᵀ` and the condition reads `B A X = θ θᵀ X`.

Without a separating threshold the minimizers need not have a common product: for
`X = diag(2, 2, 1)` and `p = 1` both `e₁ e₁ᵀ` and `u uᵀ`, `u = (3/5, 4/5, 0)`, are products `B A`
at global minimizers.

The proof combines Ky Fan's trace inequality for projections and its equality case
(`IsStarProjection.re_trace_mul_le_re_trace_principalProjection_mul` and
`IsStarProjection.mul_principalProjection_eq_of_re_trace_mul_le`) with Pythagoras. For any
parameter, with `Q` the projection onto the column space of `B`, the loss is
`‖Q X - B A X‖² + ‖X - Q X‖²`, and `‖X - Q X‖² = tr Σ - tr (Q Σ)` is at least `tr Σ - tr (P Σ)`.
At a global minimizer both inequalities are equalities, so `B A X = Q X` and `Q P = Q`, and then
Pythagoras for `P` gives `Q X = P X`.

## Main statements

* `TauCeti.Neuromanifold.trace_sub_trace_principalProjection_mul_le_linearAutoencoderLoss`: if at
  least `p` eigenvalues are at least `c`, the loss is at least `tr (X Xᴴ) - tr (P X Xᴴ)`.
* `TauCeti.Neuromanifold.isMinOn_linearAutoencoderLoss_iff`: if exactly `p` eigenvalues are at
  least `c`, the global minimizers are the parameters with `B A X = P X`.
* `TauCeti.Neuromanifold.isMinOn_linearAutoencoderLoss_iff_of_rank_eq`,
  `TauCeti.Neuromanifold.isMinOn_linearAutoencoderLoss_iff_glSetoid`: if moreover `X` has rank
  `n`, the global minimizers are the parameters with `B A = P`, and they form one `GL_p`-orbit.
* `TauCeti.Neuromanifold.isMinOn_linearAutoencoderLoss_iff_vecMulVec`,
  `TauCeti.Neuromanifold.isMinOn_linearAutoencoderLoss_iff_of_card_eq_one`: for hidden width one
  and a unit eigenvector `θ` of `X Xᴴ` for a simple largest eigenvalue, the global minimizers are
  the parameters with `B A X = θ θᵀ X`.

## References

* Yi Zhou and Yingbin Liang, *Critical points of neural networks: analytical forms and landscape
  properties*, arXiv:1710.11205v1 (2017), Proposition 2.
* Pierre Baldi and Kurt Hornik, *Neural networks and principal component analysis: learning from
  examples without local minima*, Neural Networks 2(1) (1989), 53–58.
-/

public section

open Finset Matrix
open scoped Matrix.Norms.Frobenius

namespace TauCeti.Neuromanifold

variable {n p : ℕ} {ι : Type*} [Fintype ι]

/-- For every parameter `(A, B)`, with `Q` the orthogonal projection onto the column space of `B`,
the loss splits by Pythagoras as `‖Q X - B A X‖² + ‖X - Q X‖²`. -/
private theorem linearAutoencoderLoss_eq_add_rangeProj (X : Matrix (Fin n) ι ℝ)
    (q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ) :
    linearAutoencoderLoss X q =
      ‖rangeProj q.2 * X - q.2 * q.1 * X‖ ^ 2 + ‖X - rangeProj q.2 * X‖ ^ 2 := by
  have hQB : rangeProj q.2 * (q.2 * q.1 * X) = q.2 * q.1 * X := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, rangeProj_mul_self]
  rw [linearAutoencoderLoss_eq_frobenius_norm_sq,
    (isStarProjection_rangeProj q.2).frobenius_norm_sq_eq_add (X - q.2 * q.1 * X),
    Matrix.mul_sub, hQB, sub_sub_sub_cancel_right]

/-- If at least `p` eigenvalues of `X Xᴴ` are at least `c`, the loss of every parameter of the
linear autoencoder of hidden width `p` is at least `tr (X Xᴴ) - tr (P X Xᴴ)`, for the principal
projection `P` of `X Xᴴ` at the threshold `c`. -/
theorem trace_sub_trace_principalProjection_mul_le_linearAutoencoderLoss
    {X : Matrix (Fin n) ι ℝ} {c : ℝ}
    (hp : p ≤ #{i | c ≤ (isHermitian_mul_conjTranspose_self X).eigenvalues i})
    (q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ) :
    (X * Xᴴ).trace -
        ((X * Xᴴ).principalProjection c * (X * Xᴴ)).trace ≤
      linearAutoencoderLoss X q := by
  have hQ := isStarProjection_rangeProj q.2
  have hKF : (rangeProj q.2 * (X * Xᴴ)).trace ≤
      ((X * Xᴴ).principalProjection c * (X * Xᴴ)).trace := by
    simpa only [RCLike.re_to_real] using
      hQ.re_trace_mul_le_re_trace_principalProjection_mul (posSemidef_self_mul_conjTranspose X)
        ((rank_rangeProj q.2).trans_le ((rank_le_width q.2).trans hp))
  rw [linearAutoencoderLoss_eq_add_rangeProj, hQ.frobenius_norm_sub_mul_sq, RCLike.re_to_real,
    RCLike.re_to_real]
  nlinarith [sq_nonneg ‖rangeProj q.2 * X - q.2 * q.1 * X‖]

/-- **The global minimizers of the linear autoencoder.** If exactly `p` eigenvalues of `X Xᴴ`,
counted with multiplicity, are at least `c`, then a parameter `(A, B)` of the linear autoencoder of
hidden width `p` is a global minimizer of the square loss exactly when the network sends the data
to their principal projections: `B A X = P X` for the principal projection `P` of `X Xᴴ` at the
threshold `c`. -/
theorem isMinOn_linearAutoencoderLoss_iff {X : Matrix (Fin n) ι ℝ} {c : ℝ}
    (hc : #{i | c ≤ (isHermitian_mul_conjTranspose_self X).eigenvalues i} = p)
    {q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ} :
    IsMinOn (linearAutoencoderLoss X) Set.univ q ↔
      q.2 * q.1 * X = (X * Xᴴ).principalProjection c * X := by
  have hlow := trace_sub_trace_principalProjection_mul_le_linearAutoencoderLoss hc.ge
  have hprank := (isHermitian_mul_conjTranspose_self X).rank_principalProjection c
  set P := (X * Xᴴ).principalProjection c
  have hP : IsStarProjection P := (X * Xᴴ).isStarProjection_principalProjection c
  refine ⟨fun hq ↦ ?_, fun h q' _ ↦ ?_⟩
  swap
  · rw [linearAutoencoderLoss_eq_trace_sub_of_isStarProjection hP h]
    exact hlow q'
  -- A parameter realizing `P` attains `tr (X Xᴴ) - tr (P X Xᴴ)`.
  obtain ⟨L, R, hLR⟩ := (rank_le_iff_exists_eq_mul P p).1 (hprank ▸ hc.le)
  have hPX : ‖X - P * X‖ ^ 2 = (X * Xᴴ).trace - (P * (X * Xᴴ)).trace := by
    rw [hP.frobenius_norm_sub_mul_sq, RCLike.re_to_real, RCLike.re_to_real]
  have hmin : linearAutoencoderLoss X q ≤ ‖X - P * X‖ ^ 2 := by
    have h : linearAutoencoderLoss X q ≤ linearAutoencoderLoss X (R, L) := hq (Set.mem_univ _)
    rwa [linearAutoencoderLoss_eq_frobenius_norm_sq (q := (R, L)), ← hLR] at h
  -- Hence both terms of the Pythagoras splitting are extremal.
  set Q := rangeProj q.2
  have hQ : IsStarProjection Q := isStarProjection_rangeProj q.2
  have hrank : Q.rank ≤ #{i | c ≤ (isHermitian_mul_conjTranspose_self X).eigenvalues i} :=
    (rank_rangeProj q.2).trans_le ((rank_le_width q.2).trans hc.ge)
  have hKF : (Q * (X * Xᴴ)).trace ≤ (P * (X * Xᴴ)).trace := by
    simpa only [RCLike.re_to_real] using
      hQ.re_trace_mul_le_re_trace_principalProjection_mul
        (posSemidef_self_mul_conjTranspose X) hrank
  have hQX : ‖X - Q * X‖ ^ 2 = (X * Xᴴ).trace - (Q * (X * Xᴴ)).trace := by
    rw [hQ.frobenius_norm_sub_mul_sq, RCLike.re_to_real, RCLike.re_to_real]
  have hsplit := linearAutoencoderLoss_eq_add_rangeProj X q
  rw [hQX] at hsplit
  have hBA : ‖Q * X - q.2 * q.1 * X‖ ^ 2 = 0 :=
    le_antisymm (by nlinarith [sq_nonneg ‖Q * X - q.2 * q.1 * X‖]) (sq_nonneg _)
  have htr : (P * (X * Xᴴ)).trace ≤ (Q * (X * Xᴴ)).trace := by
    nlinarith [sq_nonneg ‖Q * X - q.2 * q.1 * X‖]
  -- The equality case of Ky Fan's inequality puts the range of `Q` inside that of `P`, and then
  -- Pythagoras for `P` gives `Q X = P X`.
  have hQP : Q * P = Q :=
    hQ.mul_principalProjection_eq_of_re_trace_mul_le (posSemidef_self_mul_conjTranspose X) hrank
      (by simpa only [RCLike.re_to_real] using htr)
  have hPQ : P * Q = Q := hQ.isSelfAdjoint.mul_eq_right_of_mul_eq_left hP.isSelfAdjoint hQP
  have hpy := hP.frobenius_norm_sq_eq_add (X - Q * X)
  rw [Matrix.mul_sub, ← Matrix.mul_assoc, hPQ, sub_sub_sub_cancel_right, hQX, hPX] at hpy
  have hPQX : ‖P * X - Q * X‖ ^ 2 = 0 := by linarith
  rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hBA hPQX
  rw [← hBA, hPQX]

/-- If moreover `X` has rank `n`, so that `X Xᴴ` is invertible, a parameter `(A, B)` is a global
minimizer exactly when `B A = P` for the principal projection `P` of `X Xᴴ` at the
threshold `c`. -/
theorem isMinOn_linearAutoencoderLoss_iff_of_rank_eq {X : Matrix (Fin n) ι ℝ} {c : ℝ}
    (hc : #{i | c ≤ (isHermitian_mul_conjTranspose_self X).eigenvalues i} = p) (hX : X.rank = n)
    {q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ} :
    IsMinOn (linearAutoencoderLoss X) Set.univ q ↔
      q.2 * q.1 = (X * Xᴴ).principalProjection c := by
  rw [isMinOn_linearAutoencoderLoss_iff hc]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hinj := (rank_eq_card_iff_vecMul_injective X).1 (by rw [hX, Fintype.card_fin])
  ext i j
  refine congrFun (hinj ?_) j
  simpa only [← mul_apply_eq_vecMul] using congrFun h i

/-- If exactly `p` eigenvalues of `X Xᴴ` are at least `c` and `X` has rank `n`, the global
minimizers of the loss form a single orbit of `GL_p`: given one global minimizer `q`, a parameter
is a global minimizer exactly when it is `glSetoid`-equivalent to `q`. -/
theorem isMinOn_linearAutoencoderLoss_iff_glSetoid {X : Matrix (Fin n) ι ℝ} {c : ℝ}
    (hc : #{i | c ≤ (isHermitian_mul_conjTranspose_self X).eigenvalues i} = p) (hX : X.rank = n)
    {q q' : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ}
    (hq : IsMinOn (linearAutoencoderLoss X) Set.univ q) :
    IsMinOn (linearAutoencoderLoss X) Set.univ q' ↔ glSetoid ℝ n p q' q := by
  have h := (isMinOn_linearAutoencoderLoss_iff_of_rank_eq hc hX).1 hq
  have hpn : p ≤ n := hc ▸ (card_filter_le _ _).trans_eq (by rw [card_univ, Fintype.card_fin])
  have hid := (identifiableAt_glSetoid_iff q).2 (by
    rw [h, (isHermitian_mul_conjTranspose_self X).rank_principalProjection, hc, min_eq_left hpn])
  rw [isMinOn_linearAutoencoderLoss_iff_of_rank_eq hc hX, ← h, ← identifiableAt_iff.1 hid q',
    linearAutoencoder_apply, linearAutoencoder_apply]
  exact mulVec_injective.eq_iff.symm

/-- **The global minimizers for one hidden unit.** Let `θ` be a unit eigenvector of `X Xᴴ` for an
eigenvalue `γ` such that exactly one eigenvalue of `X Xᴴ`, counted with multiplicity, is at least
`γ`, so that `γ` is the largest eigenvalue and it is simple. Then a parameter `(A, B)` of the
linear autoencoder of hidden width one is a global minimizer of the square loss exactly when
`B A X = θ θᵀ X`. -/
theorem isMinOn_linearAutoencoderLoss_iff_vecMulVec {X : Matrix (Fin n) ι ℝ} {θ : Fin n → ℝ}
    (hθ : θ ⬝ᵥ θ = 1) {γ : ℝ} (hγ : (X * Xᴴ) *ᵥ θ = γ • θ)
    (hc : #{i | γ ≤ (isHermitian_mul_conjTranspose_self X).eigenvalues i} = 1)
    {q : Matrix (Fin 1) (Fin n) ℝ × Matrix (Fin n) (Fin 1) ℝ} :
    IsMinOn (linearAutoencoderLoss X) Set.univ q ↔ q.2 * q.1 * X = vecMulVec θ θ * X := by
  rw [isMinOn_linearAutoencoderLoss_iff hc,
    (isHermitian_mul_conjTranspose_self X).principalProjection_eq_vecMulVec hc.le
      (by simpa using hγ) le_rfl (by simpa using hθ), star_trivial]

/-- **The minimizers for one hidden unit**, for a unit eigenvector `θ` in `EuclideanSpace`: if `θ`
is a unit eigenvector of `X Xᴴ` for `γ`, and exactly one eigenvalue of `X Xᴴ`, counted with
multiplicity, is at least `γ`, then a parameter `(A, B)` of the linear autoencoder of hidden width
one is a global minimizer of the square loss exactly when `B A X = θ θᵀ X`. -/
theorem isMinOn_linearAutoencoderLoss_iff_of_card_eq_one {X : Matrix (Fin n) ι ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : ‖θ‖ = 1) {γ : ℝ}
    (hγ : toEuclideanCLM (𝕜 := ℝ) (X * Xᴴ) θ = γ • θ)
    (hcard : #{i | γ ≤ (isHermitian_mul_conjTranspose_self X).eigenvalues i} = 1)
    {q : Matrix (Fin 1) (Fin n) ℝ × Matrix (Fin n) (Fin 1) ℝ} :
    IsMinOn (linearAutoencoderLoss X) Set.univ q ↔ q.2 * q.1 * X = vecMulVec ⇑θ ⇑θ * X :=
  isMinOn_linearAutoencoderLoss_iff_vecMulVec
    (by simpa [hθ] using EuclideanSpace.star_dotProduct_self_eq_norm_sq θ)
    (by simpa using congrArg WithLp.ofLp hγ) hcard

end TauCeti.Neuromanifold
