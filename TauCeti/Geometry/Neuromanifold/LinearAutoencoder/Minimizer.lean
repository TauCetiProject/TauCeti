/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Geometry.Neuromanifold.LinearAutoencoder.Fiber
public import TauCeti.Geometry.Neuromanifold.LinearAutoencoder.Loss
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.EuclideanLin.Projection
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.StarProjection.Basic
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# The global minimizers of the square loss of a linear autoencoder

Let `X` be a real `n × m` data matrix whose columns are the samples, and let `Σ = X Xᴴ` be its
second-moment matrix, with eigenvalues `λᵢ ≥ 0` and Mathlib's orthonormal eigenvector basis `vᵢ`.
For a threshold `c`, the principal projection `principalProjection X c = ∑_{c ≤ λᵢ} vᵢ vᵢᵀ` is the
orthogonal projection onto the sum of the eigenspaces of `Σ` for the eigenvalues at least `c`.

If exactly `p` eigenvalues of `Σ`, counted with multiplicity, are at least `c` (so the `p`-th and
`(p + 1)`-st largest eigenvalues are separated by `c`), then a parameter `(A, B)` of the linear
autoencoder of hidden width `p` is a global minimizer of the square loss exactly when the network
sends the data to their principal projections: `B A X = P X` with `P = principalProjection X c`.
When `X` has rank `n` the condition reads `B A = P`, and the global minimizers form a single orbit
of the general linear group `GL_p` acting by `(A, B) ↦ (C A, B C⁻¹)`.

Without a separating threshold the minimizers need not have a common product: for
`X = diag(2, 2, 1)` and `p = 1` both `e₁ e₁ᵀ` and `u uᵀ`, `u = (3/5, 4/5, 0)`, are products `B A`
at global minimizers.

The proof is Ky Fan's trace inequality for projections together with its equality case (Ky Fan's
maximum principle for orthonormal families is
`LinearMap.IsSymmetric.sum_re_inner_apply_self_le_sum_eigenvalues`; the equality case is what is
needed here). In the eigenvector
coordinates a star projection `Q` of rank at most `p` becomes a star projection `W` whose diagonal
entries `wᵢ ∈ [0, 1]` sum to `rank Q`, and `tr (Q Σ) = ∑ wᵢ λᵢ`. Comparing with
`tr (P Σ) = ∑_{c ≤ λᵢ} λᵢ` gives `tr (Q Σ) ≤ tr (P Σ)`, with equality only if `wᵢ = 0` whenever
`λᵢ < c`, that is `Q P = Q`. For any parameter the loss is at least `‖X - Q X‖² = tr Σ - tr (Q Σ)`,
with `Q` the projection onto the column space of `B`, and Pythagoras pins down the equality case.

## Main definitions

* `TauCeti.Neuromanifold.principalProjection X c`: the orthogonal projection onto the sum of the
  eigenspaces of `X Xᴴ` for the eigenvalues at least `c`.

## Main statements

* `TauCeti.Neuromanifold.principalProjection_eq_conjStarAlgAut`: the principal projection is the
  diagonal `0`/`1` matrix of the eigenvalues at least `c`, conjugated by the eigenvector unitary.
* `TauCeti.Neuromanifold.isStarProjection_principalProjection`,
  `TauCeti.Neuromanifold.principalProjection_mul_comm`,
  `TauCeti.Neuromanifold.rank_principalProjection`,
  `TauCeti.Neuromanifold.trace_principalProjection_mul`: it is an orthogonal projection commuting
  with `X Xᴴ`, its rank is the number of eigenvalues at least `c`, and `tr (P X Xᴴ)` is their sum.
* `TauCeti.Neuromanifold.trace_mul_le_trace_principalProjection_mul`,
  `TauCeti.Neuromanifold.mul_principalProjection_eq_of_trace_mul_le`: Ky Fan's inequality
  `tr (Q X Xᴴ) ≤ tr (P X Xᴴ)` for star projections `Q` of rank at most the number of eigenvalues at
  least `c`, and its equality case `Q P = Q`.
* `TauCeti.Neuromanifold.trace_sub_trace_principalProjection_mul_le_linearAutoencoderLoss`: if at
  least `p` eigenvalues are at least `c`, the loss is at least `tr (X Xᴴ) - tr (P X Xᴴ)`.
* `TauCeti.Neuromanifold.isMinOn_linearAutoencoderLoss_iff`: if exactly `p` eigenvalues are at
  least `c`, the global minimizers are the parameters with `B A X = P X`.
* `TauCeti.Neuromanifold.isMinOn_linearAutoencoderLoss_iff_of_rank_eq`,
  `TauCeti.Neuromanifold.isMinOn_linearAutoencoderLoss_iff_glSetoid`: if moreover `X` has rank
  `n`, the global minimizers are the parameters with `B A = P`, and they form one `GL_p`-orbit.

## References

* Yi Zhou and Yingbin Liang, *Critical points of neural networks: analytical forms and landscape
  properties*, arXiv:1710.11205v1 (2017), Proposition 2.
* Pierre Baldi and Kurt Hornik, *Neural networks and principal component analysis: learning from
  examples without local minima*, Neural Networks 2(1) (1989), 53–58.
-/

public section

open Finset Matrix Unitary
open scoped Matrix.Norms.Frobenius

namespace TauCeti.Neuromanifold

variable {n p : ℕ} {ι : Type*} [Fintype ι]

/-- The **principal projection** of the data `X` at the threshold `c`: the sum of `v vᵀ` over the
vectors `v` of Mathlib's orthonormal eigenvector basis of `X Xᴴ` with eigenvalue at least `c`. It
is the orthogonal projection onto the sum of the eigenspaces of `X Xᴴ` for the eigenvalues at
least `c`. -/
noncomputable def principalProjection (X : Matrix (Fin n) ι ℝ) (c : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ i with c ≤ (isHermitian_mul_conjTranspose_self X).eigenvalues i,
    vecMulVec ⇑((isHermitian_mul_conjTranspose_self X).eigenvectorBasis i)
      ⇑((isHermitian_mul_conjTranspose_self X).eigenvectorBasis i)

/-- Unfolds `principalProjection` to its sum over the eigenvector basis. -/
theorem principalProjection_def (X : Matrix (Fin n) ι ℝ) (c : ℝ) :
    principalProjection X c =
      ∑ i with c ≤ (isHermitian_mul_conjTranspose_self X).eigenvalues i,
        vecMulVec ⇑((isHermitian_mul_conjTranspose_self X).eigenvectorBasis i)
          ⇑((isHermitian_mul_conjTranspose_self X).eigenvectorBasis i) := (rfl)

/-- The principal projection is the diagonal matrix with entry `1` at the eigenvalues at least
`c` and `0` elsewhere, conjugated by the unitary matrix of eigenvectors. -/
theorem principalProjection_eq_conjStarAlgAut (X : Matrix (Fin n) ι ℝ) (c : ℝ) :
    principalProjection X c =
      conjStarAlgAut ℝ _ (isHermitian_mul_conjTranspose_self X).eigenvectorUnitary
        (diagonal fun i ↦ if c ≤ (isHermitian_mul_conjTranspose_self X).eigenvalues i then 1
          else 0) := by
  ext a b
  rw [principalProjection_def, conjStarAlgAut_apply, Matrix.mul_apply, Matrix.sum_apply,
    Finset.sum_filter]
  simp only [mul_diagonal, vecMulVec_apply, star_apply, IsHermitian.eigenvectorUnitary_apply,
    star_trivial, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]

/-- The principal projection is an orthogonal projection. -/
theorem isStarProjection_principalProjection (X : Matrix (Fin n) ι ℝ) (c : ℝ) :
    IsStarProjection (principalProjection X c) := by
  rw [principalProjection_eq_conjStarAlgAut]
  refine IsStarProjection.map (isStarProjection_diagonal_iff.2 fun i ↦ ?_) _
  split_ifs
  exacts [.one _, .zero _]

/-- The principal projection commutes with the second-moment matrix `X Xᴴ`. -/
theorem principalProjection_mul_comm (X : Matrix (Fin n) ι ℝ) (c : ℝ) :
    principalProjection X c * (X * Xᴴ) = X * Xᴴ * principalProjection X c := by
  have hX := (isHermitian_mul_conjTranspose_self X).spectral_theorem
  rw [principalProjection_eq_conjStarAlgAut]
  conv_lhs => arg 2; rw [hX]
  conv_rhs => arg 1; rw [hX]
  rw [← map_mul, ← map_mul, diagonal_mul_diagonal, diagonal_mul_diagonal]
  simp only [mul_comm]

/-- The trace of `P X Xᴴ`, for the principal projection `P` at the threshold `c`, is the sum of the
eigenvalues of `X Xᴴ` that are at least `c`, counted with multiplicity. -/
theorem trace_principalProjection_mul (X : Matrix (Fin n) ι ℝ) (c : ℝ) :
    (principalProjection X c * (X * Xᴴ)).trace =
      ∑ i with c ≤ (isHermitian_mul_conjTranspose_self X).eigenvalues i,
        (isHermitian_mul_conjTranspose_self X).eigenvalues i := by
  have hX := (isHermitian_mul_conjTranspose_self X).spectral_theorem
  rw [principalProjection_eq_conjStarAlgAut]
  conv_lhs => arg 1; arg 2; rw [hX]
  rw [← map_mul, trace_map', diagonal_mul_diagonal, trace_diagonal, Finset.sum_filter]
  simp only [Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq, ite_mul, one_mul, zero_mul]

/-- The rank of the principal projection at the threshold `c` is the number of eigenvalues of
`X Xᴴ` that are at least `c`, counted with multiplicity. -/
theorem rank_principalProjection (X : Matrix (Fin n) ι ℝ) (c : ℝ) :
    (principalProjection X c).rank =
      #{i | c ≤ (isHermitian_mul_conjTranspose_self X).eigenvalues i} := by
  have h := Matrix.IsIdempotentElem.trace_eq_rank
    (isStarProjection_principalProjection X c).isIdempotentElem
  rw [principalProjection_eq_conjStarAlgAut, trace_map', trace_diagonal, Finset.sum_boole,
    ← principalProjection_eq_conjStarAlgAut] at h
  exact_mod_cast h.symm

/-- The scalar core of Ky Fan's inequality: weights `wᵢ ≤ 1` of total mass at most `#s` on values
`lamᵢ`, all at least `c ≥ 0` on `s`, give a weighted sum at most `∑_{i ∈ s} lamᵢ`, with room
`∑_{i ∉ s} (c - lamᵢ) wᵢ` to spare. -/
private theorem sum_mul_add_sum_compl_le {κ : Type*} [Fintype κ] [DecidableEq κ] {lam w : κ → ℝ}
    {s : Finset κ} {c : ℝ} (hc : 0 ≤ c) (hs : ∀ i ∈ s, c ≤ lam i) (hw : ∀ i, w i ≤ 1)
    (hsum : ∑ i, w i ≤ #s) :
    ∑ i, w i * lam i + ∑ i ∈ sᶜ, (c - lam i) * w i ≤ ∑ i ∈ s, lam i := by
  have h1 : ∑ i ∈ s, (1 - w i) * c ≤ ∑ i ∈ s, (1 - w i) * lam i :=
    Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hs i hi) (sub_nonneg.2 (hw i))
  have h2 := Finset.sum_add_sum_compl s w
  have h3 := Finset.sum_add_sum_compl s fun i ↦ w i * lam i
  have h4 : ∑ i ∈ sᶜ, (c - lam i) * w i = c * ∑ i ∈ sᶜ, w i - ∑ i ∈ sᶜ, w i * lam i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h5 : ∑ i ∈ s, (1 - w i) * c = c * #s - c * ∑ i ∈ s, w i := by
    simp only [sub_mul, one_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.sum_mul]
    ring
  have h6 : ∑ i ∈ s, (1 - w i) * lam i = ∑ i ∈ s, lam i - ∑ i ∈ s, w i * lam i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  nlinarith [mul_le_mul_of_nonneg_left hsum hc]

/-- Ky Fan's inequality for the principal projection, with the room to spare: in the eigenvector
coordinates `W` of a star projection `Q` of rank at most the number of eigenvalues at least `c`,
`tr (Q X Xᴴ) + ∑_{λᵢ < c} (c' - λᵢ) Wᵢᵢ ≤ tr (P X Xᴴ)` with `c' = max c 0`. -/
private theorem exists_trace_mul_add_le (X : Matrix (Fin n) ι ℝ) (c : ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : IsStarProjection Q)
    (hrank : Q.rank ≤ #{i | c ≤ (isHermitian_mul_conjTranspose_self X).eigenvalues i}) :
    ∃ W : Matrix (Fin n) (Fin n) ℝ, IsStarProjection W ∧
      Q = conjStarAlgAut ℝ _ (isHermitian_mul_conjTranspose_self X).eigenvectorUnitary W ∧
      (Q * (X * Xᴴ)).trace + ∑ i with ¬c ≤ (isHermitian_mul_conjTranspose_self X).eigenvalues i,
        (max c 0 - (isHermitian_mul_conjTranspose_self X).eigenvalues i) * W i i ≤
        (principalProjection X c * (X * Xᴴ)).trace := by
  set hS := isHermitian_mul_conjTranspose_self X
  have hX := hS.spectral_theorem
  have hlam (i : Fin n) : 0 ≤ hS.eigenvalues i :=
    (posSemidef_self_mul_conjTranspose X).eigenvalues_nonneg i
  obtain ⟨W, rfl⟩ : ∃ W, Q = conjStarAlgAut ℝ _ hS.eigenvectorUnitary W :=
    ⟨_, ((conjStarAlgAut ℝ _ hS.eigenvectorUnitary).apply_symm_apply Q).symm⟩
  have hW : IsStarProjection W := by
    simpa only [StarAlgEquiv.symm_apply_apply] using
      hQ.map (conjStarAlgAut ℝ _ hS.eigenvectorUnitary).symm
  refine ⟨W, hW, rfl, ?_⟩
  have htr : (conjStarAlgAut ℝ _ hS.eigenvectorUnitary W * (X * Xᴴ)).trace =
      ∑ i, W i i * hS.eigenvalues i := by
    conv_lhs => arg 1; arg 2; rw [hX]
    rw [← map_mul, trace_map']
    simp [Matrix.trace, mul_diagonal]
  have hsum : ∑ i, W i i ≤ #{i | c ≤ hS.eigenvalues i} := by
    have h := Matrix.IsIdempotentElem.trace_eq_rank hQ.isIdempotentElem
    rw [trace_map'] at h
    rw [show ∑ i, W i i = W.trace from rfl, h]
    exact_mod_cast hrank
  rw [htr, trace_principalProjection_mul, ← Finset.compl_filter]
  refine sum_mul_add_sum_compl_le (le_max_right c 0)
    (fun i hi ↦ max_le (Finset.mem_filter.1 hi).2 (hlam i))
    (fun i ↦ ?_) hsum
  have h := hW.one_sub.diag_nonneg i
  rw [Matrix.sub_apply, Matrix.one_apply_eq] at h
  linarith

/-- **Ky Fan's inequality** for the principal projection `P` at the threshold `c`: a star
projection `Q` of rank at most the number of eigenvalues of `X Xᴴ` that are at least `c` has
`tr (Q X Xᴴ) ≤ tr (P X Xᴴ)`. -/
theorem trace_mul_le_trace_principalProjection_mul {X : Matrix (Fin n) ι ℝ} {c : ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : IsStarProjection Q)
    (hrank : Q.rank ≤ #{i | c ≤ (isHermitian_mul_conjTranspose_self X).eigenvalues i}) :
    (Q * (X * Xᴴ)).trace ≤ (principalProjection X c * (X * Xᴴ)).trace := by
  obtain ⟨W, hW, -, h⟩ := exists_trace_mul_add_le X c hQ hrank
  refine le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun i hi ↦ ?_)) h
  have hi := Finset.mem_filter.1 hi
  exact mul_nonneg (sub_nonneg.2 ((not_le.1 hi.2).le.trans (le_max_left c 0))) (hW.diag_nonneg i)

/-- **The equality case of Ky Fan's inequality** for the principal projection `P` at the threshold
`c`: a star projection `Q` of rank at most the number of eigenvalues of `X Xᴴ` that are at least
`c`, with `tr (P X Xᴴ) ≤ tr (Q X Xᴴ)`, has its range inside that of `P`: `Q P = Q`. -/
theorem mul_principalProjection_eq_of_trace_mul_le {X : Matrix (Fin n) ι ℝ} {c : ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : IsStarProjection Q)
    (hrank : Q.rank ≤ #{i | c ≤ (isHermitian_mul_conjTranspose_self X).eigenvalues i})
    (htr : (principalProjection X c * (X * Xᴴ)).trace ≤ (Q * (X * Xᴴ)).trace) :
    Q * principalProjection X c = Q := by
  set hS := isHermitian_mul_conjTranspose_self X
  obtain ⟨W, hW, hQW, h⟩ := exists_trace_mul_add_le X c hQ hrank
  subst hQW
  have hterm (i : Fin n) (hi : i ∈ ({i | ¬c ≤ hS.eigenvalues i} : Finset (Fin n))) :
      0 ≤ (max c 0 - hS.eigenvalues i) * W i i :=
    mul_nonneg (sub_nonneg.2 ((not_le.1 (Finset.mem_filter.1 hi).2).le.trans (le_max_left c 0)))
      (hW.diag_nonneg i)
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hterm).1
    (le_antisymm (by linarith) (Finset.sum_nonneg hterm))
  -- A star projection with a zero diagonal entry has a zero column there.
  have hcol (i j : Fin n) (hi : ¬c ≤ hS.eigenvalues i) : W j i = 0 := by
    have hii : W i i = 0 := by
      have h := hzero i (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)
      rcases mul_eq_zero.1 h with h | h
      · linarith [not_le.1 hi, le_max_left c 0]
      · exact h
    have hWW : Wᴴ * W = W := by
      rw [← star_eq_conjTranspose, hW.isSelfAdjoint.star_eq, hW.isIdempotentElem.eq]
    have hsq : ∑ k, W k i * W k i = 0 := by
      have h := congrFun (congrFun hWW i) i
      rw [Matrix.mul_apply, hii] at h
      simpa only [conjTranspose_apply, star_trivial] using h
    exact mul_self_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_self_nonneg (W k i)).1 hsq j
        (Finset.mem_univ j))
  have hWD : W * diagonal (fun i ↦ if c ≤ hS.eigenvalues i then 1 else 0) = W := by
    ext j i
    rw [mul_diagonal]
    split_ifs with hi
    · exact mul_one _
    · rw [hcol i j hi, zero_mul]
  rw [principalProjection_eq_conjStarAlgAut, ← map_mul, hWD]

/-- For a star projection `Q`, the squared distance from the data to their projections is
`‖X - Q X‖² = tr (X Xᴴ) - tr (Q X Xᴴ)`: it is the loss of the width-`n` network with encoder `Q`
and decoder `1`. -/
private theorem frobenius_norm_sub_mul_sq {X : Matrix (Fin n) ι ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsStarProjection Q) : ‖X - Q * X‖ ^ 2 = (X * Xᴴ).trace - (Q * (X * Xᴴ)).trace := by
  have h := linearAutoencoderLoss_eq_trace_sub_of_isStarProjection
    (X := X) (q := (Q, (1 : Matrix (Fin n) (Fin n) ℝ))) hQ (by rw [Matrix.one_mul])
  rwa [linearAutoencoderLoss_eq_frobenius_norm_sq, Matrix.one_mul] at h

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
projection `P` at the threshold `c`. -/
theorem trace_sub_trace_principalProjection_mul_le_linearAutoencoderLoss
    {X : Matrix (Fin n) ι ℝ} {c : ℝ}
    (hp : p ≤ #{i | c ≤ (isHermitian_mul_conjTranspose_self X).eigenvalues i})
    (q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ) :
    (X * Xᴴ).trace - (principalProjection X c * (X * Xᴴ)).trace ≤ linearAutoencoderLoss X q := by
  have hrank : (rangeProj q.2).rank ≤
      #{i | c ≤ (isHermitian_mul_conjTranspose_self X).eigenvalues i} :=
    (rank_rangeProj q.2).trans_le ((rank_le_width q.2).trans hp)
  have hKF := trace_mul_le_trace_principalProjection_mul (isStarProjection_rangeProj q.2) hrank
  rw [linearAutoencoderLoss_eq_add_rangeProj,
    frobenius_norm_sub_mul_sq (isStarProjection_rangeProj q.2)]
  nlinarith [sq_nonneg ‖rangeProj q.2 * X - q.2 * q.1 * X‖]

/-- **The global minimizers of the linear autoencoder.** If exactly `p` eigenvalues of `X Xᴴ`,
counted with multiplicity, are at least `c`, then a parameter `(A, B)` of the linear autoencoder of
hidden width `p` is a global minimizer of the square loss exactly when the network sends the data
to their principal projections: `B A X = P X` for the principal projection `P` at the
threshold `c`. -/
theorem isMinOn_linearAutoencoderLoss_iff {X : Matrix (Fin n) ι ℝ} {c : ℝ}
    (hc : #{i | c ≤ (isHermitian_mul_conjTranspose_self X).eigenvalues i} = p)
    {q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ} :
    IsMinOn (linearAutoencoderLoss X) Set.univ q ↔
      q.2 * q.1 * X = principalProjection X c * X := by
  have hP := isStarProjection_principalProjection X c
  have hlow := trace_sub_trace_principalProjection_mul_le_linearAutoencoderLoss hc.ge
  refine ⟨fun hq ↦ ?_, fun h q' _ ↦ ?_⟩
  swap
  · rw [linearAutoencoderLoss_eq_trace_sub_of_isStarProjection hP h]
    exact hlow q'
  -- A parameter realizing `P` attains `tr (X Xᴴ) - tr (P X Xᴴ)`.
  obtain ⟨L, R, hLR⟩ := (rank_le_iff_exists_eq_mul (principalProjection X c) p).1
    (rank_principalProjection X c ▸ hc.le)
  have hPX : ‖X - principalProjection X c * X‖ ^ 2 =
      (X * Xᴴ).trace - (principalProjection X c * (X * Xᴴ)).trace :=
    frobenius_norm_sub_mul_sq hP
  have hmin : linearAutoencoderLoss X q ≤ ‖X - principalProjection X c * X‖ ^ 2 := by
    have h : linearAutoencoderLoss X q ≤ linearAutoencoderLoss X (R, L) := hq (Set.mem_univ _)
    rwa [linearAutoencoderLoss_eq_frobenius_norm_sq (q := (R, L)), ← hLR] at h
  -- Hence both terms of the Pythagoras splitting are extremal.
  set Q := rangeProj q.2
  have hQ : IsStarProjection Q := isStarProjection_rangeProj q.2
  have hrank : Q.rank ≤ #{i | c ≤ (isHermitian_mul_conjTranspose_self X).eigenvalues i} :=
    (rank_rangeProj q.2).trans_le ((rank_le_width q.2).trans hc.ge)
  have hKF := trace_mul_le_trace_principalProjection_mul hQ hrank
  have hsplit := linearAutoencoderLoss_eq_add_rangeProj X q
  rw [frobenius_norm_sub_mul_sq hQ] at hsplit
  have hBA : ‖Q * X - q.2 * q.1 * X‖ ^ 2 = 0 :=
    le_antisymm (by nlinarith [sq_nonneg ‖Q * X - q.2 * q.1 * X‖]) (sq_nonneg _)
  have htr : (principalProjection X c * (X * Xᴴ)).trace ≤ (Q * (X * Xᴴ)).trace := by
    nlinarith [sq_nonneg ‖Q * X - q.2 * q.1 * X‖]
  -- The equality case of Ky Fan's inequality puts the range of `Q` inside that of `P`, and then
  -- Pythagoras for `P` gives `Q X = P X`.
  have hQP := mul_principalProjection_eq_of_trace_mul_le hQ hrank htr
  have hPQ : principalProjection X c * Q = Q := by
    have h := congrArg star hQP
    rwa [star_mul, hP.isSelfAdjoint.star_eq, hQ.isSelfAdjoint.star_eq] at h
  have hpy := hP.frobenius_norm_sq_eq_add (X - Q * X)
  rw [Matrix.mul_sub, ← Matrix.mul_assoc, hPQ, sub_sub_sub_cancel_right,
    frobenius_norm_sub_mul_sq hQ, hPX] at hpy
  have hPQX : ‖principalProjection X c * X - Q * X‖ ^ 2 = 0 := by linarith
  rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hBA hPQX
  rw [← hBA, hPQX]

/-- If moreover `X` has rank `n`, so that `X Xᴴ` is invertible, a parameter `(A, B)` is a global
minimizer exactly when `B A = P` for the principal projection `P` at the threshold `c`. -/
theorem isMinOn_linearAutoencoderLoss_iff_of_rank_eq {X : Matrix (Fin n) ι ℝ} {c : ℝ}
    (hc : #{i | c ≤ (isHermitian_mul_conjTranspose_self X).eigenvalues i} = p) (hX : X.rank = n)
    {q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ} :
    IsMinOn (linearAutoencoderLoss X) Set.univ q ↔ q.2 * q.1 = principalProjection X c := by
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
    rw [h, rank_principalProjection, hc, min_eq_left hpn])
  rw [isMinOn_linearAutoencoderLoss_iff_of_rank_eq hc hX, ← h, ← identifiableAt_iff.1 hid q',
    linearAutoencoder_apply, linearAutoencoder_apply]
  exact mulVec_injective.eq_iff.symm

end TauCeti.Neuromanifold
