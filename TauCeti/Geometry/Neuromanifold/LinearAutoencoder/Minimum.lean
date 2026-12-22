/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import TauCeti.Analysis.Matrix.EckartYoung
public import TauCeti.Geometry.Neuromanifold.LinearAutoencoder.CriticalPoint
public import TauCeti.Geometry.Neuromanifold.LinearAutoencoder.Fiber
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Trace.Basic
import TauCeti.LinearAlgebra.Matrix.StarProjection.Basic
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# The global minimum of the square loss of a linear autoencoder

Let `X` be a real `n × m` data matrix whose columns are the samples, and let `Σ = X Xᴴ` be its
second-moment matrix, with eigenvalues `λ₁ ≥ ⋯ ≥ λₙ ≥ 0`. The least value of the square loss
`linearAutoencoderLoss X` of the linear autoencoder of hidden width `p` is the Eckart–Young value
`λ_{p+1} + ⋯ + λₙ` (`TauCeti.Neuromanifold.isLeast_linearAutoencoderLoss`): the product `B A X`
has rank at most `p`, so the Eckart–Young–Mirsky theorem bounds `‖X - B A X‖²` below by the tail
of the squared singular values of `X`, which are the eigenvalues of `Σ`; the bound is attained
by the projection onto `p` leading left singular vectors.

The principal projection `principalProjection X c` is the orthogonal projection onto the sum of
the eigenspaces of `Σ` for the eigenvalues at least `c`. If exactly `p` eigenvalues, counted with
multiplicity, are at least `c` (a spectral gap `λ_p ≥ c > λ_{p+1}`), the global minimizers are
exactly the parameters `(A, B)` with `B A X = P X` for this projection `P`
(`TauCeti.Neuromanifold.isMinOn_linearAutoencoderLoss_iff`). Neither `p ≤ n` nor invertibility of
`Σ` is assumed.

For the converse direction, a minimizer is a critical point, so the network sends the data to
`Q X` for an orthogonal projection `Q` of rank at most `p`, and the loss is `tr Σ - tr (Q Σ)`.
Writing `wᵢ ∈ [0, 1]` for the diagonal of `Q` in an eigenbasis of `Σ`, the termwise inequality
`(λᵢ - c) (wᵢ - [λᵢ ≥ c]) ≤ 0`, together with `tr Q ≤ p` and `c > 0`, shows
`tr (Q Σ) ≤ tr (P Σ)`, and equality forces the diagonal of `Q` to be that of `P`, hence `Q = P`
(`TauCeti.Neuromanifold.eq_principalProjection_of_trace_mul_le`).

## Main definitions

* `TauCeti.Neuromanifold.principalProjection X c`: the sum of `v vᵀ` over the vectors `v` of the
  orthonormal eigenbasis of `X Xᴴ` with eigenvalue at least `c`.

## Main statements

* `TauCeti.Neuromanifold.isLeast_linearAutoencoderLoss`: the least value of the loss is the sum
  of the eigenvalues `λ_{p+1}, …, λₙ` of `X Xᴴ`.
* `TauCeti.Neuromanifold.isMinOn_linearAutoencoderLoss_iff_eq`: a parameter is a global minimizer
  exactly when its loss is this least value.
* `TauCeti.Neuromanifold.principalProjection_eq_cfc`: the principal projection is the spectral
  projector `cfc 1_{[c, ∞)} (X Xᴴ)`.
* `TauCeti.Neuromanifold.isStarProjection_principalProjection`,
  `TauCeti.Neuromanifold.trace_principalProjection`,
  `TauCeti.Neuromanifold.trace_principalProjection_mul`: the principal projection is an orthogonal
  projection whose trace is the number of eigenvalues at least `c`, and `tr (P X Xᴴ)` is their
  sum.
* `TauCeti.Neuromanifold.eq_principalProjection_of_trace_mul_le`: for `c > 0`, an orthogonal
  projection of trace at most the number of eigenvalues at least `c` that captures at least as
  much of `tr (X Xᴴ)` as the principal projection is the principal projection.
* `TauCeti.Neuromanifold.isMinOn_linearAutoencoderLoss_iff`: under a spectral gap, the global
  minimizers are the parameters with `B A X = principalProjection X c * X`.
* `TauCeti.Neuromanifold.isMinOn_linearAutoencoderLoss_iff_of_rank_eq`: for data of rank `n`, the
  condition reads `B A = principalProjection X c`.
* `TauCeti.Neuromanifold.isMinOn_linearAutoencoderLoss_iff_glSetoid`: for data of rank `n`, the
  global minimizers form a single `GL_p`-orbit.

## References

* Yi Zhou and Yingbin Liang, *Critical points of neural networks: analytical forms and landscape
  properties*, arXiv:1710.11205v1 (2017), Proposition 2.
-/

public section

open Matrix Finset
open scoped Matrix.Norms.Frobenius

namespace TauCeti.Neuromanifold

variable {n p : ℕ} {ι : Type*} [Fintype ι]

/-- **The least value of the square loss** of the linear autoencoder of hidden width `p` is the
sum `λ_{p+1} + ⋯ + λₙ` of the eigenvalues of `X Xᴴ` beyond the `p` largest: `0` when `p ≥ n`, and
`tr (X Xᴴ)` when `p = 0`. -/
theorem isLeast_linearAutoencoderLoss (X : Matrix (Fin n) ι ℝ) :
    IsLeast (Set.range (linearAutoencoderLoss (p := p) X))
      (∑ j : Fin (Fintype.card (Fin n)) with p ≤ j.val,
        (isHermitian_mul_conjTranspose_self X).eigenvalues₀ j) := by
  classical
  rw [← tailSq_eq_sum_eigenvalues₀]
  refine ⟨?_, ?_⟩
  · rcases le_or_gt p n with hp | hp
    · -- project onto `p` leading left singular vectors of `X`
      obtain ⟨Q, -, hQ, -⟩ := exists_columns_leftSingularVector X (N := p) (by simpa using hp)
      refine ⟨(Qᴴ, Q), ?_⟩
      rw [linearAutoencoderLoss_eq_frobenius_norm_sq]
      dsimp only
      rw [hQ, frobenius_norm_sub_truncSVD_sq]
    · -- a width of at least `n` realizes the identity
      obtain ⟨B, A, hBA⟩ := (rank_le_iff_exists_eq_mul (1 : Matrix (Fin n) (Fin n) ℝ) p).1
        ((rank_le_card_width 1).trans (by simpa using hp.le))
      refine ⟨(A, B), ?_⟩
      rw [tailSq_eq_zero_of_rank_le X ((rank_le_card_height X).trans (by simpa using hp.le)),
        linearAutoencoderLoss_eq_zero_iff]
      dsimp only
      rw [← hBA, Matrix.one_mul]
  · rintro _ ⟨q, rfl⟩
    rw [linearAutoencoderLoss_eq_frobenius_norm_sq]
    exact (isLeast_rankApproximation_frobenius_sq X p).2
      ⟨_, (rank_mul_le_left _ _).trans ((rank_mul_le_left _ _).trans (rank_le_width _)), rfl⟩

/-- A parameter is a global minimizer of the loss exactly when its loss is the least value
`λ_{p+1} + ⋯ + λₙ`. -/
theorem isMinOn_linearAutoencoderLoss_iff_eq {X : Matrix (Fin n) ι ℝ}
    {q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ} :
    IsMinOn (linearAutoencoderLoss X) Set.univ q ↔
      linearAutoencoderLoss X q = ∑ j : Fin (Fintype.card (Fin n)) with p ≤ j.val,
        (isHermitian_mul_conjTranspose_self X).eigenvalues₀ j := by
  have h := isLeast_linearAutoencoderLoss (p := p) X
  rw [isMinOn_univ_iff]
  refine ⟨fun hq ↦ le_antisymm ?_ (h.2 ⟨q, rfl⟩), fun hq q' ↦ hq ▸ h.2 ⟨q', rfl⟩⟩
  obtain ⟨q₀, hq₀⟩ := h.1
  exact hq₀ ▸ hq q₀

/-- The **principal projection** of the data `X` at the threshold `c`: the sum of `v vᵀ` over
the vectors `v` of Mathlib's orthonormal eigenbasis of `X Xᴴ` whose eigenvalue is at least `c`.
It is the orthogonal projection onto the sum of the eigenspaces of `X Xᴴ` for the eigenvalues at
least `c`. -/
noncomputable def principalProjection (X : Matrix (Fin n) ι ℝ) (c : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ i with c ≤ (isHermitian_mul_conjTranspose_self X).eigenvalues i,
    vecMulVec ⇑((isHermitian_mul_conjTranspose_self X).eigenvectorBasis i)
      ⇑((isHermitian_mul_conjTranspose_self X).eigenvectorBasis i)

theorem principalProjection_def (X : Matrix (Fin n) ι ℝ) (c : ℝ) :
    principalProjection X c =
      ∑ i with c ≤ (isHermitian_mul_conjTranspose_self X).eigenvalues i,
        vecMulVec ⇑((isHermitian_mul_conjTranspose_self X).eigenvectorBasis i)
          ⇑((isHermitian_mul_conjTranspose_self X).eigenvectorBasis i) := (rfl)

/-- The principal projection is the spectral projector `cfc 1_{[c, ∞)} (X Xᴴ)` of the continuous
functional calculus: the indicator of `[c, ∞)` applied to `X Xᴴ`. -/
theorem principalProjection_eq_cfc (X : Matrix (Fin n) ι ℝ) (c : ℝ) :
    principalProjection X c = cfc ((Set.Ici c).indicator (1 : ℝ → ℝ)) (X * Xᴴ) := by
  ext a b
  rw [(isHermitian_mul_conjTranspose_self X).cfc_apply, principalProjection_def, Matrix.sum_apply,
    Finset.sum_filter]
  simp [vecMulVec_apply, IsHermitian.eigenvectorUnitary_apply, Set.indicator_apply]

/-- The principal projection in the eigenbasis of `X Xᴴ`: with `U` the orthogonal matrix of
eigenvectors, it is `U D Uᵀ` for the diagonal matrix `D` with entry `1` at the eigenvalues at
least `c` and `0` at the others. -/
theorem principalProjection_eq_mul_diagonal_mul (X : Matrix (Fin n) ι ℝ) (c : ℝ) :
    principalProjection X c =
      ((isHermitian_mul_conjTranspose_self X).eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        diagonal (fun i ↦ if c ≤ (isHermitian_mul_conjTranspose_self X).eigenvalues i then 1
          else 0) *
        star ((isHermitian_mul_conjTranspose_self X).eigenvectorUnitary :
          Matrix (Fin n) (Fin n) ℝ) := by
  rw [principalProjection_eq_cfc, (isHermitian_mul_conjTranspose_self X).cfc_eq, IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply]
  congr 3

/-- In the eigenbasis of `X Xᴴ`, the principal projection is the diagonal matrix with entry `1`
at the eigenvalues at least `c` and `0` at the others. -/
private theorem star_mul_principalProjection_mul (X : Matrix (Fin n) ι ℝ) (c : ℝ) :
    star ((isHermitian_mul_conjTranspose_self X).eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        principalProjection X c *
        ((isHermitian_mul_conjTranspose_self X).eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) =
      diagonal (fun i ↦ if c ≤ (isHermitian_mul_conjTranspose_self X).eigenvalues i then 1
        else 0) := by
  rw [principalProjection_eq_mul_diagonal_mul]
  simp only [← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul]
  rw [Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.mul_one]

/-- The principal projection is an orthogonal projection. -/
theorem isStarProjection_principalProjection (X : Matrix (Fin n) ι ℝ) (c : ℝ) :
    IsStarProjection (principalProjection X c) :=
  principalProjection_eq_cfc X c ▸ isStarProjection_cfc_indicator _ _

/-- The trace of the principal projection (its rank, as for every idempotent matrix) is the number
of eigenvalues of `X Xᴴ`, counted with multiplicity, that are at least `c`. -/
theorem trace_principalProjection (X : Matrix (Fin n) ι ℝ) (c : ℝ) :
    (principalProjection X c).trace =
      #{i | c ≤ (isHermitian_mul_conjTranspose_self X).eigenvalues i} := by
  rw [principalProjection_eq_cfc, (isHermitian_mul_conjTranspose_self X).trace_cfc,
    ← Finset.sum_boole]
  simp [Set.indicator_apply]

/-- The principal projection captures the part `tr (P X Xᴴ)` of `tr (X Xᴴ)` given by the sum of
the eigenvalues of `X Xᴴ` that are at least `c`. -/
theorem trace_principalProjection_mul (X : Matrix (Fin n) ι ℝ) (c : ℝ) :
    (principalProjection X c * (X * Xᴴ)).trace =
      ∑ i with c ≤ (isHermitian_mul_conjTranspose_self X).eigenvalues i,
        (isHermitian_mul_conjTranspose_self X).eigenvalues i := by
  rw [principalProjection_eq_cfc, ← cfc_mul_id _ _ ((X * Xᴴ).finite_real_spectrum.continuousOn _)
    (isHermitian_mul_conjTranspose_self X).isSelfAdjoint,
    (isHermitian_mul_conjTranspose_self X).trace_cfc, Finset.sum_filter]
  simp [Set.indicator_apply]

/-- If every eigenvalue of `X Xᴴ` is at least `c`, the principal projection is the identity. -/
theorem principalProjection_eq_one {X : Matrix (Fin n) ι ℝ} {c : ℝ}
    (h : ∀ i, c ≤ (isHermitian_mul_conjTranspose_self X).eigenvalues i) :
    principalProjection X c = 1 := by
  rw [principalProjection_eq_mul_diagonal_mul]
  simp only [h, ite_true, diagonal_one, Matrix.mul_one]
  exact Unitary.coe_mul_star_self _

/-- The weights `wᵢ = W i i ∈ [0, 1]` of a real matrix projection `W`, compared with the indicator
`dᵢ` of `c ≤ λᵢ` for some `c > 0`: if `∑ wᵢ ≤ ∑ dᵢ` and `∑ λᵢ dᵢ ≤ ∑ λᵢ wᵢ`, then `W` is the
diagonal matrix of the `dᵢ`. Each term `(λᵢ - c) (dᵢ - wᵢ)` is nonnegative, while their sum is
`(∑ λᵢ dᵢ - ∑ λᵢ wᵢ) - c (∑ dᵢ - ∑ wᵢ) ≤ 0`. -/
private theorem eq_diagonal_of_sum_diag_le {m : Type*} [Fintype m] [DecidableEq m]
    {W : Matrix m m ℝ} (hW : IsStarProjection W) {lam : m → ℝ} {c : ℝ} (hc : 0 < c)
    (htr : ∑ i, W i i ≤ ∑ i, if c ≤ lam i then 1 else 0)
    (hle : ∑ i, lam i * (if c ≤ lam i then 1 else 0) ≤ ∑ i, lam i * W i i) :
    W = diagonal fun i ↦ if c ≤ lam i then 1 else 0 := by
  set d : m → ℝ := fun i ↦ if c ≤ lam i then 1 else 0
  have hterm (i : m) : 0 ≤ (lam i - c) * (d i - W i i) := by
    by_cases h : c ≤ lam i
    · simpa [d, h] using mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 (hW.diag_le_one i))
    · simpa [d, h] using
        mul_nonneg_of_nonpos_of_nonpos (by linarith) (neg_nonpos.2 (hW.diag_nonneg i))
  have hsum : ∑ i, (lam i - c) * (d i - W i i) =
      (∑ i, lam i * d i - ∑ i, lam i * W i i) - c * (∑ i, d i - ∑ i, W i i) := by
    simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hnn := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hterm i
  -- the total weight is `∑ dᵢ`, and every term vanishes
  have hB : ∑ i, W i i = ∑ i, d i := by
    have hcB : c * (∑ i, d i - ∑ i, W i i) = 0 :=
      le_antisymm (by linarith) (mul_nonneg hc.le (sub_nonneg.2 htr))
    linarith [(mul_eq_zero.1 hcB).resolve_left hc.ne']
  have hti := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hterm i).1
    (le_antisymm (by rw [hsum, hB, sub_self, mul_zero, sub_zero]; linarith) hnn)
  -- below the threshold the weights vanish, so all of them are at most `dᵢ`
  have hdW (i : m) : 0 ≤ d i - W i i := by
    by_cases h : c ≤ lam i
    · simpa [d, h] using hW.diag_le_one i
    · rcases mul_eq_zero.1 (hti i (Finset.mem_univ i)) with h0 | h0
      · exact absurd (sub_eq_zero.1 h0 ▸ le_rfl) h
      · exact h0.ge
  have hdiag (i : m) : W i i = d i := by
    have h0 : ∑ i, (d i - W i i) = 0 := by rw [Finset.sum_sub_distrib, hB, sub_self]
    linarith [(Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hdW i).1 h0 i (Finset.mem_univ i)]
  rw [hW.eq_diagonal_diag fun i ↦ by rw [hdiag i]; by_cases h : c ≤ lam i <;> simp [d, h]]
  exact congrArg diagonal (funext hdiag)

/-- **Uniqueness of the principal projection under a gap.** For `c > 0`, an orthogonal projection
`Q` whose trace is at most the number of eigenvalues of `X Xᴴ` that are at least `c`, and which
captures at least as much of `tr (X Xᴴ)` as the principal projection, `tr (P X Xᴴ) ≤ tr (Q X Xᴴ)`,
is the principal projection. -/
theorem eq_principalProjection_of_trace_mul_le {X : Matrix (Fin n) ι ℝ} {c : ℝ} (hc : 0 < c)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : IsStarProjection Q)
    (htr : Q.trace ≤ #{i | c ≤ (isHermitian_mul_conjTranspose_self X).eigenvalues i})
    (hle : (principalProjection X c * (X * Xᴴ)).trace ≤ (Q * (X * Xᴴ)).trace) :
    Q = principalProjection X c := by
  set hS := isHermitian_mul_conjTranspose_self X
  set U : Matrix (Fin n) (Fin n) ℝ := (hS.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  -- `W` is `Q` in the eigenbasis of `X Xᴴ`
  set W := star U * Q * U with hW
  have hUU : U * star U = 1 := Unitary.mul_star_self_of_mem hS.eigenvectorUnitary.property
  have hWp : IsStarProjection W := by
    simpa only [Unitary.conjStarAlgAut_star_apply] using
      hQ.map (Unitary.conjStarAlgAut ℝ _ (star hS.eigenvectorUnitary))
  have hQW : Q = U * W * star U := by
    rw [hW, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUU, Matrix.one_mul, Matrix.mul_assoc, hUU,
      Matrix.mul_one]
  have htrQ : Q.trace = ∑ i, W i i := (trace_mul_mul_of_mul_eq_one hUU Q).symm
  rw [hS.trace_mul_eq_sum_eigenvalues_mul, star_mul_principalProjection_mul,
    hS.trace_mul_eq_sum_eigenvalues_mul] at hle
  simp only [diagonal_apply_eq, RCLike.ofReal_real_eq_id, id_eq] at hle
  rw [htrQ, ← Finset.sum_boole] at htr
  rw [hQW, eq_diagonal_of_sum_diag_le hWp hc htr hle, principalProjection_eq_mul_diagonal_mul]

/-- If exactly `p` eigenvalues of `X Xᴴ` are at least `c`, the least value of the loss is
`tr (X Xᴴ) - tr (P X Xᴴ)` for the principal projection `P`. -/
private theorem sum_eigenvalues₀_eq_trace_sub {X : Matrix (Fin n) ι ℝ} {c : ℝ}
    (hc : #{i | c ≤ (isHermitian_mul_conjTranspose_self X).eigenvalues i} = p) :
    ∑ j : Fin (Fintype.card (Fin n)) with p ≤ j.val,
        (isHermitian_mul_conjTranspose_self X).eigenvalues₀ j =
      (X * Xᴴ).trace - (principalProjection X c * (X * Xᴴ)).trace := by
  set hS := isHermitian_mul_conjTranspose_self X
  have hc₀ : #{j | c ≤ hS.eigenvalues₀ j} = p := by
    rw [← hc, Finset.card_filter, Finset.card_filter]
    exact (hS.sum_comp_eigenvalues fun x ↦ if c ≤ x then 1 else 0).symm
  have hthr (j : Fin (Fintype.card (Fin n))) : c ≤ hS.eigenvalues₀ j ↔ j.val < p := by
    rw [← Tuple.lt_card_ge_iff_apply_ge_of_antitone hS.eigenvalues₀_antitone, hc₀]
  rw [trace_principalProjection_mul, hS.trace_eq_sum_eigenvalues, Finset.sum_filter,
    Finset.sum_filter]
  simp only [RCLike.ofReal_real_eq_id, id_eq, ← Finset.sum_sub_distrib]
  rw [hS.sum_comp_eigenvalues fun x ↦ x - if c ≤ x then x else 0]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : p ≤ j.val
  · have hj' : ¬c ≤ hS.eigenvalues₀ j := by rw [hthr]; omega
    simp only [hj, hj', ite_true, ite_false, sub_zero]
  · have hj' : c ≤ hS.eigenvalues₀ j := by rw [hthr]; omega
    simp only [hj, hj', ite_true, ite_false, sub_self]

/-- **The global minimizers under a spectral gap.** If exactly `p` eigenvalues of `X Xᴴ`, counted
with multiplicity, are at least `c` (that is, `λ_p ≥ c > λ_{p+1}`), the parameter `(A, B)` is a
global minimizer of the loss exactly when the network sends the data to their orthogonal
projection onto the principal subspace: `B A X = principalProjection X c * X`. -/
theorem isMinOn_linearAutoencoderLoss_iff {X : Matrix (Fin n) ι ℝ} {c : ℝ}
    (hc : #{i | c ≤ (isHermitian_mul_conjTranspose_self X).eigenvalues i} = p)
    {q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ} :
    IsMinOn (linearAutoencoderLoss X) Set.univ q ↔
      q.2 * q.1 * X = principalProjection X c * X := by
  refine ⟨fun hmin ↦ ?_, fun hq ↦ ?_⟩
  · have hq := isMinOn_linearAutoencoderLoss_iff_eq.1 hmin
    rw [sum_eigenvalues₀_eq_trace_sub hc] at hq
    rcases le_or_gt c 0 with hc0 | hc0
    · -- every eigenvalue is at least `0 ≥ c`, so `P = 1` and the least value is `0`
      have hP := principalProjection_eq_one fun i ↦
        hc0.trans ((posSemidef_self_mul_conjTranspose X).eigenvalues_nonneg i)
      rw [hP, Matrix.one_mul, sub_self, linearAutoencoderLoss_eq_zero_iff] at hq
      rwa [hP, Matrix.one_mul]
    · -- a minimizer is critical: `B A X = Q X` for a projection `Q` of rank at most `p`
      obtain ⟨Q, hQ, -, -, hrank, hX, hloss⟩ :=
        (hmin.isLocalMin Filter.univ_mem).isLinearAutoencoderCriticalPoint.exists_isStarProjection
      have htr : Q.trace ≤ #{i | c ≤ (isHermitian_mul_conjTranspose_self X).eigenvalues i} := by
        rw [hQ.isIdempotentElem.trace_eq_rank, hrank, hc]
        exact_mod_cast rank_le_width q.2
      rw [hX, eq_principalProjection_of_trace_mul_le hc0 hQ htr (by linarith)]
  · rw [isMinOn_linearAutoencoderLoss_iff_eq, sum_eigenvalues₀_eq_trace_sub hc]
    exact linearAutoencoderLoss_eq_trace_sub_of_isStarProjection
      (isStarProjection_principalProjection X c) hq

/-- **The global minimizers for data of full rank.** If the data `X` have rank `n` (so `X Xᴴ` is
invertible) and exactly `p` eigenvalues of `X Xᴴ` are at least `c`, the parameter `(A, B)` is a
global minimizer of the loss exactly when `B A` is the principal projection. -/
theorem isMinOn_linearAutoencoderLoss_iff_of_rank_eq {X : Matrix (Fin n) ι ℝ} (hX : X.rank = n)
    {c : ℝ} (hc : #{i | c ≤ (isHermitian_mul_conjTranspose_self X).eigenvalues i} = p)
    {q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ} :
    IsMinOn (linearAutoencoderLoss X) Set.univ q ↔ q.2 * q.1 = principalProjection X c := by
  rw [isMinOn_linearAutoencoderLoss_iff hc]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hinj := (rank_eq_card_iff_vecMul_injective X).1 (by simpa using hX)
  ext i j
  refine congrFun (hinj (funext fun k ↦ ?_)) j
  simpa only [← mul_apply_eq_vecMul] using congrFun (congrFun h i) k

/-- **The global minimizers for data of full rank form a single `GL_p`-orbit.** If the data `X`
have rank `n` and exactly `p` eigenvalues of `X Xᴴ` are at least `c`, then, given one global
minimizer `q₀`, a parameter is a global minimizer exactly when it is in the `GL_p`-orbit of
`q₀`. -/
theorem isMinOn_linearAutoencoderLoss_iff_glSetoid {X : Matrix (Fin n) ι ℝ} (hX : X.rank = n)
    {c : ℝ} (hc : #{i | c ≤ (isHermitian_mul_conjTranspose_self X).eigenvalues i} = p)
    {q₀ q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ}
    (hq₀ : IsMinOn (linearAutoencoderLoss X) Set.univ q₀) :
    IsMinOn (linearAutoencoderLoss X) Set.univ q ↔ glSetoid ℝ n p q q₀ := by
  have hP := (isMinOn_linearAutoencoderLoss_iff_of_rank_eq hX hc).1 hq₀
  -- `B₀ A₀ = P` has rank `p = min p n`, so the fibre through `q₀` is its orbit
  have hrank : (q₀.2 * q₀.1).rank = min p n := by
    rw [hP, (isStarProjection_principalProjection X c).isIdempotentElem.rank_eq_of_trace_eq
      (by rw [trace_principalProjection, hc]), min_eq_left]
    exact hc ▸ (Finset.card_filter_le _ _).trans_eq (by simp)
  rw [isMinOn_linearAutoencoderLoss_iff_of_rank_eq hX hc, ← hP,
    ← identifiableAt_iff.1 ((identifiableAt_glSetoid_iff q₀).2 hrank) q,
    linearAutoencoder_apply, linearAutoencoder_apply, mulVec_injective.eq_iff]

end TauCeti.Neuromanifold
