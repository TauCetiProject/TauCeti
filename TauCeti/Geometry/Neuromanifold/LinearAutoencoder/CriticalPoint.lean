/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.Matrix.EuclideanLin.Projection
public import TauCeti.Geometry.Neuromanifold.LinearAutoencoder.Loss
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Algebra.Star.Projection.Commute
import TauCeti.Analysis.Matrix.Eigenvalues.CommutingProjection
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Critical points of the square loss of a linear autoencoder

Let `X` be a real `n × m` data matrix whose columns are the samples, and let `Σ = X Xᴴ` be its
second-moment matrix. The square loss `linearAutoencoderLoss X q` of the linear autoencoder
`q = (A, B)` is the squared Frobenius norm of `X - B A X`. A critical point is a parameter at
which the derivative of the loss vanishes along every line `s ↦ q + s • d`
(`IsLinearAutoencoderCriticalPoint`).

At a critical point the orthogonal projection `P = rangeProj B` onto the column space of `B`
commutes with `Σ`, the network sends the data to their projections `P X`, and the loss is
`tr Σ - tr (P Σ)`. Conversely, every orthogonal projection of rank at most `p` that commutes with
`Σ` is the product `B A` at a critical point.

Since `P` commutes with `Σ`, its range is spanned by eigenvectors of `Σ`, and `tr (P Σ)` is the
sum of `rank B ≤ p` of the eigenvalues `λ_i` of `Σ`, counted with multiplicity. So the critical
values of the loss are exactly the sums `∑ i ∉ s, λ_i` over the sets `s` of at most `p` indices:
the residual squared Frobenius norm `‖X - P X‖²` of the data after projecting onto a subspace
spanned by at most `p` eigenvectors.

## Main definitions

* `TauCeti.Neuromanifold.IsLinearAutoencoderCriticalPoint X q`: every directional derivative
  of the loss at `q` vanishes.

## Main statements

* `TauCeti.Neuromanifold.hasFDerivAt_linearAutoencoderLoss`,
  `TauCeti.Neuromanifold.fderiv_linearAutoencoderLoss_apply`: under the Frobenius norm, the loss
  has a Fréchet derivative that sends `d = (dA, dB)` to `-2 tr ((dB A + B dA) X (X - B A X)ᴴ)`.
* `TauCeti.Neuromanifold.hasDerivAt_linearAutoencoderLoss_add_smul`: the derivative of the loss
  along the line `s ↦ q + s • d` at `s = 0`.
* `TauCeti.Neuromanifold.isLinearAutoencoderCriticalPoint_iff`: `(A, B)` is critical exactly when
  `Bᴴ (X - B A X) Xᴴ = 0` and `(X - B A X) Xᴴ Aᴴ = 0`.
* `TauCeti.Neuromanifold.isLinearAutoencoderCriticalPoint_iff_fderiv_eq_zero`,
  `TauCeti.Neuromanifold.isLinearAutoencoderCriticalPoint_iff_hasFDerivAt`: `q` is critical
  exactly when the Fréchet derivative of the loss at `q` is `0`.
* `TauCeti.Neuromanifold.IsLinearAutoencoderCriticalPoint.mul_mul_eq_rangeProj_mul`,
  `TauCeti.Neuromanifold.IsLinearAutoencoderCriticalPoint.rangeProj_mul_comm`,
  `TauCeti.Neuromanifold.IsLinearAutoencoderCriticalPoint.linearAutoencoderLoss_eq`: at a
  critical point, `B A X = P X`, `P Σ = Σ P` and the loss is `tr Σ - tr (P Σ)` for
  `P = rangeProj B`.
* `TauCeti.Neuromanifold.IsLinearAutoencoderCriticalPoint.exists_isStarProjection`: the
  description of the critical points by a projection that commutes with `Σ`.
* `TauCeti.Neuromanifold.exists_isLinearAutoencoderCriticalPoint_of_isStarProjection`: the
  converse.
* `IsLinearAutoencoderCriticalPoint.exists_linearAutoencoderLoss_eq_sum_eigenvalues`,
  `exists_isLinearAutoencoderCriticalPoint_linearAutoencoderLoss_eq_sum_eigenvalues` and
  `image_linearAutoencoderLoss_setOf_isLinearAutoencoderCriticalPoint`, in the namespace
  `TauCeti.Neuromanifold`: the critical values are the sums `∑ i ∉ s, λ_i` of the eigenvalues of
  `Σ` over the complements of the sets `s` of at most `p` indices.

## References

* Yi Zhou and Yingbin Liang, *Critical points of neural networks: analytical forms and landscape
  properties*, arXiv:1710.11205v1 (2017), Theorem 1 and Proposition 1.
-/

public section

namespace TauCeti.Neuromanifold

open Matrix
open scoped Matrix.Norms.Frobenius

variable {n p : ℕ} {ι : Type*} [Fintype ι]

/-- The loss is differentiable at `q`, and its Fréchet derivative is given by the trace
formula. -/
private theorem differentiableAt_linearAutoencoderLoss_and_fderiv (X : Matrix (Fin n) ι ℝ)
    (q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ) :
    DifferentiableAt ℝ (linearAutoencoderLoss X) q ∧
      ∀ d, fderiv ℝ (linearAutoencoderLoss X) q d =
        -2 * ((d.2 * q.1 + q.2 * d.1) * X * (X - q.2 * q.1 * X)ᴴ).trace := by
  have hBA := (frobeniusMulCLM ℝ (R := ℝ) (l := Fin n) (m := Fin p) (n := Fin n)
    ).hasFDerivAt_of_bilinear (hasFDerivAt_snd (p := q)) (hasFDerivAt_fst (p := q))
  have hmul (y : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ) :
      frobeniusMulRightCLM ℝ X (frobeniusMulCLM ℝ y.2 y.1) = y.2 * y.1 * X := by
    rw [frobeniusMulCLM_apply, frobeniusMulRightCLM_apply]
  have h := ((((frobeniusMulRightCLM ℝ X).hasFDerivAt.comp q hBA).const_sub X).norm_sq
    ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y =>
      (linearAutoencoderLoss_eq_frobenius_norm_sq X y).trans
        (congrArg (fun M => ‖X - M‖ ^ 2) (hmul y).symm))
  refine ⟨h.differentiableAt, fun d => (DFunLike.congr_fun h.fderiv d).trans ?_⟩
  -- The derivative is `2 ⟪R, -(B dA + dB A) X⟫` with `R = X - B A X`. The normed instances in
  -- the derivative term block `frobeniusMulCLM_apply`, so `change` restates the term first.
  change (2 : ℕ) • inner ℝ (X - frobeniusMulRightCLM ℝ X (frobeniusMulCLM ℝ q.2 q.1))
    (-frobeniusMulRightCLM ℝ X (frobeniusMulCLM ℝ q.2 d.1 + frobeniusMulCLM ℝ d.2 q.1)) = _
  simp only [frobeniusMulCLM_apply, frobeniusMulRightCLM_apply]
  rw [inner_neg_right, frobenius_inner_eq_trace_conjTranspose_mul, trace_mul_comm,
    add_comm (q.2 * d.1), nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- Under the Frobenius norm, the loss has a Fréchet derivative at every `q`; its value is
`fderiv_linearAutoencoderLoss_apply`. -/
theorem hasFDerivAt_linearAutoencoderLoss (X : Matrix (Fin n) ι ℝ)
    (q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ) :
    HasFDerivAt (linearAutoencoderLoss X) (fderiv ℝ (linearAutoencoderLoss X) q) q :=
  (differentiableAt_linearAutoencoderLoss_and_fderiv X q).1.hasFDerivAt

/-- Under the Frobenius norm, the Fréchet derivative of the loss at `q = (A, B)` sends
`d = (dA, dB)` to `-2 tr ((dB A + B dA) X (X - B A X)ᴴ)`. -/
theorem fderiv_linearAutoencoderLoss_apply (X : Matrix (Fin n) ι ℝ)
    (q d : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ) :
    fderiv ℝ (linearAutoencoderLoss X) q d =
      -2 * ((d.2 * q.1 + q.2 * d.1) * X * (X - q.2 * q.1 * X)ᴴ).trace :=
  (differentiableAt_linearAutoencoderLoss_and_fderiv X q).2 d

/-- The derivative of the loss along the line `s ↦ q + s • d` at `s = 0`: with `q = (A, B)` and
`d = (dA, dB)` it is `-2 tr ((dB A + B dA) X (X - B A X)ᴴ)`. -/
theorem hasDerivAt_linearAutoencoderLoss_add_smul (X : Matrix (Fin n) ι ℝ)
    (q d : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ) :
    HasDerivAt (fun s : ℝ => linearAutoencoderLoss X (q + s • d))
      (-2 * ((d.2 * q.1 + q.2 * d.1) * X * (X - q.2 * q.1 * X)ᴴ).trace) 0 :=
  ((hasFDerivAt_linearAutoencoderLoss X q).comp_hasDerivAt_of_eq 0
    (((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add q) (by rw [zero_smul, add_zero])).congr_deriv
    ((congrArg _ (one_smul ℝ d)).trans (fderiv_linearAutoencoderLoss_apply X q d))

/-- A critical point of the loss of the linear autoencoder on the data `X`: along every line
`s ↦ q + s • d` through `q` the derivative of the loss at `s = 0` is `0`. -/
def IsLinearAutoencoderCriticalPoint (X : Matrix (Fin n) ι ℝ)
    (q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ) : Prop :=
  ∀ d : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ,
    HasDerivAt (fun s : ℝ => linearAutoencoderLoss X (q + s • d)) 0 0

/-- A critical point is a parameter at which every directional derivative of the loss is `0`. -/
theorem isLinearAutoencoderCriticalPoint_def {X : Matrix (Fin n) ι ℝ}
    {q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ} :
    IsLinearAutoencoderCriticalPoint X q ↔
      ∀ d : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ,
        HasDerivAt (fun s : ℝ => linearAutoencoderLoss X (q + s • d)) 0 0 := Iff.rfl

/-- A real matrix `M` with `-2 tr (M Mᴴ) = 0` is `0`. -/
private theorem eq_zero_of_neg_two_mul_trace_eq_zero {a b : Type*} [Fintype a] [Fintype b]
    {M : Matrix a b ℝ} (h : -2 * (M * Mᴴ).trace = 0) : M = 0 := by
  rwa [mul_eq_zero, or_iff_right (by norm_num), trace_mul_conjTranspose_self_eq_zero_iff] at h

/-- `(A, B)` is a critical point of the loss exactly when both partial gradients vanish:
`Bᴴ (X - B A X) Xᴴ = 0` and `(X - B A X) Xᴴ Aᴴ = 0`. -/
@[grind =]
theorem isLinearAutoencoderCriticalPoint_iff {X : Matrix (Fin n) ι ℝ}
    {q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ} :
    IsLinearAutoencoderCriticalPoint X q ↔
      q.2ᴴ * ((X - q.2 * q.1 * X) * Xᴴ) = 0 ∧ (X - q.2 * q.1 * X) * Xᴴ * q.1ᴴ = 0 := by
  set G := (X - q.2 * q.1 * X) * Xᴴ
  -- The directional derivative pairs `dB` with `G Aᴴ` and `dA` with `Bᴴ G`.
  have hpair (d : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ) :
      ((d.2 * q.1 + q.2 * d.1) * X * (X - q.2 * q.1 * X)ᴴ).trace =
        (d.2 * (G * q.1ᴴ)ᴴ).trace + (d.1 * (q.2ᴴ * G)ᴴ).trace := by
    simp only [G, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.add_mul, trace_add,
      Matrix.mul_assoc]
    rw [trace_mul_comm q.2]
    simp only [Matrix.mul_assoc]
  have hderiv (d) := hasDerivAt_linearAutoencoderLoss_add_smul X q d
  rw [isLinearAutoencoderCriticalPoint_def]
  refine ⟨fun hq => ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ d => ?_⟩
  · have h := (hderiv (q.2ᴴ * G, 0)).unique (hq _)
    rw [hpair] at h
    dsimp only at h
    rw [Matrix.zero_mul, trace_zero, zero_add] at h
    exact eq_zero_of_neg_two_mul_trace_eq_zero h
  · have h := (hderiv (0, G * q.1ᴴ)).unique (hq _)
    rw [hpair] at h
    dsimp only at h
    rw [Matrix.zero_mul, trace_zero, add_zero] at h
    exact eq_zero_of_neg_two_mul_trace_eq_zero h
  · simpa only [hpair, h₁, h₂, conjTranspose_zero, Matrix.mul_zero, trace_zero, add_zero,
      mul_zero] using hderiv d

/-- `q` is a critical point of the loss exactly when the Fréchet derivative of the loss at `q`,
under the Frobenius norm, is `0`. -/
theorem isLinearAutoencoderCriticalPoint_iff_fderiv_eq_zero {X : Matrix (Fin n) ι ℝ}
    {q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ} :
    IsLinearAutoencoderCriticalPoint X q ↔ fderiv ℝ (linearAutoencoderLoss X) q = 0 := by
  refine ⟨fun hq => ContinuousLinearMap.ext fun d =>
      (fderiv_linearAutoencoderLoss_apply X q d).trans
        ((hq d).unique (hasDerivAt_linearAutoencoderLoss_add_smul X q d)).symm, fun h d => ?_⟩
  exact (hasDerivAt_linearAutoencoderLoss_add_smul X q d).congr_deriv
    ((fderiv_linearAutoencoderLoss_apply X q d).symm.trans (DFunLike.congr_fun h d))

/-- `q` is a critical point of the loss exactly when, under the Frobenius norm, the loss has
Fréchet derivative `0` at `q`. -/
theorem isLinearAutoencoderCriticalPoint_iff_hasFDerivAt {X : Matrix (Fin n) ι ℝ}
    {q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ} :
    IsLinearAutoencoderCriticalPoint X q ↔ HasFDerivAt (𝕜 := ℝ) (linearAutoencoderLoss X) 0 q :=
  isLinearAutoencoderCriticalPoint_iff_fderiv_eq_zero.trans
    ⟨fun h => h ▸ hasFDerivAt_linearAutoencoderLoss X q, fun h => h.fderiv⟩

/-- At a critical point `(A, B)` the network sends the data `X` to `P X`, with `P = rangeProj B`
the orthogonal projection onto the column space of `B`. -/
theorem IsLinearAutoencoderCriticalPoint.mul_mul_eq_rangeProj_mul {X : Matrix (Fin n) ι ℝ}
    {q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ}
    (hq : IsLinearAutoencoderCriticalPoint X q) : q.2 * q.1 * X = rangeProj q.2 * X := by
  obtain ⟨A, B⟩ := q
  obtain ⟨h₁, -⟩ := isLinearAutoencoderCriticalPoint_iff.1 hq
  dsimp only at h₁ ⊢
  obtain ⟨M, hM⟩ := exists_rangeProj_eq_mul B
  set P := rangeProj B
  have hPh : Pᴴ = P := conjTranspose_rangeProj B
  -- `P = Mᴴ Bᴴ`, so the first gradient condition gives `P (X - B A X) Xᴴ = 0`.
  have hPG : P * ((X - B * A * X) * Xᴴ) = 0 := by
    rw [← hPh, hM, conjTranspose_mul, Matrix.mul_assoc, h₁, Matrix.mul_zero]
  have hPS : (B * A - P) * (X * Xᴴ) = 0 := by
    have h : P * ((X - B * A * X) * Xᴴ) = P * (X * Xᴴ) - P * B * A * (X * Xᴴ) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    rw [hPG, rangeProj_mul_self, eq_comm, sub_eq_zero] at h
    rw [sub_mul, h, sub_self]
  rw [← sub_eq_zero, ← Matrix.sub_mul]
  exact (mul_self_mul_conjTranspose_eq_zero X _).1 hPS

/-- At a critical point `(A, B)` the orthogonal projection `rangeProj B` onto the column space of
`B` commutes with `X Xᴴ`. -/
theorem IsLinearAutoencoderCriticalPoint.rangeProj_mul_comm {X : Matrix (Fin n) ι ℝ}
    {q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ}
    (hq : IsLinearAutoencoderCriticalPoint X q) :
    rangeProj q.2 * (X * Xᴴ) = X * Xᴴ * rangeProj q.2 := by
  have hX := hq.mul_mul_eq_rangeProj_mul
  obtain ⟨A, B⟩ := q
  obtain ⟨-, h₂⟩ := isLinearAutoencoderCriticalPoint_iff.1 hq
  dsimp only at h₂ hX ⊢
  set P := rangeProj B
  have hPh : Pᴴ = P := conjTranspose_rangeProj B
  -- The second gradient condition, multiplied by `Bᴴ`, gives `(1 - P) X Xᴴ P = 0`.
  have h : (X - B * A * X) * (B * A * X)ᴴ = 0 := by
    simpa only [conjTranspose_mul, Matrix.mul_assoc, Matrix.zero_mul] using
      congrArg (· * Bᴴ) h₂
  have hQX : X - P * X = (1 - P) * X := by rw [Matrix.sub_mul, Matrix.one_mul]
  rw [hX, conjTranspose_mul, hPh, hQX] at h
  refine ((isStarProjection_rangeProj B).mul_comm_iff_one_sub_mul_mul_eq_zero
    (isHermitian_mul_conjTranspose_self X).isSelfAdjoint).2 ?_
  simpa only [Matrix.mul_assoc] using h

/-- At a critical point `(A, B)` the loss is `tr (X Xᴴ) - tr (P X Xᴴ)`, with `P = rangeProj B`
the orthogonal projection onto the column space of `B`. -/
theorem IsLinearAutoencoderCriticalPoint.linearAutoencoderLoss_eq {X : Matrix (Fin n) ι ℝ}
    {q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ}
    (hq : IsLinearAutoencoderCriticalPoint X q) :
    linearAutoencoderLoss X q = (X * Xᴴ).trace - (rangeProj q.2 * (X * Xᴴ)).trace :=
  linearAutoencoderLoss_eq_trace_sub_of_isStarProjection (isStarProjection_rangeProj q.2)
    hq.mul_mul_eq_rangeProj_mul

/-- At a critical point `(A, B)` of the loss there is an orthogonal projection `P` onto the
column space of `B` (`P B = B` and `rank P = rank B`) that commutes with `X Xᴴ`, such that the
network sends the data to `P X` and the loss is `tr (X Xᴴ) - tr (P X Xᴴ)`. -/
theorem IsLinearAutoencoderCriticalPoint.exists_isStarProjection {X : Matrix (Fin n) ι ℝ}
    {q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ}
    (hq : IsLinearAutoencoderCriticalPoint X q) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, IsStarProjection P ∧ P * (X * Xᴴ) = X * Xᴴ * P ∧
      P * q.2 = q.2 ∧ P.rank = q.2.rank ∧ q.2 * q.1 * X = P * X ∧
      linearAutoencoderLoss X q = (X * Xᴴ).trace - (P * (X * Xᴴ)).trace :=
  ⟨rangeProj q.2, isStarProjection_rangeProj q.2, hq.rangeProj_mul_comm, rangeProj_mul_self q.2,
    rank_rangeProj q.2, hq.mul_mul_eq_rangeProj_mul, hq.linearAutoencoderLoss_eq⟩

/-- Every orthogonal projection `P` of rank at most `p` that commutes with `X Xᴴ` is the product
`B A` at a critical point `(A, B)` of the loss. -/
theorem exists_isLinearAutoencoderCriticalPoint_of_isStarProjection {X : Matrix (Fin n) ι ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsStarProjection P) (hPX : P * (X * Xᴴ) = X * Xᴴ * P)
    (hrank : P.rank ≤ p) :
    ∃ q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ,
      IsLinearAutoencoderCriticalPoint X q ∧ q.2 * q.1 = P := by
  obtain ⟨L, R, hLR⟩ := (rank_le_iff_exists_eq_mul P p).1 hrank
  have hPP : P * P = P := hP.isIdempotentElem.eq
  have hPh : Pᴴ = P := hP.isSelfAdjoint.star_eq
  have hBA : P * L * (R * P) = P := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc P L R, ← hLR, hPP, hPP]
  have hres : (X - P * X) * Xᴴ = (1 - P) * (X * Xᴴ) := by
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
  have hSP : (1 - P) * (X * Xᴴ) * P = 0 :=
    (hP.mul_comm_iff_one_sub_mul_mul_eq_zero
      (isHermitian_mul_conjTranspose_self X).isSelfAdjoint).1 hPX
  refine ⟨(R * P, P * L), isLinearAutoencoderCriticalPoint_iff.2 ⟨?_, ?_⟩, hBA⟩
  · dsimp only
    rw [hBA, hres, conjTranspose_mul, hPh, Matrix.mul_assoc, ← Matrix.mul_assoc P (1 - P),
      hP.mul_one_sub_self, Matrix.zero_mul, Matrix.mul_zero]
  · dsimp only
    rw [hBA, hres, conjTranspose_mul, hPh, ← Matrix.mul_assoc ((1 - P) * (X * Xᴴ)) P, hSP,
      Matrix.zero_mul]

/-! ### Critical values -/

/-- At a critical point `(A, B)` the loss is the sum of the eigenvalues `λ_i` of `X Xᴴ`, counted
with multiplicity, over the complement of a set `s` of `rank B` indices: it is the residual
squared Frobenius norm of the data after projecting onto a subspace spanned by `rank B ≤ p`
eigenvectors of `X Xᴴ`. -/
theorem IsLinearAutoencoderCriticalPoint.exists_linearAutoencoderLoss_eq_sum_eigenvalues
    {X : Matrix (Fin n) ι ℝ} {q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ}
    (hq : IsLinearAutoencoderCriticalPoint X q) :
    ∃ s : Finset (Fin n), s.card = q.2.rank ∧
      linearAutoencoderLoss X q =
        ∑ i ∈ sᶜ, (isHermitian_mul_conjTranspose_self X).eigenvalues i := by
  have hS := isHermitian_mul_conjTranspose_self X
  obtain ⟨s, hs, htr⟩ := hS.exists_trace_mul_eq_sum_eigenvalues
    (isStarProjection_rangeProj q.2).isIdempotentElem hq.rangeProj_mul_comm
  refine ⟨s, hs.trans (rank_rangeProj q.2), ?_⟩
  rw [hq.linearAutoencoderLoss_eq, htr, hS.trace_eq_sum_eigenvalues, ← Finset.sum_compl_add_sum s,
    add_sub_cancel_right]
  simp

/-- For every set `s` of at most `p` indices of the eigenvalues `λ_i` of `X Xᴴ`, the sum
`∑ i ∉ s, λ_i` is the loss at a critical point. -/
theorem exists_isLinearAutoencoderCriticalPoint_linearAutoencoderLoss_eq_sum_eigenvalues
    {X : Matrix (Fin n) ι ℝ} {s : Finset (Fin n)} (hs : s.card ≤ p) :
    ∃ q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ,
      IsLinearAutoencoderCriticalPoint X q ∧
        linearAutoencoderLoss X q =
          ∑ i ∈ sᶜ, (isHermitian_mul_conjTranspose_self X).eigenvalues i := by
  have hS := isHermitian_mul_conjTranspose_self X
  obtain ⟨P, hP, hPS, hrank, htr⟩ := hS.exists_isStarProjection_trace_mul_eq_sum_eigenvalues s
  obtain ⟨q, hq, hBA⟩ :=
    exists_isLinearAutoencoderCriticalPoint_of_isStarProjection hP hPS (hrank.trans_le hs)
  refine ⟨q, hq, ?_⟩
  rw [linearAutoencoderLoss_eq_trace_sub_of_isStarProjection hP (by rw [hBA]), htr,
    hS.trace_eq_sum_eigenvalues, ← Finset.sum_compl_add_sum s, add_sub_cancel_right]
  simp

/-- **The critical values of the loss.** The values of the loss at its critical points are exactly
the sums `∑ i ∉ s, λ_i` of the eigenvalues `λ_i` of `X Xᴴ`, counted with multiplicity, over the
complements of the sets `s` of at most `p` indices. -/
theorem image_linearAutoencoderLoss_setOf_isLinearAutoencoderCriticalPoint
    (X : Matrix (Fin n) ι ℝ) (p : ℕ) :
    linearAutoencoderLoss X ''
        {q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ |
          IsLinearAutoencoderCriticalPoint X q} =
      {x | ∃ s : Finset (Fin n), s.card ≤ p ∧
        ∑ i ∈ sᶜ, (isHermitian_mul_conjTranspose_self X).eigenvalues i = x} := by
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨s, hs, hloss⟩ := hq.exists_linearAutoencoderLoss_eq_sum_eigenvalues
    exact ⟨s, hs ▸ rank_le_width q.2, hloss.symm⟩
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨q, hq, hloss⟩ :=
      exists_isLinearAutoencoderCriticalPoint_linearAutoencoderLoss_eq_sum_eigenvalues (X := X) hs
    exact ⟨q, hq, hloss⟩

end TauCeti.Neuromanifold
