/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Geometry.Neuromanifold.LinearAutoencoder.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.Matrix.MoorePenrose
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Critical points of the square loss of a linear autoencoder

Let `X` be a real `n × m` data matrix whose columns are the samples, and let `Σ = X Xᴴ` be its
second-moment matrix. The square loss of the linear autoencoder `q = (A, B)` is
`linearAutoencoderLoss X q = Σ_t ‖x_t - B A x_t‖²`, the squared Frobenius norm of `X - B A X`.
A critical point is a parameter at which the derivative of the loss vanishes along every line
`s ↦ q + s • d` (`IsLinearAutoencoderCriticalPoint`).

At a critical point the orthogonal projection `P` onto the column space of `B` commutes with
`Σ`, the network sends the data to their projections `P X`, and the loss is `tr Σ - tr (P Σ)`.
Conversely, every orthogonal projection of rank at most `p` that commutes with `Σ` is the
product `B A` at a critical point.

## Main definitions

* `TauCeti.Neuromanifold.linearAutoencoderLoss X q`: the square loss of `q` on the data `X`.
* `TauCeti.Neuromanifold.IsLinearAutoencoderCriticalPoint X q`: every directional derivative
  of the loss at `q` vanishes.

## Main statements

* `TauCeti.Neuromanifold.hasDerivAt_linearAutoencoderLoss`: the directional derivative of the
  loss is `-2 tr ((dB A + B dA) X (X - B A X)ᴴ)`.
* `TauCeti.Neuromanifold.isLinearAutoencoderCriticalPoint_iff`: `(A, B)` is critical exactly when
  `Bᴴ (X - B A X) Xᴴ = 0` and `(X - B A X) Xᴴ Aᴴ = 0`.
* `TauCeti.Neuromanifold.IsLinearAutoencoderCriticalPoint.exists_isStarProjection`: the
  description of the critical points by a projection that commutes with `Σ`.
* `TauCeti.Neuromanifold.exists_isLinearAutoencoderCriticalPoint_of_isStarProjection`: the
  converse.

## References

* Yi Zhou and Yingbin Liang, *Critical points of neural networks: analytical forms and landscape
  properties*, arXiv:1710.11205v1 (2017), Theorem 1 and Proposition 1.
-/

public section

namespace TauCeti.Neuromanifold

open Matrix

variable {n p : ℕ} {ι : Type*} [Fintype ι]

/-- The square loss of the linear autoencoder `q = (A, B)` on the data matrix `X`, whose columns
are the samples: `Σ_t Σ_i (x_t - B A x_t)_i²`, with the network evaluated through
`linearAutoencoder`. -/
noncomputable def linearAutoencoderLoss (X : Matrix (Fin n) ι ℝ)
    (q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  ∑ t, ∑ i, (X i t - linearAutoencoder ℝ n p q (fun j => X j t) i) ^ 2

/-- The loss is the sum over the samples of the squared errors of the network. -/
theorem linearAutoencoderLoss_def (X : Matrix (Fin n) ι ℝ)
    (q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ) :
    linearAutoencoderLoss X q =
      ∑ t, ∑ i, (X i t - linearAutoencoder ℝ n p q (fun j => X j t) i) ^ 2 := (rfl)

/-- The loss is the sum of the squared entries of the residual `X - B A X`. -/
theorem linearAutoencoderLoss_eq_sum (X : Matrix (Fin n) ι ℝ)
    (q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ) :
    linearAutoencoderLoss X q = ∑ t, ∑ i, ((X - q.2 * q.1 * X) i t) ^ 2 := by
  simp only [linearAutoencoderLoss_def, linearAutoencoder_apply, Matrix.sub_apply,
    mulVec_apply_eq_sum, Matrix.mul_apply]

/-- The loss is the squared Frobenius norm `tr ((X - B A X) (X - B A X)ᴴ)` of the residual. -/
theorem linearAutoencoderLoss_eq_trace (X : Matrix (Fin n) ι ℝ)
    (q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ) :
    linearAutoencoderLoss X q = ((X - q.2 * q.1 * X) * (X - q.2 * q.1 * X)ᴴ).trace := by
  rw [linearAutoencoderLoss_eq_sum, Finset.sum_comm]
  simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, star_trivial, sq]

/-- The derivative of the loss along the line `s ↦ q + s • d` at `s = 0`: with `q = (A, B)` and
`d = (dA, dB)` it is `-2 tr ((dB A + B dA) X (X - B A X)ᴴ)`. -/
theorem hasDerivAt_linearAutoencoderLoss (X : Matrix (Fin n) ι ℝ)
    (q d : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ) :
    HasDerivAt (fun s : ℝ => linearAutoencoderLoss X (q + s • d))
      (-2 * ((d.2 * q.1 + q.2 * d.1) * X * (X - q.2 * q.1 * X)ᴴ).trace) 0 := by
  set R := X - q.2 * q.1 * X
  set L := (d.2 * q.1 + q.2 * d.1) * X
  set Q := d.2 * d.1 * X
  -- The residual along the line is a polynomial of degree two in `s`.
  have hres (s : ℝ) : X - (q + s • d).2 * (q + s • d).1 * X = R - s • L - s ^ 2 • Q := by
    simp only [R, L, Q, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Matrix.add_mul,
      Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, sq]
    abel
  have hterm (a b c : ℝ) :
      HasDerivAt (fun s : ℝ => (a - s * b - s ^ 2 * c) ^ 2) (-2 * (b * a)) 0 := by
    refine ((((hasDerivAt_mul_const b).const_sub a).fun_sub
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const c)).fun_pow 2).congr_deriv ?_
    simp only [Nat.reduceSub, Nat.cast_ofNat]
    ring
  have hfun : (fun s : ℝ => linearAutoencoderLoss X (q + s • d)) =
      fun s => ∑ t, ∑ i, (R i t - s * L i t - s ^ 2 * Q i t) ^ 2 := by
    funext s
    rw [linearAutoencoderLoss_eq_sum, hres]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hfun]
  refine (HasDerivAt.fun_sum fun t _ => HasDerivAt.fun_sum fun i _ =>
    hterm (R i t) (L i t) (Q i t)).congr_deriv ?_
  rw [trace, Finset.mul_sum, Finset.sum_comm]
  simp only [diag_apply, Matrix.mul_apply, conjTranspose_apply, star_trivial, Finset.mul_sum]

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

/-- `(A, B)` is a critical point of the loss exactly when both partial gradients vanish:
`Bᴴ (X - B A X) Xᴴ = 0` and `(X - B A X) Xᴴ Aᴴ = 0`. -/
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
  have hderiv (d) := hasDerivAt_linearAutoencoderLoss X q d
  refine ⟨fun hq => ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ d => ?_⟩
  · have h := (hderiv (q.2ᴴ * G, 0)).unique (hq _)
    rw [hpair] at h
    dsimp only at h
    rwa [Matrix.zero_mul, trace_zero, zero_add, mul_eq_zero, or_iff_right (by norm_num),
      trace_mul_conjTranspose_self_eq_zero_iff] at h
  · have h := (hderiv (0, G * q.1ᴴ)).unique (hq _)
    rw [hpair] at h
    dsimp only at h
    rwa [Matrix.zero_mul, trace_zero, add_zero, mul_eq_zero, or_iff_right (by norm_num),
      trace_mul_conjTranspose_self_eq_zero_iff] at h
  · simpa only [hpair, h₁, h₂, conjTranspose_zero, Matrix.mul_zero, trace_zero, add_zero,
      mul_zero] using hderiv d

/-- At a critical point `(A, B)` of the loss there is an orthogonal projection `P` onto the
column space of `B` (`P B = B` and `rank P = rank B`) that commutes with `X Xᴴ`, such that the
network sends the data to `P X` and the loss is `tr (X Xᴴ) - tr (P X Xᴴ)`. -/
theorem IsLinearAutoencoderCriticalPoint.exists_isStarProjection {X : Matrix (Fin n) ι ℝ}
    {q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ}
    (hq : IsLinearAutoencoderCriticalPoint X q) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, IsStarProjection P ∧ P * (X * Xᴴ) = X * Xᴴ * P ∧
      P * q.2 = q.2 ∧ P.rank = q.2.rank ∧ q.2 * q.1 * X = P * X ∧
      linearAutoencoderLoss X q = (X * Xᴴ).trace - (P * (X * Xᴴ)).trace := by
  obtain ⟨A, B⟩ := q
  obtain ⟨h₁, h₂⟩ := isLinearAutoencoderCriticalPoint_iff.1 hq
  dsimp only at h₁ h₂ ⊢
  set P := B * B.moorePenroseInverse with hPdef
  have hP : IsStarProjection P := isStarProjection_mul_moorePenroseInverse B
  have hPh : Pᴴ = P := hP.isSelfAdjoint.star_eq
  have hPB : P * B = B := mul_moorePenroseInverse_mul_self B
  -- `P = (B⁺)ᴴ Bᴴ`, so the first gradient condition gives `P (X - B A X) Xᴴ = 0`.
  have hPG : P * ((X - B * A * X) * Xᴴ) = 0 := by
    rw [← hPh, hPdef, conjTranspose_mul, Matrix.mul_assoc, h₁, Matrix.mul_zero]
  have hPS : (B * A - P) * (X * Xᴴ) = 0 := by
    have h : P * ((X - B * A * X) * Xᴴ) = P * (X * Xᴴ) - P * B * A * (X * Xᴴ) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    rw [hPG, hPB, eq_comm, sub_eq_zero] at h
    rw [sub_mul, h, sub_self]
  have hX : B * A * X = P * X := by
    rw [← sub_eq_zero, ← Matrix.sub_mul]
    exact (mul_self_mul_conjTranspose_eq_zero X _).1 hPS
  -- The second gradient condition, multiplied by `Bᴴ`, gives `X Xᴴ P = P X Xᴴ P`.
  have hSP : X * (Xᴴ * P) = P * (X * (Xᴴ * P)) := by
    have h : (X - B * A * X) * (B * A * X)ᴴ = 0 := by
      simpa only [conjTranspose_mul, Matrix.mul_assoc, Matrix.zero_mul] using
        congrArg (· * Bᴴ) h₂
    rw [hX, conjTranspose_mul, hPh, Matrix.sub_mul, sub_eq_zero] at h
    simpa only [Matrix.mul_assoc] using h
  have hcomm : P * (X * Xᴴ) = X * Xᴴ * P := by
    have h := congrArg conjTranspose hSP
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hPh, Matrix.mul_assoc] at h
    rw [h, ← hSP, Matrix.mul_assoc]
  refine ⟨P, hP, hcomm, hPB, rank_mul_moorePenroseInverse B, hX, ?_⟩
  -- The loss is `tr ((1 - P) X Xᴴ (1 - P)ᴴ) = tr ((1 - P) X Xᴴ)`.
  have hQ : (1 - P)ᴴ * (1 - P) = 1 - P := by
    rw [conjTranspose_sub, conjTranspose_one, hPh]
    exact hP.one_sub.isIdempotentElem.eq
  have hQX : X - P * X = (1 - P) * X := by rw [Matrix.sub_mul, Matrix.one_mul]
  rw [linearAutoencoderLoss_eq_trace, hX, hQX, conjTranspose_mul, Matrix.mul_assoc,
    trace_mul_comm (1 - P), Matrix.mul_assoc, Matrix.mul_assoc, hQ, ← Matrix.mul_assoc,
    trace_mul_comm (X * Xᴴ), Matrix.sub_mul, Matrix.one_mul, trace_sub]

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
  have hP1 : P * (1 - P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hPP, sub_self]
  have h1P : (1 - P) * P = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hPP, sub_self]
  have hSP : (1 - P) * (X * Xᴴ) * P = 0 := by
    rw [Matrix.mul_assoc, ← hPX, ← Matrix.mul_assoc, h1P, Matrix.zero_mul]
  refine ⟨(R * P, P * L), isLinearAutoencoderCriticalPoint_iff.2 ⟨?_, ?_⟩, hBA⟩
  · dsimp only
    rw [hBA, hres, conjTranspose_mul, hPh, Matrix.mul_assoc, ← Matrix.mul_assoc P (1 - P), hP1,
      Matrix.zero_mul, Matrix.mul_zero]
  · dsimp only
    rw [hBA, hres, conjTranspose_mul, hPh, ← Matrix.mul_assoc ((1 - P) * (X * Xᴴ)) P, hSP,
      Matrix.zero_mul]

end TauCeti.Neuromanifold
