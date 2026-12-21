/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Geometry.Neuromanifold.LinearAutoencoder.Basic
import TauCeti.LinearAlgebra.Matrix.Trace.TransposeMul

/-!
# The square loss of a linear autoencoder

Let `X` be a real `n × m` data matrix whose columns are the samples. The square loss of the
linear autoencoder `q = (A, B)` is `linearAutoencoderLoss X q = Σ_t ‖x_t - B A x_t‖²`, the
squared Frobenius norm of the residual `X - B A X`.

## Main definitions

* `TauCeti.Neuromanifold.linearAutoencoderLoss X q`: the square loss of `q` on the data `X`.

## Main statements

* `TauCeti.Neuromanifold.linearAutoencoderLoss_eq_trace`,
  `TauCeti.Neuromanifold.linearAutoencoderLoss_eq_frobenius_norm_sq`: the loss is
  `tr ((X - B A X) (X - B A X)ᴴ) = ‖X - B A X‖²`.
* `TauCeti.Neuromanifold.linearAutoencoderLoss_eq_zero_iff`: the loss is `0` exactly when
  `B A X = X`.
* `TauCeti.Neuromanifold.linearAutoencoderLoss_add_smul`: the loss along the line
  `s ↦ q + s • d` is `‖R - s L - s² Q‖²` (a polynomial of degree at most four in `s`).
* `TauCeti.Neuromanifold.linearAutoencoderLoss_eq_trace_sub_of_isStarProjection`: if `B A X = P X`
  for a star projection `P`, the loss is `tr (X Xᴴ) - tr (P X Xᴴ)`.
-/

public section

namespace TauCeti.Neuromanifold

open Matrix
open scoped Matrix.Norms.Frobenius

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

/-- The loss is the trace `tr ((X - B A X) (X - B A X)ᴴ)` of the residual. -/
theorem linearAutoencoderLoss_eq_trace (X : Matrix (Fin n) ι ℝ)
    (q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ) :
    linearAutoencoderLoss X q = ((X - q.2 * q.1 * X) * (X - q.2 * q.1 * X)ᴴ).trace := by
  rw [linearAutoencoderLoss_eq_sum, conjTranspose_eq_transpose_of_trivial]
  simpa only [transpose_transpose, transpose_apply, sq] using
    (trace_transpose_mul_eq_sum (X - q.2 * q.1 * X)ᵀ (X - q.2 * q.1 * X)ᵀ).symm

/-- The loss is the squared Frobenius norm `‖X - B A X‖²` of the residual. -/
theorem linearAutoencoderLoss_eq_frobenius_norm_sq (X : Matrix (Fin n) ι ℝ)
    (q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ) :
    linearAutoencoderLoss X q = ‖X - q.2 * q.1 * X‖ ^ 2 := by
  rw [linearAutoencoderLoss_eq_trace, frobenius_norm_sq_eq_sum_norm_sq,
    ← re_trace_mul_conjTranspose_self, RCLike.re_to_real]

/-- The loss is `0` exactly when the network reproduces the data: `B A X = X`. -/
@[simp]
theorem linearAutoencoderLoss_eq_zero_iff {X : Matrix (Fin n) ι ℝ}
    {q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ} :
    linearAutoencoderLoss X q = 0 ↔ q.2 * q.1 * X = X := by
  rw [linearAutoencoderLoss_eq_frobenius_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero,
    eq_comm]

/-- The loss along the line `s ↦ q + s • d`: with `q = (A, B)` and `d = (dA, dB)` the residual
is `R - s L - s² Q` with `R = X - B A X`, `L = (dB A + B dA) X` and `Q = dB dA X`. -/
theorem linearAutoencoderLoss_add_smul (X : Matrix (Fin n) ι ℝ)
    (q d : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ) (s : ℝ) :
    linearAutoencoderLoss X (q + s • d) =
      ‖X - q.2 * q.1 * X - s • ((d.2 * q.1 + q.2 * d.1) * X) - s ^ 2 • (d.2 * d.1 * X)‖ ^ 2 := by
  rw [linearAutoencoderLoss_eq_frobenius_norm_sq]
  congr 2
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Matrix.add_mul,
    Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, sq]
  abel

/-- If the network sends the data to `P X` for a star projection `P`, the loss is
`tr (X Xᴴ) - tr (P X Xᴴ)`. -/
theorem linearAutoencoderLoss_eq_trace_sub_of_isStarProjection {X : Matrix (Fin n) ι ℝ}
    {q : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsStarProjection P) (hX : q.2 * q.1 * X = P * X) :
    linearAutoencoderLoss X q = (X * Xᴴ).trace - (P * (X * Xᴴ)).trace := by
  have hQh : (1 - P)ᴴ = 1 - P := hP.one_sub.isSelfAdjoint.star_eq
  have hQX : X - P * X = (1 - P) * X := by rw [Matrix.sub_mul, Matrix.one_mul]
  calc linearAutoencoderLoss X q = ((1 - P) * X * (Xᴴ * (1 - P)ᴴ)).trace := by
        rw [linearAutoencoderLoss_eq_trace, hX, hQX, conjTranspose_mul]
    _ = ((1 - P)ᴴ * (1 - P) * (X * Xᴴ)).trace := by
        rw [trace_mul_cycle']
        simp only [Matrix.mul_assoc]
    _ = ((1 - P) * (X * Xᴴ)).trace := by rw [hQh, hP.one_sub.isIdempotentElem.eq]
    _ = (X * Xᴴ).trace - (P * (X * Xᴴ)).trace := by
        rw [Matrix.sub_mul, Matrix.one_mul, trace_sub]

end TauCeti.Neuromanifold
