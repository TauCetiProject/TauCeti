/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import TauCeti.Data.List.OfFn
import TauCeti.LinearAlgebra.Matrix.Trace.Basic

/-!
# Trace of a Hermitian square

The trace of the square of a Hermitian complex matrix is the sum of its squared entry norms. The
trace of the product of a Hermitian and a skew-Hermitian matrix is purely imaginary
(`Matrix.IsHermitian.re_trace_mul_eq_zero_of_conjTranspose_eq_neg`), and the trace of the product of
two skew-Hermitian matrices is real (`Matrix.im_trace_mul_eq_zero_of_conjTranspose_eq_neg`).
Over a commutative star ring, the star of `tr(z B)` for a Hermitian `B` is `tr(zᴴ B)`
(`Matrix.IsHermitian.star_trace_mul`). Over any star ring, the star of the trace of a product of
Hermitian matrices is the trace of their product in the reverse order
(`Matrix.star_trace_list_ofFn_prod_of_isHermitian`).
-/

public section

namespace Matrix

/-- The star of the trace `tr(z B)` of a product with a Hermitian matrix `B` is `tr(zᴴ B)`. -/
theorem IsHermitian.star_trace_mul {R p : Type*} [NonUnitalNonAssocCommSemiring R] [StarRing R]
    [Fintype p] {B : Matrix p p R} (hB : B.IsHermitian) (z : Matrix p p R) :
    star (z * B).trace = (zᴴ * B).trace := by
  rw [← trace_conjTranspose, conjTranspose_mul, hB.eq, trace_mul_comm]

/-- For an involution `J`, conjugating the conjugate transpose by `J` conjugates the trace. -/
theorem trace_mul_conjTranspose_mul {n R : Type*} [Fintype n] [DecidableEq n]
    [CommSemiring R] [StarAddMonoid R]
    {J : Matrix n n R} (hJJ : J * J = 1) (X : Matrix n n R) :
    (J * Xᴴ * J).trace = star X.trace := by
  rw [Matrix.trace_mul_cycle, hJJ, Matrix.one_mul, Matrix.trace_conjTranspose]

/-- The trace of the product of two Hermitian matrices is real. -/
theorem IsHermitian.im_trace_mul_eq_zero {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    {A B : Matrix ι ι 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    RCLike.im (A * B).trace = 0 := by
  rw [RCLike.im_eq_zero_iff_isSelfAdjoint, IsSelfAdjoint, hB.star_trace_mul, hA.eq]

/-- The conjugate of the trace of a product of Hermitian matrices is the trace of their product in
the reverse order. -/
theorem star_trace_list_ofFn_prod_of_isHermitian {κ R : Type*} [Fintype κ] [DecidableEq κ]
    [Semiring R] [StarRing R] {k : ℕ} {A : Fin k → Matrix κ κ R}
    (hA : ∀ t, IsHermitian (A t)) :
    star (List.ofFn A).prod.trace = (List.ofFn fun t ↦ A (Fin.rev t)).prod.trace := by
  simp only [← trace_conjTranspose, conjTranspose_list_prod, List.map_ofFn, List.reverse_ofFn,
    Function.comp_def, (hA _).eq]

/-- The trace of the square of a Hermitian complex matrix is its entrywise squared norm sum. -/
theorem IsHermitian.trace_mul_self_eq_sum_norm_sq {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (A * A).trace = ((∑ i, ∑ j, ‖A i j‖ ^ 2 : ℝ) : ℂ) := by
  classical
  simp only [trace, diag_apply, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← hA.apply j i, Complex.star_def, Complex.mul_conj']

/-- The trace `tr(H X)` of the product of a Hermitian matrix `H` and a skew-Hermitian matrix `X`
is purely imaginary. -/
theorem IsHermitian.re_trace_mul_eq_zero_of_conjTranspose_eq_neg {𝕜 ι : Type*} [RCLike 𝕜]
    [Fintype ι] {H X : Matrix ι ι 𝕜} (hH : H.IsHermitian) (hX : Xᴴ = -X) :
    RCLike.re (H * X).trace = 0 := by
  have h : star (H * X).trace = -(H * X).trace := by
    simp [← trace_conjTranspose, hH.eq, hX, trace_mul_comm X]
  have := congrArg RCLike.re h
  simp only [RCLike.star_def, RCLike.conj_re, map_neg] at this
  linarith

/-- The trace `tr(X Y)` of the product of two skew-Hermitian matrices `X` and `Y` is real. -/
theorem im_trace_mul_eq_zero_of_conjTranspose_eq_neg {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    {X Y : Matrix ι ι 𝕜} (hX : Xᴴ = -X) (hY : Yᴴ = -Y) :
    RCLike.im (X * Y).trace = 0 :=
  RCLike.conj_eq_iff_im.mp
    (by simpa only [← RCLike.star_def] using star_trace_mul_of_conjTranspose_eq_neg hX hY)

end Matrix
