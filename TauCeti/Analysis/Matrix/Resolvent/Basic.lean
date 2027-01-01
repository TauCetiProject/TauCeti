/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum

import TauCeti.Algebra.Ring.Invertible
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.LinearAlgebra.Matrix.SecularEquation
import TauCeti.LinearAlgebra.Matrix.Trace.Basic
import TauCeti.Topology.Instances.Matrix

/-!
# Resolvents of Hermitian matrices

For a square matrix `A` and a scalar `z` outside its spectrum, the resolvent of `A` at `z` is the
matrix `R_A(z) = (A - z • 1)⁻¹`. This is the sign convention of
`MeasureTheory.resolventTransform`, whose kernel at a point `x` is `(x - z)⁻¹`, so that the
normalized trace of `R_A(z)` is the resolvent transform of the empirical spectral measure of `A`.
Mathlib's `resolvent A z` is `(z • 1 - A)⁻¹`, the negative of `R_A(z)`.

For a Hermitian matrix `A` with eigenvector unitary `U` and eigenvalues `λ`, the resolvent is
diagonal in the eigenbasis: `R_A(z) = U * diagonal (fun j ↦ (λ j - z)⁻¹) * Uᴴ`. This file reads
off its entries, its trace and its Euclidean operator norm. For a non-real `z` it proves the
resolvent bound `‖R_A(z)‖ ≤ |Im z|⁻¹` and the Ward identity
`∑ j, ‖R_A(z) i j‖ ^ 2 = Im (R_A(z) i i) / Im z`, whose consequence is that the diagonal entries
of the resolvent lie in the upper half-plane when `z` does. These deterministic facts drive the
resolvent method for global spectral laws of random matrices: the bound keeps the resolvent and
its entries under control in the upper half-plane, and the Ward identity converts sums of squared
entries back into diagonal entries. The resolvent identities specialize Mathlib's
`Matrix.inv_sub_inv`; for a scalar shift `Y - X = δ • 1` the identity reads
`X⁻¹ - Y⁻¹ = δ • (Y⁻¹ * X⁻¹)`, and its trace form is
`tr (X⁻¹ K) - tr (Y⁻¹ K) = δ tr (Y⁻¹ X⁻¹ K)`.

## Main results

* `Matrix.inv_sub_inv_of_sub_eq_smul_one` and
  `Matrix.trace_inv_mul_sub_trace_inv_mul_of_sub_eq_smul_one` — the first resolvent identity for a
  scalar shift, and its trace form;
* `Matrix.inv_sub_smul_one_sub_inv_add_sub_smul_one` — the first resolvent identity for a
  perturbation `A + B` at a fixed parameter;
* `Matrix.inv_neg_sub_smul_one` — the resolvent of `-A` at `z` is the negative of the resolvent of
  `A` at `-z`;
* `Matrix.IsHermitian.inv_sub_smul_one_eq_conjStarAlgAut_diagonal` — the resolvent of a Hermitian
  matrix is conjugate, by the eigenvector unitary, to `diagonal fun j ↦ (λ j - z)⁻¹`;
* `Matrix.IsHermitian.inv_sub_smul_one_apply` — the entrywise spectral expansion of the
  resolvent;
* `Matrix.IsHermitian.trace_inv_sub_smul_one` — its trace is `∑ j, (λ j - z)⁻¹`;
* `Matrix.IsHermitian.l2_opNorm_inv_sub_smul_one` — its Euclidean operator norm is the largest of
  the moduli `|λ j - z|⁻¹`;
* `Matrix.IsHermitian.conjTranspose_inv_sub_smul_one` — the conjugate transpose of the resolvent
  at `z` is the resolvent at `conj z`;
* `Matrix.IsHermitian.notMem_spectrum_iff_forall_eigenvalues_ne` — a scalar lies outside the
  spectrum of a Hermitian matrix exactly when it differs from every eigenvalue;
* `Matrix.IsHermitian.notMem_spectrum_of_im_ne_zero` — a non-real scalar lies outside the spectrum
  of a Hermitian matrix;
* `Continuous.matrix_inv_sub_smul_one` — at a fixed non-real parameter, the resolvent
  of a continuous Hermitian matrix family is continuous;
* `Matrix.IsHermitian.notMem_spectrum_of_forall_eigenvalues_lt` — a real number above every
  eigenvalue lies outside the real spectrum of a Hermitian matrix, and
  `Matrix.IsHermitian.ofReal_notMem_spectrum_of_forall_eigenvalues_lt` — outside its spectrum over
  the base field;
* `Matrix.IsHermitian.sub_le_norm_eigenvalues_sub` — a parameter within `η` of one at distance at
  least `δ` from the eigenvalues has distance at least `δ - η` from them;
* `Matrix.isStarNormal_inv_sub_smul_one` — the resolvent of a normal matrix is normal at every
  parameter;
* `Matrix.IsHermitian.isHermitian_inv_sub_ofReal_smul_one` — the resolvent of a Hermitian matrix is
  Hermitian at a real parameter;
* `Matrix.IsHermitian.sub_smul_one_mul_inv_of_forall_le_norm_sub` — at a positive distance from the
  eigenvalues, the resolvent is a right inverse of `A - z • 1`;
* `Matrix.IsHermitian.l2_opNorm_inv_sub_smul_one_le_inv` — the resolvent bound
  `‖(A - z • 1)⁻¹‖ ≤ δ⁻¹` for `z` at distance at least `δ` from the eigenvalues, also for real `z`;
* `Matrix.IsHermitian.l2_opNorm_inv_sub_smul_one_le` — the resolvent bound
  `‖(A - z • 1)⁻¹‖ ≤ |Im z|⁻¹`;
* `Matrix.IsHermitian.inv_sub_smul_one_mulVec_eigenvectorBasis` — the resolvent multiplies the
  eigenvector of `λ j` by `(λ j - z)⁻¹`;
* `Matrix.IsHermitian.l2_opNorm_one_add_sub_conj_smul_inv_sub_smul_one_le` — the Cayley
  expression has norm at most one;
* `Matrix.IsHermitian.l2_opNorm_inv_sub_smul_one_sub_le` — the difference of two resolvents
  at the same parameter has norm at most `|Im z|⁻¹`;
* `Matrix.IsHermitian.im_inv_sub_smul_one_apply_self` and
  `Matrix.IsHermitian.sum_norm_inv_sub_smul_one_apply_sq` — the Ward identity;
* `Matrix.IsHermitian.im_star_dotProduct_inv_sub_smul_one_mulVec` — the Ward identity
  `Im (uᴴ R_A(z) u) = Im z * ‖R_A(z) u‖ ^ 2` in the state `u`;
* `Matrix.IsHermitian.conjTranspose_mul_inv_sub_smul_one_mul_self_mul` — at a real `ρ` the
  compressed square `Uᴴ R_A(ρ)² U` is the Gram matrix of `R_A(ρ) U`;
* `Matrix.IsHermitian.abs_im_mul_l2_opNorm_inv_sub_smul_one_mul_sq_le` — the bound
  `|Im z| ‖R_A(z) U‖ ^ 2 ≤ ‖Uᴴ R_A(z) U‖` from the Ward identity;
* `Matrix.IsHermitian.im_mul_dotProduct_inv_sub_smul_one_mulVec` — the quadratic-form identity
  `Im (z uᴴ R_A(z) u) = Im z · Re (wᴴ A w)` for `w = R_A(z) u`;
* `Matrix.IsHermitian.im_inv_sub_smul_one_apply_self_pos` — `0 < Im (R_A(z) i i)` when
  `0 < Im z`.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), §2.4.
* T. Tao, *Topics in Random Matrix Theory*, American Mathematical Society (2012), §2.4.3.
* L. Erdős, H.-T. Yau, *A Dynamical Approach to Random Matrix Theory*, Courant Lecture Notes 28,
  AMS (2017), Lemma 8.3 (the Ward identity).
-/

public section

noncomputable section

open Unitary
open scoped ComplexConjugate ComplexOrder

namespace Matrix

variable {α n : Type*} [CommRing α] [Fintype n] [DecidableEq n]
  {A B : Matrix n n α} {z w : α}

/-- The first resolvent identity for matrices with simultaneously invertible resolvents. -/
theorem inv_sub_smul_one_sub_inv_sub_smul_one
    (h : IsUnit (A - z • 1) ↔ IsUnit (B - w • 1)) :
    (A - z • 1)⁻¹ - (B - w • 1)⁻¹ =
      (A - z • 1)⁻¹ * ((B - A) + (z - w) • 1) * (B - w • 1)⁻¹ := by
  have h' := Matrix.inv_sub_inv (A := A - z • 1) (B := B - w • 1) h
  convert h' using 1
  congr 2
  rw [sub_smul]
  abel

/-- The first resolvent identity for a change of spectral parameter. -/
theorem inv_sub_smul_one_sub_inv_sub_smul_one_eq
    (h : IsUnit (A - z • 1) ↔ IsUnit (A - w • 1)) :
    (A - z • 1)⁻¹ - (A - w • 1)⁻¹ =
      (z - w) • ((A - z • 1)⁻¹ * (A - w • 1)⁻¹) := by
  simpa [Matrix.mul_smul, Matrix.smul_mul] using
    (inv_sub_smul_one_sub_inv_sub_smul_one (A := A) (B := A) (z := z) (w := w) h)

/-- The first resolvent identity for a perturbation `A + B` of `A` at a fixed parameter. -/
theorem inv_sub_smul_one_sub_inv_add_sub_smul_one
    (h : IsUnit (A - z • 1) ↔ IsUnit (A + B - z • 1)) :
    (A - z • 1)⁻¹ - (A + B - z • 1)⁻¹ = (A - z • 1)⁻¹ * B * (A + B - z • 1)⁻¹ := by
  simpa using inv_sub_smul_one_sub_inv_sub_smul_one h

/-- The resolvent of `-A` at `z` is the negative of the resolvent of `A` at `-z`. Both sides vanish
when `-z` lies in the spectrum of `A`. -/
@[simp]
theorem inv_neg_sub_smul_one (A : Matrix n n α) (z : α) :
    (-A - z • 1)⁻¹ = -(A - (-z) • 1)⁻¹ := by
  have h : -A - z • 1 = -(A - (-z) • 1) := by
    rw [neg_smul, sub_neg_eq_add, neg_add, sub_eq_add_neg]
  rw [h, nonsing_inv_eq_ringInverse, TauCeti.ringInverse_neg, ← nonsing_inv_eq_ringInverse]

/-- The first resolvent identity for a scalar shift: if `X` and `Y` are invertible and
`Y - X = δ • 1`, then `X⁻¹ - Y⁻¹ = δ • (Y⁻¹ * X⁻¹)`. -/
theorem inv_sub_inv_of_sub_eq_smul_one {X Y : Matrix n n α} {δ : α} (hX : IsUnit X)
    (hY : IsUnit Y) (h : Y - X = δ • 1) : X⁻¹ - Y⁻¹ = δ • (Y⁻¹ * X⁻¹) := by
  have h' : Y⁻¹ - X⁻¹ = Y⁻¹ * (X - Y) * X⁻¹ := by
    simpa using inv_sub_smul_one_sub_inv_sub_smul_one (A := Y) (B := X) (z := 0) (w := 0)
      (iff_of_true (by simpa using hY) (by simpa using hX))
  rw [← neg_sub, h', ← neg_sub Y X, h]
  simp

/-- The trace form of the first resolvent identity for a scalar shift: if `X` and `Y` are
invertible and `Y - X = δ • 1`, then `tr (X⁻¹ K) - tr (Y⁻¹ K) = δ tr (Y⁻¹ X⁻¹ K)` for every
square matrix `K`. -/
theorem trace_inv_mul_sub_trace_inv_mul_of_sub_eq_smul_one {X Y : Matrix n n α} {δ : α}
    (hX : IsUnit X) (hY : IsUnit Y) (h : Y - X = δ • 1) (K : Matrix n n α) :
    (X⁻¹ * K).trace - (Y⁻¹ * K).trace = δ * (Y⁻¹ * X⁻¹ * K).trace := by
  rw [← trace_sub, ← Matrix.sub_mul, inv_sub_inv_of_sub_eq_smul_one hX hY h, Matrix.smul_mul,
    trace_smul, smul_eq_mul]

/-- Matrices with equal characteristic polynomials have equal shifted inverse traces.
At a singular shift, both nonsingular inverses are zero. -/
theorem trace_inv_sub_smul_one_eq_of_charpoly_eq (h : A.charpoly = B.charpoly) (z : α) :
    (A - z • 1)⁻¹.trace = (B - z • 1)⁻¹.trace := by
  have hshift : (A - z • 1).charpoly = (B - z • 1).charpoly := by
    rw [smul_one_eq_diagonal, ← scalar_apply, charpoly_sub_scalar, charpoly_sub_scalar, h]
  have hdet : (A - z • 1).det = (B - z • 1).det := by
    simp only [det_eq_sign_charpoly_coeff, hshift]
  by_cases hA : IsUnit (A - z • 1).det
  · have hB : IsUnit (B - z • 1).det := hdet ▸ hA
    simp only [trace_eq_neg_charpoly_nextCoeff, charpoly_inv _ ((isUnit_iff_isUnit_det _).mpr hA),
      charpoly_inv _ ((isUnit_iff_isUnit_det _).mpr hB), ← reverse_charpoly, hdet, hshift]
  · have hB : ¬IsUnit (B - z • 1).det := hdet ▸ hA
    rw [nonsing_inv_apply_not_isUnit _ hA, nonsing_inv_apply_not_isUnit _ hB]

/-- Reindexing rows and columns by the same equivalence does not change the trace of the
shifted inverse `(A - z • 1)⁻¹`, including at singular shifts. -/
theorem trace_inv_submatrix_equiv_self_sub_smul_one {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix n n α) (e : m ≃ n) (z : α) :
    (A.submatrix e e - z • 1)⁻¹.trace = (A - z • 1)⁻¹.trace := by
  have hshift : (A - z • 1).submatrix e e = A.submatrix e e - z • 1 := by
    simp only [submatrix_sub, submatrix_smul, Pi.sub_apply, Pi.smul_apply, submatrix_one_equiv]
  rw [← hshift, inv_submatrix_equiv]
  simpa only [reindex_apply, Equiv.symm_symm] using trace_reindex_self e.symm (A - z • 1)⁻¹

/-- The error of the quadratic resolvent expansion factors through the resolvent difference.
The two shifted matrices must be simultaneously invertible or simultaneously singular. -/
theorem inv_add_sub_smul_one_sub_quadratic {K : Type*} [CommRing K] (A B : Matrix n n K)
    (z : K) (h : IsUnit (A - z • 1) ↔ IsUnit (A + B - z • 1)) :
    let R := (A - z • 1)⁻¹
    let S := (A + B - z • 1)⁻¹
    S - (R - R * B * R + R * B * R * B * R) = R * B * R * B * (S - R) := by
  intro R S
  have hd : S - R = -(R * B * S) := by
    rw [← inv_sub_smul_one_sub_inv_add_sub_smul_one h, neg_sub]
  have hlinear : S - R + R * B * R = -(R * B * (S - R)) := by
    calc
      _ = -(R * B * S) + R * B * R := congrArg (· + R * B * R) hd
      _ = _ := by noncomm_ring
  calc
    _ = (S - R + R * B * R) - R * B * R * B * R := by noncomm_ring
    _ = -(R * B * (S - R)) - R * B * R * B * R := by rw [hlinear]
    _ = R * B * R * B * S - R * B * R * B * R := by
      congr 1
      rw [hd]
      noncomm_ring
    _ = R * B * R * B * (S - R) := (mul_sub _ _ _).symm

/-- The resolvent `(A - z • 1)⁻¹` of a normal matrix is normal. -/
theorem isStarNormal_inv_sub_smul_one [StarRing α] (hA : IsStarNormal A) (z : α) :
    IsStarNormal (A - z • 1)⁻¹ := by
  have h : Commute (star (A - z • 1)) (A - z • 1) := by
    rw [star_sub, star_smul, star_one]
    exact (hA.star_comm_self.sub_right ((Commute.one_right _).smul_right z)).sub_left
      ((Commute.one_left _).smul_left _)
  refine ⟨?_⟩
  rw [nonsing_inv_eq_ringInverse, ← Ring.inverse_star]
  exact h.ringInverse_ringInverse

end Matrix

namespace Matrix.IsHermitian

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}
  (hA : A.IsHermitian)
include hA

/-- The shifted matrix `A - z • 1` of a Hermitian matrix is conjugate, by the eigenvector unitary
of `A`, to the diagonal matrix with entries `hA.eigenvalues j - z`. -/
theorem sub_smul_one_eq_conjStarAlgAut_diagonal (z : 𝕜) :
    A - z • 1 =
      conjStarAlgAut 𝕜 _ hA.eigenvectorUnitary (diagonal fun j => (hA.eigenvalues j : 𝕜) - z) := by
  have h : (diagonal fun j => (hA.eigenvalues j : 𝕜) - z) =
      diagonal (RCLike.ofReal ∘ hA.eigenvalues) - z • 1 := by
    simp [← diagonal_one, ← diagonal_sub, ← diagonal_smul, Pi.smul_def]
  rw [h, map_sub, map_smul, map_one, ← hA.spectral_theorem]

/-- A scalar lies outside the spectrum of a Hermitian matrix exactly when it differs from every
eigenvalue. -/
theorem notMem_spectrum_iff_forall_eigenvalues_ne {z : 𝕜} :
    z ∉ spectrum 𝕜 A ↔ ∀ j, (hA.eigenvalues j : 𝕜) ≠ z := by
  simp [hA.spectrum_eq_image_range]

/-- Off the spectrum, the resolvent `(A - z • 1)⁻¹` of a Hermitian matrix is conjugate, by the
eigenvector unitary of `A`, to the diagonal matrix with entries `(hA.eigenvalues j - z)⁻¹`. -/
theorem inv_sub_smul_one_eq_conjStarAlgAut_diagonal {z : 𝕜} (hz : z ∉ spectrum 𝕜 A) :
    (A - z • 1)⁻¹ =
      conjStarAlgAut 𝕜 _ hA.eigenvectorUnitary
        (diagonal fun j => ((hA.eigenvalues j : 𝕜) - z)⁻¹) := by
  have hne (j : n) : (hA.eigenvalues j : 𝕜) - z ≠ 0 :=
    sub_ne_zero.2 (hA.notMem_spectrum_iff_forall_eigenvalues_ne.1 hz j)
  refine inv_eq_right_inv ?_
  rw [hA.sub_smul_one_eq_conjStarAlgAut_diagonal, ← map_mul, diagonal_mul_diagonal]
  simp [mul_inv_cancel₀ (hne _)]

/-- Off the spectrum, the trace of the resolvent of a Hermitian matrix is
`∑ j, (hA.eigenvalues j - z)⁻¹`. -/
theorem trace_inv_sub_smul_one {z : 𝕜} (hz : z ∉ spectrum 𝕜 A) :
    (A - z • 1)⁻¹.trace = ∑ j, ((hA.eigenvalues j : 𝕜) - z)⁻¹ := by
  rw [hA.inv_sub_smul_one_eq_conjStarAlgAut_diagonal hz, conjStarAlgAut_apply, trace_mul_cycle,
    star_mul_self_of_mem hA.eigenvectorUnitary.property, one_mul, trace_diagonal]

open scoped Matrix.Norms.L2Operator in
/-- Off the spectrum, the Euclidean operator norm of the resolvent of a Hermitian matrix is the
largest of the moduli `‖hA.eigenvalues j - z‖⁻¹`, written as the sup norm of that family. -/
theorem l2_opNorm_inv_sub_smul_one {z : 𝕜} (hz : z ∉ spectrum 𝕜 A) :
    ‖(A - z • 1)⁻¹‖ = ‖fun j => ((hA.eigenvalues j : 𝕜) - z)⁻¹‖ := by
  rw [hA.inv_sub_smul_one_eq_conjStarAlgAut_diagonal hz, conjStarAlgAut_apply, ← coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]

/-- The entrywise spectral expansion of the resolvent of a Hermitian matrix: with
`U = hA.eigenvectorUnitary` and `λ = hA.eigenvalues`, off the spectrum
`(A - z • 1)⁻¹ i j = ∑ k, U i k * (λ k - z)⁻¹ * conj (U j k)`. -/
theorem inv_sub_smul_one_apply {z : 𝕜} (hz : z ∉ spectrum 𝕜 A) (i j : n) :
    (A - z • 1)⁻¹ i j =
      ∑ k, (hA.eigenvectorUnitary : Matrix n n 𝕜) i k * ((hA.eigenvalues k : 𝕜) - z)⁻¹ *
        star ((hA.eigenvectorUnitary : Matrix n n 𝕜) j k) := by
  rw [hA.inv_sub_smul_one_eq_conjStarAlgAut_diagonal hz, conjStarAlgAut_apply, Matrix.mul_apply]
  simp [mul_diagonal]

/-- The conjugate transpose of the resolvent of a Hermitian matrix at `z` is the resolvent at
`conj z`. -/
theorem conjTranspose_inv_sub_smul_one (z : 𝕜) : (A - z • 1)⁻¹ᴴ = (A - conj z • 1)⁻¹ := by
  rw [conjTranspose_nonsing_inv, conjTranspose_sub, hA.eq, conjTranspose_smul,
    conjTranspose_one, RCLike.star_def]

/-- A scalar with nonzero imaginary part lies outside the spectrum of a Hermitian matrix, whose
eigenvalues are real. Unlike `IsSelfAdjoint.im_eq_zero_of_mem_spectrum`, this needs no
C⋆-algebra structure on `Matrix n n 𝕜`. -/
theorem notMem_spectrum_of_im_ne_zero {z : 𝕜} (hz : RCLike.im z ≠ 0) : z ∉ spectrum 𝕜 A :=
  hA.notMem_spectrum_iff_forall_eigenvalues_ne.2 fun j hj ↦ hz (by simp [← hj])

/-- A scalar at distance at least `δ > 0` from every eigenvalue of a Hermitian matrix lies outside
the spectrum. -/
theorem notMem_spectrum_of_forall_le_norm_sub {z : 𝕜} {δ : ℝ} (hδ : 0 < δ)
    (hz : ∀ j, δ ≤ ‖(hA.eigenvalues j : 𝕜) - z‖) : z ∉ spectrum 𝕜 A :=
  hA.notMem_spectrum_iff_forall_eigenvalues_ne.2 fun j ↦
    sub_ne_zero.1 (norm_pos_iff.1 (hδ.trans_le (hz j)))

/-- If a parameter `x` is at distance at least `δ` from the eigenvalues of a Hermitian matrix, a
parameter within `η` of `x` is at distance at least `δ - η`. -/
theorem sub_le_norm_eigenvalues_sub {x y : 𝕜} {δ η : ℝ}
    (hx : ∀ j, δ ≤ ‖(hA.eigenvalues j : 𝕜) - x‖) (hxy : ‖y - x‖ ≤ η) (j : n) :
    δ - η ≤ ‖(hA.eigenvalues j : 𝕜) - y‖ := by
  linarith [hx j, norm_sub_le_norm_sub_add_norm_sub (hA.eigenvalues j : 𝕜) y x]

/-- A real number above every eigenvalue of a Hermitian matrix lies outside its real spectrum. -/
theorem notMem_spectrum_of_forall_eigenvalues_lt {μ : ℝ} (hμA : ∀ j, hA.eigenvalues j < μ) :
    μ ∉ spectrum ℝ A := by
  rw [hA.spectrum_real_eq_range_eigenvalues]
  rintro ⟨j, rfl⟩
  exact lt_irrefl _ (hμA j)

/-- A real number above every eigenvalue of a Hermitian matrix lies outside its `𝕜`-spectrum. -/
theorem ofReal_notMem_spectrum_of_forall_eigenvalues_lt {μ : ℝ}
    (hμA : ∀ j, hA.eigenvalues j < μ) : (μ : 𝕜) ∉ spectrum 𝕜 A := by
  rw [← RCLike.algebraMap_eq_ofReal, spectrum.algebraMap_mem_iff]
  exact hA.notMem_spectrum_of_forall_eigenvalues_lt hμA

/-- A shifted Hermitian matrix `A - z • 1` is invertible when `z` is not real. -/
theorem isUnit_sub_smul_one_of_im_ne_zero {z : 𝕜} (hz : RCLike.im z ≠ 0) :
    IsUnit (A - z • 1) :=
  isUnit_sub_smul_one_of_notMem_spectrum (hA.notMem_spectrum_of_im_ne_zero hz)

/-- At a real parameter `x`, the resolvent `(A - x • 1)⁻¹` of a Hermitian matrix is Hermitian. -/
theorem isHermitian_inv_sub_ofReal_smul_one (x : ℝ) : (A - (x : 𝕜) • 1)⁻¹.IsHermitian := by
  rw [IsHermitian, hA.conjTranspose_inv_sub_smul_one, RCLike.conj_ofReal]

/-- If `z` has distance at least `δ > 0` from every eigenvalue of a Hermitian matrix, then the
resolvent `(A - z • 1)⁻¹` is a right inverse of `A - z • 1`. The scalar `z` may be real. -/
theorem sub_smul_one_mul_inv_of_forall_le_norm_sub {z : 𝕜} {δ : ℝ} (hδ : 0 < δ)
    (hz : ∀ j, δ ≤ ‖(hA.eigenvalues j : 𝕜) - z‖) : (A - z • 1) * (A - z • 1)⁻¹ = 1 :=
  mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1
    (isUnit_sub_smul_one_of_notMem_spectrum (hA.notMem_spectrum_of_forall_le_norm_sub hδ hz)))

/-- Off the spectrum, the resolvent `(A - z • 1)⁻¹` of a Hermitian matrix multiplies the eigenvector
of the eigenvalue `hA.eigenvalues j` by `(hA.eigenvalues j - z)⁻¹`. -/
theorem inv_sub_smul_one_mulVec_eigenvectorBasis {z : 𝕜} (hz : z ∉ spectrum 𝕜 A) (j : n) :
    (A - z • 1)⁻¹ *ᵥ ⇑(hA.eigenvectorBasis j) =
      ((hA.eigenvalues j : 𝕜) - z)⁻¹ • ⇑(hA.eigenvectorBasis j) := by
  have hu := (isUnit_iff_isUnit_det _).1 (isUnit_sub_smul_one_of_notMem_spectrum hz)
  have hne : (hA.eigenvalues j : 𝕜) - z ≠ 0 :=
    sub_ne_zero.2 (hA.notMem_spectrum_iff_forall_eigenvalues_ne.1 hz j)
  have hv : (A - z • 1) *ᵥ ⇑(hA.eigenvectorBasis j) =
      ((hA.eigenvalues j : 𝕜) - z) • ⇑(hA.eigenvectorBasis j) := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, hA.mulVec_eigenvectorBasis, sub_smul,
      RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  conv_lhs => rw [← inv_smul_smul₀ hne ⇑(hA.eigenvectorBasis j), ← hv, mulVec_smul, mulVec_mulVec,
    nonsing_inv_mul _ hu, one_mulVec]

/-- The first resolvent identity for two Hermitian matrices and two non-real parameters. -/
theorem inv_sub_smul_one_sub_inv_sub_smul_one
    {B : Matrix n n 𝕜} (hB : B.IsHermitian) {z w : 𝕜}
    (hz : RCLike.im z ≠ 0) (hw : RCLike.im w ≠ 0) :
    (A - z • 1)⁻¹ - (B - w • 1)⁻¹ =
      (A - z • 1)⁻¹ * ((B - A) + (z - w) • 1) * (B - w • 1)⁻¹ :=
  Matrix.inv_sub_smul_one_sub_inv_sub_smul_one
    (iff_of_true (hA.isUnit_sub_smul_one_of_im_ne_zero hz)
      (hB.isUnit_sub_smul_one_of_im_ne_zero hw))

/-- The first resolvent identity for a change of spectral parameter. -/
theorem inv_sub_smul_one_sub_inv_sub_smul_one_eq {z w : 𝕜}
    (hz : RCLike.im z ≠ 0) (hw : RCLike.im w ≠ 0) :
    (A - z • 1)⁻¹ - (A - w • 1)⁻¹ =
      (z - w) • ((A - z • 1)⁻¹ * (A - w • 1)⁻¹) :=
  Matrix.inv_sub_smul_one_sub_inv_sub_smul_one_eq
    (iff_of_true (hA.isUnit_sub_smul_one_of_im_ne_zero hz)
      (hA.isUnit_sub_smul_one_of_im_ne_zero hw))

open scoped Matrix.Norms.L2Operator in
/-- **Resolvent bound at a positive distance from the spectrum.** If `z` is at distance at least
`δ > 0` from every eigenvalue of a Hermitian matrix, then the Euclidean operator norm of the
resolvent `(A - z • 1)⁻¹` is at most `δ⁻¹`. The scalar `z` may be real. -/
theorem l2_opNorm_inv_sub_smul_one_le_inv {z : 𝕜} {δ : ℝ} (hδ : 0 < δ)
    (hz : ∀ j, δ ≤ ‖(hA.eigenvalues j : 𝕜) - z‖) : ‖(A - z • 1)⁻¹‖ ≤ δ⁻¹ := by
  rw [hA.l2_opNorm_inv_sub_smul_one (hA.notMem_spectrum_of_forall_le_norm_sub hδ hz)]
  refine (pi_norm_le_iff_of_nonneg (inv_nonneg.2 hδ.le)).2 fun j ↦ ?_
  rw [norm_inv]
  exact inv_anti₀ hδ (hz j)

open scoped Matrix.Norms.L2Operator in
/-- **Resolvent bound.** For a Hermitian matrix and a non-real `z`, the Euclidean operator norm of
the resolvent `(A - z • 1)⁻¹` is at most `|Im z|⁻¹`. -/
theorem l2_opNorm_inv_sub_smul_one_le {z : 𝕜} (hz : RCLike.im z ≠ 0) :
    ‖(A - z • 1)⁻¹‖ ≤ |RCLike.im z|⁻¹ :=
  hA.l2_opNorm_inv_sub_smul_one_le_inv (abs_pos.2 hz) fun j ↦ by
    simpa using RCLike.abs_im_le_norm ((hA.eigenvalues j : 𝕜) - z)

omit hA

section Complex

variable {A B : Matrix n n ℂ}

open scoped Matrix.Norms.L2Operator

/-- The Cayley expression of a Hermitian resolvent has Euclidean operator norm at most one.
The inequality, unlike equality with one, includes the empty matrix. For real `z` the correction
term vanishes. -/
theorem l2_opNorm_one_add_sub_conj_smul_inv_sub_smul_one_le (hA : A.IsHermitian)
    (z : ℂ) : ‖1 + (z - conj z) • (A - z • 1)⁻¹‖ ≤ 1 := by
  rcases eq_or_ne z.im 0 with hz | hz
  · rw [Complex.conj_eq_iff_im.2 hz, sub_self, zero_smul, add_zero]
    exact Matrix.l2_opNorm_one_le
  rw [hA.inv_sub_smul_one_eq_conjStarAlgAut_diagonal
    (hA.notMem_spectrum_of_im_ne_zero hz)]
  simp only [RCLike.ofReal_eq_complex_ofReal]
  have hdiag : 1 + (z - conj z) •
      conjStarAlgAut ℂ _ hA.eigenvectorUnitary
        (diagonal fun i => ((hA.eigenvalues i : ℂ) - z)⁻¹) =
      conjStarAlgAut ℂ _ hA.eigenvectorUnitary
        (1 + (z - conj z) • diagonal fun i => ((hA.eigenvalues i : ℂ) - z)⁻¹) := by
    simp only [map_add, map_one, map_smul]
  rw [hdiag, conjStarAlgAut_apply, ← coe_star]
  simp only [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  rw [← diagonal_smul, ← diagonal_one, diagonal_add, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  simpa only [Pi.smul_apply, smul_eq_mul] using
    (Complex.norm_one_add_sub_conj_mul_inv_ofReal_sub z (hA.eigenvalues i)).le

/-- At a fixed nonreal parameter the difference of two Hermitian resolvents has operator norm
at most `1 / |Im z|`, independently of the size of the perturbation. -/
theorem l2_opNorm_inv_sub_smul_one_sub_le (hA : A.IsHermitian) (hB : B.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) :
    ‖(A - z • 1)⁻¹ - (B - z • 1)⁻¹‖ ≤ |z.im|⁻¹ := by
  have h := (norm_sub_le (1 + (z - conj z) • (A - z • 1)⁻¹)
    (1 + (z - conj z) • (B - z • 1)⁻¹)).trans
      (add_le_add (hA.l2_opNorm_one_add_sub_conj_smul_inv_sub_smul_one_le z)
        (hB.l2_opNorm_one_add_sub_conj_smul_inv_sub_smul_one_le z))
  rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Complex.sub_conj] at h
  have hn : ‖((2 * z.im : ℝ) : ℂ) * Complex.I‖ = 2 * |z.im| := by
    simp [Real.norm_eq_abs]
  rw [hn] at h
  rw [inv_eq_one_div |z.im|, le_div_iff₀ (abs_pos.mpr hz)]
  nlinarith

end Complex

include hA

/-- The **Ward identity** for the resolvent `R = (A - z • 1)⁻¹` of a Hermitian matrix, in
multiplicative form: `Im (R i i) = Im z * ∑ j, ‖R i j‖ ^ 2`. No hypothesis on `z` is needed: when
`A - z • 1` is singular the nonsingular inverse is `0` and both sides vanish. -/
theorem im_inv_sub_smul_one_apply_self (z : 𝕜) (i : n) :
    RCLike.im ((A - z • 1)⁻¹ i i) = RCLike.im z * ∑ j, ‖(A - z • 1)⁻¹ i j‖ ^ 2 := by
  by_cases hu : IsUnit (A - z • 1)
  swap
  · simp [nonsing_inv_apply_not_isUnit _ ((isUnit_iff_isUnit_det _).not.1 hu)]
  have hu' : IsUnit (A - conj z • 1) := by
    simpa [star_eq_conjTranspose, conjTranspose_sub, hA.eq, conjTranspose_smul, RCLike.star_def]
      using hu.star
  -- The first resolvent identity at `z` and `conj z`.
  have hres : (A - z • 1)⁻¹ - (A - z • 1)⁻¹ᴴ = (z - conj z) • ((A - z • 1)⁻¹ * (A - z • 1)⁻¹ᴴ) := by
    rw [hA.conjTranspose_inv_sub_smul_one, inv_sub_inv (iff_of_true hu hu'),
      sub_sub_sub_cancel_left, ← sub_smul, mul_smul_one, smul_mul_assoc]
  have key := congr(RCLike.im ($hres i i))
  simp only [Matrix.sub_apply, Matrix.smul_apply, conjTranspose_apply, Matrix.mul_apply,
    smul_eq_mul, RCLike.star_def,
    RCLike.mul_conj, ← RCLike.ofReal_pow, ← RCLike.ofReal_sum, RCLike.im_mul_ofReal, map_sub,
    RCLike.conj_im] at key
  linarith

/-- Writing `u = (A - z • 1) w` for `w = (A - z • 1)⁻¹ u` turns `uᴴ w` into
`wᴴ A w - conj z * wᴴ w`. If `A - z • 1` is singular, then `w = 0` by the convention for `⁻¹`, and
both sides vanish. -/
private theorem star_dotProduct_inv_sub_smul_one_mulVec_eq (u : n → 𝕜) (z : 𝕜) :
    star u ⬝ᵥ ((A - z • 1)⁻¹ *ᵥ u) =
      star ((A - z • 1)⁻¹ *ᵥ u) ⬝ᵥ (A *ᵥ ((A - z • 1)⁻¹ *ᵥ u)) -
        conj z * (star ((A - z • 1)⁻¹ *ᵥ u) ⬝ᵥ ((A - z • 1)⁻¹ *ᵥ u)) := by
  by_cases hdet : IsUnit (A - z • 1).det
  swap
  · simp [nonsing_inv_apply_not_isUnit _ hdet]
  set w := (A - z • 1)⁻¹ *ᵥ u
  have hA' : (A - z • 1)ᴴ = A - conj z • 1 := by
    simp only [conjTranspose_sub, hA.eq, conjTranspose_smul, conjTranspose_one, RCLike.star_def]
  calc star u ⬝ᵥ w = star ((A - z • 1) *ᵥ w) ⬝ᵥ w := by rw [mulVec_nonsing_inv_mulVec hdet]
    _ = _ := by
      rw [star_mulVec_dotProduct, hA']
      simp only [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]

/-- **The Ward identity in the state `u`.** The imaginary part of the quadratic form
`uᴴ (A - z • 1)⁻¹ u` of the resolvent of a Hermitian matrix is `Im z * ‖(A - z • 1)⁻¹ u‖ ^ 2`. -/
theorem im_star_dotProduct_inv_sub_smul_one_mulVec (u : n → 𝕜) (z : 𝕜) :
    RCLike.im (star u ⬝ᵥ (A - z • 1)⁻¹ *ᵥ u) =
      RCLike.im z * RCLike.re (star ((A - z • 1)⁻¹ *ᵥ u) ⬝ᵥ (A - z • 1)⁻¹ *ᵥ u) := by
  rw [hA.star_dotProduct_inv_sub_smul_one_mulVec_eq u z]
  set w := (A - z • 1)⁻¹ *ᵥ u
  have ha := hA.im_star_dotProduct_mulVec_self w
  have hw := (RCLike.nonneg_iff.mp (dotProduct_star_self_nonneg w)).2
  simp [RCLike.mul_im, ha, hw]

/-- The imaginary part of `z uᴴ R u`, for the resolvent `R = (A - z • 1)⁻¹`, is `Im z` times the
real quadratic form `wᴴ A w` of the vector `w = R u`. If `A - z • 1` is singular, then `R = 0` by
the convention for `⁻¹` and both sides vanish. -/
theorem im_mul_dotProduct_inv_sub_smul_one_mulVec (u : n → 𝕜) (z : 𝕜) :
    RCLike.im (z * (star u ⬝ᵥ ((A - z • 1)⁻¹ *ᵥ u))) =
      RCLike.im z *
        RCLike.re (star ((A - z • 1)⁻¹ *ᵥ u) ⬝ᵥ (A *ᵥ ((A - z • 1)⁻¹ *ᵥ u))) := by
  rw [hA.star_dotProduct_inv_sub_smul_one_mulVec_eq u z, mul_sub, ← mul_assoc, RCLike.mul_conj]
  set w := (A - z • 1)⁻¹ *ᵥ u
  have ha := hA.im_star_dotProduct_mulVec_self w
  have hw := (RCLike.nonneg_iff.mp (dotProduct_star_self_nonneg w)).2
  simp [RCLike.mul_im, ha, hw]

/-- At a real parameter `ρ`, the compressed square `Uᴴ (A - ρ)⁻² U` of the resolvent of a Hermitian
matrix `A` is the Gram matrix of `(A - ρ)⁻¹ U`. -/
theorem conjTranspose_mul_inv_sub_smul_one_mul_self_mul {m : Type*} (U : Matrix n m 𝕜) (ρ : ℝ) :
    Uᴴ * ((A - (ρ : 𝕜) • 1)⁻¹ * (A - (ρ : 𝕜) • 1)⁻¹) * U =
      ((A - (ρ : 𝕜) • 1)⁻¹ * U)ᴴ * ((A - (ρ : 𝕜) • 1)⁻¹ * U) := by
  rw [conjTranspose_mul, (hA.isHermitian_inv_sub_ofReal_smul_one ρ).eq]
  simp only [Matrix.mul_assoc]

open scoped Matrix.Norms.L2Operator in
/-- **A bound from the Ward identity.** For a Hermitian matrix `A`, the squared norm of
`(A - z)⁻¹ U` times `|Im z|` is at most the norm of the compressed resolvent `Uᴴ (A - z)⁻¹ U`. -/
theorem abs_im_mul_l2_opNorm_inv_sub_smul_one_mul_sq_le {m : Type*} [Fintype m] [DecidableEq m]
    (U : Matrix n m 𝕜) (z : 𝕜) :
    |RCLike.im z| * ‖(A - z • 1)⁻¹ * U‖ ^ 2 ≤ ‖Uᴴ * (A - z • 1)⁻¹ * U‖ := by
  by_cases hz : RCLike.im z = 0
  · rw [hz, abs_zero, zero_mul]
    exact norm_nonneg _
  have hz' : RCLike.im (conj z) ≠ 0 := by simpa using hz
  have hres := hA.inv_sub_smul_one_sub_inv_sub_smul_one_eq hz' hz
  rw [← hA.conjTranspose_inv_sub_smul_one] at hres
  have h : (Uᴴ * (A - z • 1)⁻¹ * U)ᴴ - Uᴴ * (A - z • 1)⁻¹ * U =
      (conj z - z) • (((A - z • 1)⁻¹ * U)ᴴ * ((A - z • 1)⁻¹ * U)) :=
    calc
      _ = Uᴴ * ((A - z • 1)⁻¹ᴴ - (A - z • 1)⁻¹) * U := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_assoc]
      _ = _ := by
        simp only [hres, conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  have him : 2 * |RCLike.im z| ≤ ‖conj z - z‖ := by
    have hz₂ : |RCLike.im (conj z - z)| = 2 * |RCLike.im z| := by
      simp [← neg_add', ← two_mul, abs_mul]
    exact hz₂ ▸ RCLike.abs_im_le_norm _
  have hnorm := norm_sub_le (Uᴴ * (A - z • 1)⁻¹ * U)ᴴ (Uᴴ * (A - z • 1)⁻¹ * U)
  simp only [h, norm_smul, l2_opNorm_conjTranspose_mul_self, l2_opNorm_conjTranspose, ← sq] at hnorm
  linarith [mul_le_mul_of_nonneg_right him (sq_nonneg ‖(A - z • 1)⁻¹ * U‖)]

/-- **Ward identity.** For a Hermitian matrix and a non-real `z`, the squared moduli of the entries
in a row of the resolvent `R = (A - z • 1)⁻¹` sum to `Im (R i i) / Im z`. -/
theorem sum_norm_inv_sub_smul_one_apply_sq {z : 𝕜} (hz : RCLike.im z ≠ 0) (i : n) :
    ∑ j, ‖(A - z • 1)⁻¹ i j‖ ^ 2 = RCLike.im ((A - z • 1)⁻¹ i i) / RCLike.im z := by
  rw [hA.im_inv_sub_smul_one_apply_self, mul_div_cancel_left₀ _ hz]

/-- The diagonal entries of the resolvent of a Hermitian matrix lie in the upper half-plane when
`z` does. -/
theorem im_inv_sub_smul_one_apply_self_pos {z : 𝕜} (hz : 0 < RCLike.im z) (i : n) :
    0 < RCLike.im ((A - z • 1)⁻¹ i i) := by
  rw [hA.im_inv_sub_smul_one_apply_self]
  refine mul_pos hz <| (Finset.sum_nonneg fun j _ => by positivity).lt_of_ne' fun h => ?_
  -- Otherwise row `i` of the resolvent vanishes, contradicting `(R * (A - z • 1)) i i = 1`.
  have hrow : ∀ j, (A - z • 1)⁻¹ i j = 0 := fun j => by
    simpa using (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by positivity).1 h j
      (Finset.mem_univ j)
  have h1 := congrFun (congrFun (nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1
    (hA.isUnit_sub_smul_one_of_im_ne_zero hz.ne'))) i) i
  simp [Matrix.mul_apply, hrow] at h1

end Matrix.IsHermitian

/-- The square of a nonreal scalar lies outside the spectrum of a positive semidefinite
matrix. -/
theorem Matrix.PosSemidef.sq_notMem_spectrum_of_im_ne_zero {n 𝕜 : Type*} [Fintype n]
    [DecidableEq n] [RCLike 𝕜] {A : Matrix n n 𝕜} (hA : A.PosSemidef) {z : 𝕜}
    (hz : RCLike.im z ≠ 0) : z ^ 2 ∉ spectrum 𝕜 A := by
  rw [hA.isHermitian.spectrum_eq_image_range]
  rintro ⟨_, ⟨i, rfl⟩, hi⟩
  let f := TauCeti.toComplexStarAlgHom 𝕜
  have hf (r : ℝ) : f (r : 𝕜) = (r : ℂ) := f.commutes r
  have heq : (hA.isHermitian.eigenvalues i : ℂ) = f z ^ 2 := by
    simpa only [map_pow, hf] using congrArg f hi
  have hnonneg := Complex.zero_le_real.mpr (hA.eigenvalues_nonneg i)
  rw [heq] at hnonneg
  exact hz (by simpa [f] using Complex.sq_nonneg_iff.mp hnonneg)

/-- The resolvent of a continuous Hermitian matrix family is continuous at a
fixed nonreal spectral parameter. -/
theorem Continuous.matrix_inv_sub_smul_one {X n 𝕜 : Type*} [TopologicalSpace X]
    [Fintype n] [DecidableEq n] [RCLike 𝕜] {A : X → Matrix n n 𝕜}
    (hc : Continuous A) (hA : ∀ x, (A x).IsHermitian)
    {z : 𝕜} (hz : RCLike.im z ≠ 0) :
    Continuous (fun x ↦ (A x - z • 1)⁻¹) :=
  (hc.sub continuous_const).matrix_inv fun x ↦
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
      ((hA x).isUnit_sub_smul_one_of_im_ne_zero hz))
