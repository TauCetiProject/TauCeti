/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.DetDescent
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse

/-!
# Real matrices as complex matrices

A real matrix `N` is viewed as a complex matrix through the entrywise coercion
`N.map ((↑) : ℝ → ℂ)`. This file records that a real orthogonal matrix is unitary, a real
symmetric matrix Hermitian and a real positive definite matrix positive definite as a complex
matrix, that the determinant does not change, and how the real Gram matrix `Re (Mᴴ M)` of the
columns of a complex matrix `M` behaves: it transforms by congruence under a real change of basis,
and it is positive definite when `Mᴴ M` is, in particular when `M` has independent columns. The
imaginary part `Im (Mᴴ M)`, the matrix of the symplectic form `Im ⟪·, ·⟫` on the columns,
transforms by the same congruence. For a symmetric complex matrix `Ω`, the imaginary part is
`Im Ω = (Ω - Ωᴴ) / 2i`, and the purely imaginary scalar matrix `i·1` has `(i·1)ᴴ = -(i·1)`. The
real and imaginary parts `X` and `Y` of a matrix `X + i Y` with real Gram matrix, in particular of
a unitary matrix, satisfy `Xᵀ Y = Yᵀ X`, and if `X + i Y` is invertible then so is `X + s Y` for
some real `s`.

## Main results

* `Matrix.trace_eq_re_sum_roots_charpoly_map_ofReal` gives the real trace as the
  real part of the sum of the complex roots of the characteristic polynomial.
* `Matrix.map_ofReal_mul_transpose_map_ofReal_eq_one`: an orthogonal real matrix `O` satisfies
  `O Oᵀ = 1` as a complex matrix.
* `Matrix.map_ofReal_mem_unitaryGroup`: an orthogonal real matrix is unitary.
* `Matrix.conjTranspose_map_ofReal` and `Matrix.conjTranspose_map_ofReal_transpose`: on real
  matrices the complex adjoint acts as the transpose.
* `Matrix.transpose_mul_eq_transpose_mul_of_conjTranspose_mul_self_eq`,
  `Matrix.transpose_mul_eq_transpose_mul_of_mem_unitaryGroup`: the real and imaginary parts of a
  frame `X + i Y` with real Gram matrix `(X + i Y)ᴴ (X + i Y)`, for instance a unitary frame,
  satisfy `Xᵀ Y = Yᵀ X`, so the frame spans a Lagrangian.
* `Matrix.IsHermitian.map_ofReal`: a real symmetric matrix is Hermitian.
* `Matrix.IsHermitian.map_re_map_ofReal`: a Hermitian symmetric complex matrix is real.
* `Matrix.map_im_map_ofReal_of_transpose_eq`: for a symmetric complex matrix `Ω`, the complex
  matrix of `Im Ω` is `(Ω - Ωᴴ) / 2i`.
* `Matrix.conjTranspose_I_smul_one`: the conjugate transpose of `i·1` is `-(i·1)`.
* `Matrix.I_smul_add_mul_neg_I_smul_add`: if `C Dᵀ = D Cᵀ`, then
  `(C i + D)(-Cᵀ i + Dᵀ) = C Cᵀ + D Dᵀ`.
* `Matrix.spectrum_map_algebraMap_diagonal`: the complex spectrum of a real diagonal matrix is the
  set of its diagonal entries.
* `Matrix.map_ofReal_injective` and `Matrix.map_ofReal_pow` give injectivity and preservation
  of powers for the entrywise coercion.
* `Matrix.map_ofReal_mul`, `Matrix.map_ofReal_mulVec`, `Matrix.map_ofReal_one`,
  `Matrix.trace_map_ofReal`: the entrywise coercion is multiplicative, commutes with `mulVec`,
  preserves the identity and commutes with the trace.
* `Matrix.GeneralLinearGroup.coe_map_ofRealHom`: the image of `k ∈ GL(n, ℝ)` in `GL(n, ℂ)` has the
  entrywise coercion of `k` as its matrix.
* `Matrix.commute_map_ofReal_iff`: a complex matrix commutes with a real one exactly when its real
  and imaginary parts do.
* `Matrix.map_ofReal_mulVec_map_ofReal_mulVec`: acting on a complex vector by two complexified
  real matrices in turn is acting by the complexification of their product.
* `Matrix.mulVec_re`, `Matrix.mulVec_im`: a real matrix acts on the real and imaginary parts of a
  complex vector separately.
* `Matrix.map_ofReal_mulVec_eq_smul_iff`: the eigenvector equation of a real matrix for a complex
  eigenvalue, in terms of the real and imaginary parts of the vector.
* `Matrix.norm_re_map_ofReal_mulVec_le`: for the `L∞` operator norm, a real matrix `A` scales the
  sup norm of the real parts of a complex vector by at most `‖A‖`.
* `Matrix.exists_norm_le_mul_norm_map_ofReal_mulVec`: the complexification of an injective real
  matrix `A` satisfies `‖z‖ ≤ c ‖A *ᵥ z‖` for some constant `c`.
* `Matrix.im_dotProduct_map_ofReal_mulVec_star`: the imaginary part of `zᵀ X (conj w)` for a real
  matrix `X`, in terms of the real and imaginary parts of `z` and `w`.
* `Matrix.isUnit_map_ofReal_iff`: a real matrix is invertible exactly when it is invertible as a
  complex matrix.
* `Matrix.det_map_ofReal`: the determinant of a real matrix is unchanged as a complex matrix.
* `Matrix.exists_det_add_smul_ne_zero`: if `X + i Y` is invertible, with `X` and `Y` real, then
  so is `X + s Y` for some real `s`.
* `Matrix.det_ne_zero_of_forall_eq_mul_ofReal`: a nonzero complex multiple of a real matrix with
  nonzero determinant has nonzero determinant.
* `Matrix.map_re_conjTranspose_mul_self_mul_map_ofReal`: the real Gram matrix of `M N` for a real
  matrix `N` is `Nᵀ Re (Mᴴ M) N`.
* `Matrix.map_im_conjTranspose_mul_self_mul_map_ofReal`: likewise, the imaginary part of the Gram
  matrix of `M N` is `Nᵀ Im (Mᴴ M) N`.
* `Matrix.PosDef.map_re`: the real part of a positive definite complex matrix is positive
  definite.
* `Matrix.dotProduct_map_ofReal_mulVec`: the complex quadratic form of a real symmetric matrix at
  `a + i b` is `aᵀ Y a + bᵀ Y b`.
* `Matrix.PosDef.map_ofReal`: a real positive definite matrix is positive definite as a complex
  matrix.
* `TauCeti.Matrix.posDef_map_ofReal_iff`: positive definiteness over `ℝ` and over `ℂ` agree,
  for any index type.
* `Matrix.PosDef.map_re_conjTranspose_mul_self`: the real Gram matrix of a complex matrix with
  independent columns is positive definite.
* `Matrix.PosSemidef.map_re`: the real part of a positive semidefinite complex matrix, over any
  index type, is positive semidefinite.
* `Matrix.PosSemidef.map_ofReal`: a real positive semidefinite matrix, over any index type, is
  positive semidefinite as a complex matrix.
-/

public section

open scoped ComplexOrder

namespace Matrix

variable {l m n : Type*}

/-- The entrywise coercion of real matrices to complex matrices is multiplicative. -/
@[simp]
theorem map_ofReal_mul [Fintype m] (X : Matrix l m ℝ) (Y : Matrix m n ℝ) :
    (X * Y).map ((↑) : ℝ → ℂ) = X.map (↑) * Y.map (↑) :=
  Matrix.map_mul (f := Complex.ofRealHom)

/-- The entrywise coercion of the real identity matrix is the complex identity matrix. -/
theorem map_ofReal_one [DecidableEq n] : (1 : Matrix n n ℝ).map ((↑) : ℝ → ℂ) = 1 :=
  Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one

/-- The entrywise coercion of a real matrix preserves powers. -/
@[simp] theorem map_ofReal_pow [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) (k : ℕ) :
    (M ^ k).map ((↑) : ℝ → ℂ) = M.map ((↑) : ℝ → ℂ) ^ k :=
  map_pow Complex.ofRealHom.mapMatrix M k

/-- The matrix of the image of `k ∈ GL(n, ℝ)` in `GL(n, ℂ)` is the entrywise coercion of the matrix
of `k`. -/
theorem GeneralLinearGroup.coe_map_ofRealHom [Fintype n] [DecidableEq n] (k : GL n ℝ) :
    ((GeneralLinearGroup.map Complex.ofRealHom k : GL n ℂ) : Matrix n n ℂ) =
      (k : Matrix n n ℝ).map ((↑) : ℝ → ℂ) := by
  rw [GeneralLinearGroup.val_map_apply, funext Complex.ofRealHom_eq_coe]

/-- A complex matrix commutes with a real one if and only if its entrywise real and imaginary parts
do. -/
theorem commute_map_ofReal_iff [Fintype n] {Z : Matrix n n ℂ} {A : Matrix n n ℝ} :
    Commute Z (A.map ((↑) : ℝ → ℂ)) ↔
      Commute (Z.map Complex.re) A ∧ Commute (Z.map Complex.im) A := by
  simp only [commute_iff_eq, ← Matrix.ext_iff, Matrix.mul_apply, map_apply, Complex.ext_iff,
    Complex.re_sum, Complex.im_sum, Complex.re_mul_ofReal, Complex.im_mul_ofReal,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, forall_and]

/-- The complex spectrum of a real diagonal matrix is the set of its diagonal entries. -/
theorem spectrum_map_algebraMap_diagonal [Fintype n] [DecidableEq n] (d : n → ℝ) :
    spectrum ℂ ((diagonal d).map (algebraMap ℝ ℂ)) = Set.range fun i ↦ (d i : ℂ) := by
  rw [diagonal_map (map_zero _), spectrum_diagonal, Complex.coe_algebraMap]

/-- Two real matrices are equal if their complex images are equal. -/
theorem map_ofReal_injective :
    Function.Injective (fun M : Matrix m n ℝ ↦ M.map ((↑) : ℝ → ℂ)) :=
  Matrix.map_injective Complex.ofReal_injective

/-- The complex image `O` of an orthogonal real matrix `O` satisfies `O Oᵀ = 1`. -/
theorem map_ofReal_mul_transpose_map_ofReal_eq_one [Fintype n] [DecidableEq n] {O : Matrix n n ℝ}
    (hO : O ∈ orthogonalGroup n ℝ) : O.map ((↑) : ℝ → ℂ) * (O.map ((↑) : ℝ → ℂ))ᵀ = 1 := by
  rw [← transpose_map, ← map_ofReal_mul, (mem_orthogonalGroup_iff _ _).1 hO, map_ofReal_one]

/-- An orthogonal real matrix is unitary as a complex matrix. -/
theorem map_ofReal_mem_unitaryGroup [Fintype n] [DecidableEq n] {O : Matrix n n ℝ}
    (hO : O ∈ orthogonalGroup n ℝ) : O.map ((↑) : ℝ → ℂ) ∈ unitaryGroup n ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose,
    ← conjTranspose_map _ fun _ ↦ (Complex.conj_ofReal _).symm,
    conjTranspose_eq_transpose_of_trivial, transpose_map]
  exact map_ofReal_mul_transpose_map_ofReal_eq_one hO

/-- A real matrix, viewed as a complex matrix, has `Xᴴ = Xᵀ`. -/
@[simp]
theorem conjTranspose_map_ofReal (X : Matrix m n ℝ) :
    (X.map ((↑) : ℝ → ℂ))ᴴ = (X.map ((↑) : ℝ → ℂ))ᵀ := by
  ext i j
  simp

/-- The complex adjoint of a real transpose recovers the original matrix. -/
@[simp high]
theorem conjTranspose_map_ofReal_transpose (X : Matrix m n ℝ) :
    (Xᵀ.map ((↑) : ℝ → ℂ))ᴴ = X.map ((↑) : ℝ → ℂ) := by
  rw [conjTranspose_map_ofReal, ← transpose_map, transpose_transpose]

/-- **A frame with real Gram matrix spans a Lagrangian.** If the Gram matrix `(X + i Y)ᴴ (X + i Y)`
of the columns of `X + i Y`, with `X` and `Y` real, is real, then `Xᵀ Y = Yᵀ X`: the imaginary part
of the Gram matrix is `Xᵀ Y - Yᵀ X`. -/
theorem transpose_mul_eq_transpose_mul_of_conjTranspose_mul_self_eq [Fintype n]
    {X Y N : Matrix n n ℝ}
    (h : (X.map ((↑) : ℝ → ℂ) + Complex.I • Y.map ((↑) : ℝ → ℂ))ᴴ *
      (X.map ((↑) : ℝ → ℂ) + Complex.I • Y.map ((↑) : ℝ → ℂ)) = N.map (↑)) :
    Xᵀ * Y = Yᵀ * X := by
  ext i j
  have h₂ := congrArg Complex.im (congrFun (congrFun h i) j)
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.map_apply, Complex.im_sum, Complex.ofReal_im] at h₂
  simp only [Matrix.mul_apply, transpose_apply]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  simpa [Complex.mul_im, sub_eq_add_neg] using h₂

/-- **A unitary frame spans a Lagrangian.** If `X + i Y` is unitary, with `X` and `Y` real, then
`Xᵀ Y = Yᵀ X`. -/
theorem transpose_mul_eq_transpose_mul_of_mem_unitaryGroup [Fintype n] [DecidableEq n]
    {X Y : Matrix n n ℝ}
    (h : X.map ((↑) : ℝ → ℂ) + Complex.I • Y.map ((↑) : ℝ → ℂ) ∈ unitaryGroup n ℂ) :
    Xᵀ * Y = Yᵀ * X :=
  transpose_mul_eq_transpose_mul_of_conjTranspose_mul_self_eq (N := 1) <| by
    rw [map_ofReal_one, ← star_eq_conjTranspose]
    exact mem_unitaryGroup_iff'.1 h

/-- A real symmetric matrix is Hermitian as a complex matrix. -/
theorem IsHermitian.map_ofReal {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    (A.map ((↑) : ℝ → ℂ)).IsHermitian :=
  hA.map _ fun _ ↦ by simp

/-- A Hermitian complex matrix that is also symmetric has real entries: it is the complex matrix
of its real part. -/
theorem IsHermitian.map_re_map_ofReal {A : Matrix n n ℂ} (hA : A.IsHermitian) (hT : Aᵀ = A) :
    (A.map Complex.re).map ((↑) : ℝ → ℂ) = A := by
  ext i j
  exact Complex.conj_eq_iff_re.1 ((hA.apply j i).trans (congrFun (congrFun hT i) j))

/-- For a symmetric complex matrix `Ω`, the complex matrix of `Im Ω` is `(Ω - Ωᴴ) / 2i`. -/
theorem map_im_map_ofReal_of_transpose_eq {Ω : Matrix n n ℂ} (h : Ωᵀ = Ω) :
    (Ω.map Complex.im).map ((↑) : ℝ → ℂ) = (2 * Complex.I)⁻¹ • (Ω - Ωᴴ) := by
  ext i j
  have hij : Ω j i = Ω i j := by simpa using congrFun (congrFun h i) j
  simp [hij, Complex.ext_iff, Complex.sub_conj]

/-- The conjugate transpose of `i·1` is `-(i·1)`. -/
theorem conjTranspose_I_smul_one [DecidableEq n] :
    (Complex.I • (1 : Matrix n n ℂ))ᴴ = -(Complex.I • 1) := by
  rw [conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_I, neg_smul]

/-- For complex matrices with `C Dᵀ = D Cᵀ`, `(C i + D)(-Cᵀ i + Dᵀ) = C Cᵀ + D Dᵀ`. For real `C`
and `D` the left-hand side is `(C i + D)(C i + D)ᴴ`. -/
theorem I_smul_add_mul_neg_I_smul_add [Fintype n] {C D : Matrix n n ℂ} (h : C * Dᵀ = D * Cᵀ) :
    (Complex.I • C + D) * (-Complex.I • Cᵀ + Dᵀ) = C * Cᵀ + D * Dᵀ := by
  calc (Complex.I • C + D) * (-Complex.I • Cᵀ + Dᵀ) =
        (Complex.I * -Complex.I) • (C * Cᵀ) + Complex.I • (C * Dᵀ) + (-Complex.I) • (D * Cᵀ) +
          D * Dᵀ := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
          smul_smul]
        module
    _ = C * Cᵀ + D * Dᵀ := by
        rw [h, mul_neg, Complex.I_mul_I, neg_neg, one_smul, neg_smul]
        abel

/-- The entrywise coercion of real matrices to complex matrices commutes with `mulVec`. -/
@[simp]
theorem map_ofReal_mulVec [Fintype n] (X : Matrix m n ℝ) (z : n → ℝ) :
    X.map ((↑) : ℝ → ℂ) *ᵥ (fun i ↦ (z i : ℂ)) = fun i ↦ ((X *ᵥ z) i : ℂ) :=
  funext fun i ↦ (RingHom.map_mulVec Complex.ofRealHom X z i).symm

/-- Applying the complexifications of two real matrices in turn is applying the complexification
of their product. -/
theorem map_ofReal_mulVec_map_ofReal_mulVec [Fintype m] [Fintype n] (X : Matrix l m ℝ)
    (Y : Matrix m n ℝ) (z : n → ℂ) :
    X.map (↑) *ᵥ (Y.map (↑) *ᵥ z) = (X * Y).map ((↑) : ℝ → ℂ) *ᵥ z := by
  rw [mulVec_mulVec, map_ofReal_mul]

/-- A real matrix sends the real parts of a complex vector `z` to the real parts of its image
`X z`, with `X` viewed as a complex matrix. -/
theorem mulVec_re [Fintype n] (X : Matrix m n ℝ) (z : n → ℂ) :
    X *ᵥ (fun j ↦ (z j).re) = fun i ↦ ((X.map ((↑) : ℝ → ℂ) *ᵥ z) i).re := by
  ext i
  simp [mulVec, dotProduct, Complex.re_sum]

/-- A real matrix sends the imaginary parts of a complex vector `z` to the imaginary parts of its
image `X z`, with `X` viewed as a complex matrix. -/
theorem mulVec_im [Fintype n] (X : Matrix m n ℝ) (z : n → ℂ) :
    X *ᵥ (fun j ↦ (z j).im) = fun i ↦ ((X.map ((↑) : ℝ → ℂ) *ᵥ z) i).im := by
  ext i
  simp [mulVec, dotProduct, Complex.im_sum]

/-- A complex vector `v + i w` satisfies the eigenvector equation of a real matrix `X` for `μ`
exactly when `X v = re μ • v - im μ • w` and `X w = re μ • w + im μ • v`. -/
theorem map_ofReal_mulVec_eq_smul_iff [Fintype n] {X : Matrix n n ℝ} {μ : ℂ} {z : n → ℂ} :
    X.map ((↑) : ℝ → ℂ) *ᵥ z = μ • z ↔
      X *ᵥ (fun j ↦ (z j).re) = μ.re • (fun j ↦ (z j).re) - μ.im • (fun j ↦ (z j).im) ∧
      X *ᵥ (fun j ↦ (z j).im) = μ.re • (fun j ↦ (z j).im) + μ.im • (fun j ↦ (z j).re) := by
  simp [mulVec_re, mulVec_im, funext_iff, Complex.ext_iff, forall_and]

section linftyOp

open scoped Matrix.Norms.Operator

/-- The complexification `z ↦ A *ᵥ z` of a real matrix `A` sends the vertical strip of width `M`
into the vertical strip of width `‖A‖ M`, for the `L∞` operator norm of `A`: the real part of
`A *ᵥ z` is `A` applied to the real part of `z` (`Matrix.mulVec_re`). -/
theorem norm_re_map_ofReal_mulVec_le [Fintype m] [Fintype n] (A : Matrix m n ℝ) {z : n → ℂ}
    {M : ℝ} (hz : ‖fun i ↦ (z i).re‖ ≤ M) : ‖fun k ↦ (A.map (↑) *ᵥ z) k |>.re‖ ≤ ‖A‖ * M := by
  rw [← mulVec_re]
  exact (linfty_opNorm_mulVec A _).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg A))

/-- The complexification `z ↦ A *ᵥ z` of a real matrix `A` whose linear map is injective is
bounded below: there is `c ≥ 0` with `‖z‖ ≤ c ‖A *ᵥ z‖` for the sup norms. A left inverse `B` of
`A` stays a left inverse after complexification, and `c` is the `L∞` operator norm of `B`. -/
theorem exists_norm_le_mul_norm_map_ofReal_mulVec [Fintype m] [Fintype n] {A : Matrix m n ℝ}
    (hA : Function.Injective A.mulVec) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ z : n → ℂ, ‖z‖ ≤ c * ‖A.map ((↑) : ℝ → ℂ) *ᵥ z‖ := by
  classical
  obtain ⟨g, hg⟩ := A.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hA)
  have hBA : LinearMap.toMatrix' g * A = 1 := by
    have := LinearMap.toMatrix'_comp g A.mulVecLin
    rwa [hg, LinearMap.toMatrix'_id, toMatrix'_mulVecLin, eq_comm] at this
  refine ⟨‖(LinearMap.toMatrix' g).map ((↑) : ℝ → ℂ)‖, norm_nonneg _, fun z ↦ ?_⟩
  have h := linfty_opNorm_mulVec ((LinearMap.toMatrix' g).map ((↑) : ℝ → ℂ)) (A.map (↑) *ᵥ z)
  rwa [map_ofReal_mulVec_map_ofReal_mulVec, hBA, map_ofReal_one, one_mulVec] at h

end linftyOp

/-- For a real matrix `X` and complex vectors `z = x + i y` and `w = u + i v`, the imaginary part
of the sesquilinear expression `zᵀ X (conj w)` is `yᵀ X u - xᵀ X v`. -/
theorem im_dotProduct_map_ofReal_mulVec_star [Fintype m] [Fintype n] (X : Matrix m n ℝ)
    (z : m → ℂ) (w : n → ℂ) :
    (z ⬝ᵥ (X.map ((↑) : ℝ → ℂ) *ᵥ star w)).im =
      (fun i ↦ (z i).im) ⬝ᵥ (X *ᵥ fun i ↦ (w i).re) -
        (fun i ↦ (z i).re) ⬝ᵥ (X *ᵥ fun i ↦ (w i).im) := by
  simp only [dotProduct, mulVec, Complex.im_sum, Complex.mul_im, map_apply,
    Complex.ofReal_re, Complex.ofReal_im, Pi.star_apply, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.mul_re, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The trace of a real matrix, viewed as a complex matrix, is the coercion of its trace. -/
@[simp]
theorem trace_map_ofReal [Fintype n] (X : Matrix n n ℝ) :
    trace (X.map ((↑) : ℝ → ℂ)) = ((trace X : ℝ) : ℂ) :=
  (AddMonoidHom.map_trace Complex.ofRealHom X).symm

/-- The trace of a real matrix is the real part of the sum of its complex roots. -/
theorem trace_eq_re_sum_roots_charpoly_map_ofReal [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) :
    A.trace = (A.map ((↑) : ℝ → ℂ)).charpoly.roots.sum.re := by
  rw [← Matrix.trace_eq_sum_roots_charpoly, trace_map_ofReal, Complex.ofReal_re]

/-- A real square matrix is invertible exactly when it is invertible as a complex matrix: the
case `ℝ → ℂ` of `Matrix.isUnit_map_iff`. -/
@[simp]
theorem isUnit_map_ofReal_iff [Fintype n] [DecidableEq n] {M : Matrix n n ℝ} :
    IsUnit (M.map ((↑) : ℝ → ℂ)) ↔ IsUnit M :=
  isUnit_map_iff Complex.ofRealHom M

/-- The determinant of the complex image of a real matrix is the image of its determinant. -/
@[simp]
theorem det_map_ofReal [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) :
    (M.map ((↑) : ℝ → ℂ)).det = M.det :=
  (Complex.ofRealHom.map_det M).symm

/-- For real matrices `X` and `Y` with `X + i Y` invertible, `X + s Y` is invertible for some real
`s`: `det (X + s Y)` is a polynomial in `s` that does not vanish at `s = i`. -/
theorem exists_det_add_smul_ne_zero [Fintype n] [DecidableEq n] {X Y : Matrix n n ℝ}
    (h : (X.map ((↑) : ℝ → ℂ) + Complex.I • Y.map ((↑) : ℝ → ℂ)).det ≠ 0) :
    ∃ s : ℝ, (X + s • Y).det ≠ 0 := by
  let p : Polynomial ℝ :=
    (X.map (Polynomial.C (R := ℝ)) + (Polynomial.X : Polynomial ℝ) • Y.map Polynomial.C).det
  have heval (s : ℝ) : p.eval s = (X + s • Y).det := by
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp [mul_comm (Y i j)]
  have haeval : Polynomial.aeval Complex.I p =
      (X.map ((↑) : ℝ → ℂ) + Complex.I • Y.map ((↑) : ℝ → ℂ)).det := by
    rw [← AlgHom.coe_toRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp [mul_comm _ Complex.I]
  by_contra hcon
  simp only [ne_eq, not_exists, not_not] at hcon
  have hp : p = 0 := Polynomial.funext fun s ↦ by rw [heval, hcon, Polynomial.eval_zero]
  exact h (by rw [← haeval, hp, map_zero])

/-- A complex matrix whose entries are `c ≠ 0` times those of a real matrix with nonzero
determinant has nonzero determinant. -/
theorem det_ne_zero_of_forall_eq_mul_ofReal [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    {B : Matrix n n ℝ} {c : ℂ} (hc : c ≠ 0) (h : ∀ i j, A i j = c * B i j) (hB : B.det ≠ 0) :
    A.det ≠ 0 := by
  rw [show A = c • B.map ((↑) : ℝ → ℂ) from ext fun i j ↦ by simp [h], det_smul, det_map_ofReal]
  exact mul_ne_zero (pow_ne_zero _ hc) (Complex.ofReal_ne_zero.2 hB)

/-- The real Gram matrix `Re ((M N)ᴴ (M N))` of the columns of `M N`, for a real matrix `N`, is
`Nᵀ Re (Mᴴ M) N`. -/
theorem map_re_conjTranspose_mul_self_mul_map_ofReal [Fintype m] [Fintype n] (M : Matrix m n ℂ)
    (N : Matrix n l ℝ) :
    ((M * N.map ((↑) : ℝ → ℂ))ᴴ * (M * N.map ((↑) : ℝ → ℂ))).map Complex.re =
      Nᵀ * (Mᴴ * M).map Complex.re * N := by
  rw [conjTranspose_mul, ← conjTranspose_map _ fun _ ↦ (Complex.conj_ofReal _).symm,
    conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc, ← Matrix.mul_assoc Mᴴ]
  exact ((map_algebraMap_mul Complex.reLm Nᵀ _).trans
    (congrArg (Nᵀ * ·) (map_mul_algebraMap Complex.reLm N (Mᴴ * M)))).trans
      (Matrix.mul_assoc _ _ _).symm

/-- The imaginary part `Im ((M N)ᴴ (M N))` of the Gram matrix of the columns of `M N`, for a real
matrix `N`, is `Nᵀ Im (Mᴴ M) N`. -/
theorem map_im_conjTranspose_mul_self_mul_map_ofReal [Fintype m] [Fintype n] (M : Matrix m n ℂ)
    (N : Matrix n l ℝ) :
    ((M * N.map ((↑) : ℝ → ℂ))ᴴ * (M * N.map ((↑) : ℝ → ℂ))).map Complex.im =
      Nᵀ * (Mᴴ * M).map Complex.im * N := by
  rw [conjTranspose_mul, ← conjTranspose_map _ fun _ ↦ (Complex.conj_ofReal _).symm,
    conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc, ← Matrix.mul_assoc Mᴴ]
  exact ((map_algebraMap_mul Complex.imLm Nᵀ _).trans
    (congrArg (Nᵀ * ·) (map_mul_algebraMap Complex.imLm N (Mᴴ * M)))).trans
      (Matrix.mul_assoc _ _ _).symm

/-- The real part of a positive definite complex matrix is positive definite. -/
theorem PosDef.map_re [Finite n] {K : Matrix n n ℂ} (hK : K.PosDef) :
    (K.map Complex.re).PosDef := by
  have := Fintype.ofFinite n
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j
    have := congrFun (congrFun hK.1 i) j
    simp only [conjTranspose_apply, RCLike.star_def] at this
    simp only [conjTranspose_apply, map_apply, star_trivial, ← this, Complex.conj_re]
  · set xc : n → ℂ := fun i ↦ (x i : ℂ)
    have hxc : xc ≠ 0 := fun h ↦ hx (funext fun i ↦ by simpa [xc] using congrFun h i)
    have hre : (star xc ⬝ᵥ (K *ᵥ xc)).re = star x ⬝ᵥ (K.map Complex.re *ᵥ x) := by
      simp [xc, dotProduct, mulVec, Complex.re_sum, Finset.mul_sum]
    rw [← hre]
    exact (Complex.pos_iff.1 (hK.dotProduct_mulVec_pos hxc)).1

/-- The complex quadratic form of a real symmetric matrix `Y` at `x = a + i b` is real and equals
`aᵀ Y a + bᵀ Y b`. -/
theorem dotProduct_map_ofReal_mulVec [Fintype n] {Y : Matrix n n ℝ} (hY : Y.IsHermitian)
    (x : n → ℂ) : star x ⬝ᵥ (Y.map ((↑) : ℝ → ℂ) *ᵥ x) =
      (((fun i ↦ (x i).re) ⬝ᵥ (Y *ᵥ fun i ↦ (x i).re) +
        (fun i ↦ (x i).im) ⬝ᵥ (Y *ᵥ fun i ↦ (x i).im) : ℝ) : ℂ) := by
  set a : n → ℝ := fun i ↦ (x i).re
  set b : n → ℝ := fun i ↦ (x i).im
  have hsymm : ∀ i j, Y i j = Y j i := fun i j ↦ by
    simpa using congrFun (congrFun hY.eq j) i
  -- the cross terms cancel by symmetry of `Y`
  have hcross : ∑ i, ∑ j, (a i * Y i j * b j - b i * Y i j * a j) = 0 := by
    simp only [Finset.sum_sub_distrib]
    rw [sub_eq_zero, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [hsymm i j]; ring
  apply Complex.ext
  · simp only [dotProduct, mulVec, Finset.mul_sum, Pi.star_apply, map_apply, Complex.re_sum,
      Complex.ofReal_re, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [a, b, Complex.mul_re, Complex.mul_im]
  · have : (star x ⬝ᵥ (Y.map ((↑) : ℝ → ℂ) *ᵥ x)).im =
        ∑ i, ∑ j, (a i * Y i j * b j - b i * Y i j * a j) := by
      simp only [dotProduct, mulVec, Finset.mul_sum, Pi.star_apply, map_apply, Complex.im_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [RCLike.star_def, Complex.mul_im, Complex.mul_re, Complex.conj_re,
        Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, a, b]
      ring
    rw [this, hcross, Complex.ofReal_im]

/-- A real positive definite matrix is positive definite as a complex matrix: for `x = a + i b`,
`x* Y x = aᵀ Y a + bᵀ Y b`. -/
theorem PosDef.map_ofReal [Finite n] {Y : Matrix n n ℝ} (hY : Y.PosDef) :
    (Y.map ((↑) : ℝ → ℂ)).PosDef := by
  classical
  have := Fintype.ofFinite n
  refine PosDef.of_dotProduct_mulVec_pos hY.isHermitian.map_ofReal fun x hx ↦ ?_
  have hab : (fun i ↦ (x i).re) ≠ 0 ∨ (fun i ↦ (x i).im) ≠ 0 := by
    by_contra! h
    exact hx (funext fun i ↦ Complex.ext (by simpa using congrFun h.1 i)
      (by simpa using congrFun h.2 i))
  rw [dotProduct_map_ofReal_mulVec hY.isHermitian, Complex.zero_lt_real]
  rcases hab with ha | hb
  · exact add_pos_of_pos_of_nonneg (by simpa using hY.dotProduct_mulVec_pos ha)
      (by simpa using hY.posSemidef.dotProduct_mulVec_nonneg _)
  · exact add_pos_of_nonneg_of_pos (by simpa using hY.posSemidef.dotProduct_mulVec_nonneg _)
      (by simpa using hY.dotProduct_mulVec_pos hb)

/-- A real matrix is positive definite exactly when it is positive definite as a complex matrix.
Wendland, *Scattered Data Approximation*, Theorem 6.3. -/
theorem _root_.TauCeti.Matrix.posDef_map_ofReal_iff {A : Matrix n n ℝ} :
    (A.map ((↑) : ℝ → ℂ)).PosDef ↔ A.PosDef := by
  rw [_root_.Matrix.posDef_iff_submatrix_finset, _root_.Matrix.posDef_iff_submatrix_finset]
  refine forall_congr' fun s ↦ ?_
  rw [_root_.Matrix.submatrix_map]
  exact ⟨fun h ↦ by simpa only [_root_.Matrix.map_map, Function.comp_def, Complex.ofReal_re,
    _root_.Matrix.map_id'] using h.map_re,
    fun h ↦ h.map_ofReal⟩

/-- The real Gram matrix `Re (Mᴴ M)` of a complex matrix `M` with linearly independent columns is
positive definite. -/
theorem PosDef.map_re_conjTranspose_mul_self [Fintype m] [Fintype n] (M : Matrix m n ℂ)
    (hM : Function.Injective M.mulVec) : ((Mᴴ * M).map Complex.re).PosDef :=
  (PosDef.conjTranspose_mul_self M hM).map_re

/-- The real part of a positive semidefinite complex matrix is positive semidefinite. The index type
is arbitrary, so this applies to positive-definite kernels on any set. -/
theorem PosSemidef.map_re {K : Matrix n n ℂ} (hK : K.PosSemidef) :
    (K.map Complex.re).PosSemidef := by
  -- Positive semidefiniteness is checked on finite principal submatrices.
  refine posSemidef_iff_submatrix_finset.2 fun s ↦ ?_
  have hs := posSemidef_iff_submatrix_finset.1 hK s
  rw [submatrix_map]
  refine .of_dotProduct_mulVec_nonneg (hs.isHermitian.map _ fun _ ↦ Complex.conj_re _)
    fun x ↦ ?_
  -- The real quadratic form at `x` is the real part of the complex one at `x` viewed in `ℂ`.
  have hre : (star (fun i ↦ (x i : ℂ)) ⬝ᵥ (K.submatrix (↑) (↑) *ᵥ fun i ↦ (x i : ℂ))).re =
      star x ⬝ᵥ ((K.submatrix (↑) (↑)).map Complex.re *ᵥ x) := by
    simp [dotProduct, mulVec, Complex.re_sum, Finset.mul_sum]
  exact hre ▸ (Complex.nonneg_iff.1 (hs.dotProduct_mulVec_nonneg _)).1

/-- A real positive semidefinite matrix is positive semidefinite as a complex matrix. The index
type is arbitrary, so this applies to real positive-definite kernels on any set. -/
theorem PosSemidef.map_ofReal {Y : Matrix n n ℝ} (hY : Y.PosSemidef) :
    (Y.map ((↑) : ℝ → ℂ)).PosSemidef := by
  -- Positive semidefiniteness is checked on finite principal submatrices.
  refine posSemidef_iff_submatrix_finset.2 fun s ↦ ?_
  have hs := posSemidef_iff_submatrix_finset.1 hY s
  rw [submatrix_map]
  refine .of_dotProduct_mulVec_nonneg hs.isHermitian.map_ofReal fun x ↦ ?_
  rw [dotProduct_map_ofReal_mulVec hs.isHermitian, Complex.zero_le_real]
  exact add_nonneg (by simpa using hs.dotProduct_mulVec_nonneg _)
    (by simpa using hs.dotProduct_mulVec_nonneg _)

end Matrix
