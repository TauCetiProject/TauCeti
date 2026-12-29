/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Algebra.Ring.Units
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic

/-!
# Traces and determinant pencils under rectangular congruence

For a rectangular matrix `M`, congruence `A ↦ M * A * Mᵀ` can be moved across a trace pairing
or a determinant pencil `det (1 + c • (B * _))` by congruating the test matrix `B` with the
transpose instead. These identities transport Wishart trace transforms along congruence. The file
also records the scalar regrouping that produces a congruence in the first place: expanding the
two weights of a doubly indexed family along the rows of `M` replaces the weight matrix by its
congruate. The basis substitution `r ↦ r + a + b` has determinant one when `r` differs
from `a` and `b`; its action on a bilinear form is computed entrywise below. Congruence by a
product, twisted entrywise by a ring endomorphism `σ` as for sesquilinear forms, is congruence by
one factor after the other.

## Main results

* `Matrix.trace_mul_congruence` — `trace (B * (M * A * Mᵀ)) = trace ((Mᵀ * B * M) * A)`.
* `Matrix.sum_sum_smul_congruence` — expanding the weights of `∑ x y, A x y • T x y` along the
  rows of `M` congruates `A`.
* `Matrix.det_one_add_smul_transpose_mul_mul`,
  `Matrix.det_one_sub_smul_transpose_mul_mul` — the corresponding determinant pencil identities,
  instances of the Weinstein--Aronszajn identity `Matrix.det_one_add_mul_comm`.
* `Matrix.submatrix_one_mul_mul_submatrix_one` — congruence by a selection matrix is the
  corresponding submatrix.
* `Matrix.det_one_add_vecMulVec_single_add_single` and
  `Matrix.one_add_vecMulVec_single_add_single_mul_mul_transpose_apply` — the determinant and
  entries of congruence under the basis substitution `r ↦ r + a + b`.
* `Matrix.transpose_map_mul_mul_mul` — `((M N) ^ σ)ᵀ Q (M N) = (N ^ σ)ᵀ ((M ^ σ)ᵀ Q M) N`.
* `Matrix.det_transpose_map_mul_mul_mul` — for a ring endomorphism `σ` of a commutative ring, the
  change of basis `det (((k C) ^ σ)ᵀ J (k C)) = σ (det C) * det ((k ^ σ)ᵀ J k) * det C`.
* `Matrix.det_star_mul_map_mul`: for a square matrix `g` over a commutative star ring and a ring
  homomorphism `f`, the congruence determinant `det (g* f(J) g) = det g · conj(det g) · f(det J)`.
* `Matrix.det_conjTranspose_fromCols_mul_mul_add_fromBlocks`: over a commutative star ring, a
  change of basis `k ↦ k C` in a Gram matrix `(k | p)ᴴ J (k | p)` with an added block multiplies
  its determinant by `star (det C) · det C`.
* `Matrix.transpose_map_transpose_map_mul_mul` — for an involutive non-unital ring endomorphism `σ`
  of a commutative non-unital semiring, the twisted transpose of `(X ^ σ)ᵀ J Y` is
  `(Y ^ σ)ᵀ (J ^ σ)ᵀ X`.
* `Matrix.mul_mul_transpose_apply` — entrywise expansion of `(P * M * Qᵀ) i j` as a double sum.
* `Matrix.mul_mul_mul_transpose_sub_mul_smul` and
  `Matrix.mul_mul_transpose_sub_smul_of_mul_eq_one`: the similitude defect
  `f(X, r) = X D Xᵀ - r D` of a product and of a left inverse, the identities behind closure of
  similitude groups under multiplication and inversion.
* `Matrix.isUnit_det_transpose_mul_mul`: congruence by an invertible matrix keeps a matrix
  invertible.
* `Matrix.invertibleMulMulTranspose`: the instance making the congruate `V * F * Vᵀ` invertible
  when `V` and `F` are.
* `Matrix.mul_mul_transpose_eq_smul_iff`: for invertible `C` and a unit `r`, `M C Mᵀ = r C`
  exactly when `Mᵀ C⁻¹ M = r C⁻¹`, comparing the row and column conventions for similitudes.
* `Matrix.transpose_inv_eq_smul_iff`: an invertible matrix satisfies `Cᵀ = ε C` exactly when its
  inverse does.
* `Matrix.transpose_mul_mul_eq_smul_of_mul_mul_transpose_eq_smul`: for a form with `J * J = -1`,
  a similitude `M J Mᵀ = r J` with unit multiplier satisfies `Mᵀ J M = r J`.
* `TauCeti.transpose_smul_transpose_inv_mul_inv_mul_eq_smul`: the contragredient twisted by `θ`
  scales the inverse Gram matrix by `μ⁻¹ θ²`.
* `Matrix.smul_transpose_map_mul_mul_mul_eq` and
  `Matrix.smul_transpose_map_mul_mul_eq_of_mul_eq_one`: twisted similitudes
  `a • (g ^ σ)ᵀ Q g = e • Q'` between Gram matrices, possibly on different index types, compose,
  and a right inverse of one is one in the opposite direction; for `Q = Q'` they are closed under
  products and right inverses.
* `Matrix.transpose_mul_scalar_mul_mul_scalar`: `(M a)ᵀ A (M a) = a² Mᵀ A M` for a scalar `a`.
* `Matrix.transpose_mul_fromBlocks_zero_mul`: the congruate of `fromBlocks A 0 0 0` by `g`
  in terms of the first block row of `g`.
* `Matrix.map_map_algebraMap`, `Matrix.map_transpose_mul_mul_sub_smul` and
  `Matrix.map_transpose_mul_mul_sub`: a matrix over `R` read in an `R`-algebra, and the defect
  `gᵀ M g - c M`, under an algebra morphism.

## References

* R. J. Muirhead, *Aspects of Multivariate Statistical Theory*, Wiley, 1982, chapters 2–3.
-/

public section

namespace Matrix

/-- Moving a rectangular congruence across a trace pairing transposes the congruence matrix.
No symmetry hypotheses on `A` or `B` are needed. -/
theorem trace_mul_congruence {m n R : Type*} [Fintype m] [Fintype n]
    [NonUnitalCommSemiring R]
    (B : Matrix m m R) (M : Matrix m n R) (A : Matrix n n R) :
    (B * (M * A * Mᵀ)).trace = ((Mᵀ * B * M) * A).trace := by
  simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (B * M * A) Mᵀ

/-- The Weinstein--Aronszajn identity in the form used by a rectangular congruence: the
determinant pencil can be computed either before or after applying the congruence. -/
theorem det_one_add_smul_transpose_mul_mul {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [CommRing R] (c : R) (B : Matrix m m R)
    (M : Matrix m n R) (A : Matrix n n R) :
    det (1 + c • ((Mᵀ * B * M) * A)) = det (1 + c • (B * (M * A * Mᵀ))) := by
  calc
    det (1 + c • ((Mᵀ * B * M) * A)) = det (1 + Mᵀ * (c • (B * M * A))) := by
      simp only [Matrix.mul_assoc, Matrix.mul_smul]
    _ = det (1 + (c • (B * M * A)) * Mᵀ) :=
      Matrix.det_one_add_mul_comm Mᵀ (c • (B * M * A))
    _ = det (1 + c • (B * (M * A * Mᵀ))) := by
      simp only [Matrix.smul_mul, Matrix.mul_assoc]

/-- The subtractive form of `Matrix.det_one_add_smul_transpose_mul_mul`. This is the form of the
determinant pencil occurring in Wishart moment-generating functions. -/
theorem det_one_sub_smul_transpose_mul_mul {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [CommRing R] (c : R) (B : Matrix m m R)
    (M : Matrix m n R) (A : Matrix n n R) :
    det (1 - c • ((Mᵀ * B * M) * A)) = det (1 - c • (B * (M * A * Mᵀ))) := by
  simpa only [sub_eq_add_neg, neg_smul] using
    det_one_add_smul_transpose_mul_mul (-c) B M A

/-- **Congruence by a selection matrix reads off a submatrix.** The matrix
`(1 : Matrix n n R).submatrix f id` keeps the rows named by `f` and its transpose
`(1 : Matrix n n R).submatrix id f` keeps the columns, so congruating with it keeps exactly the
rows and columns named by `f`. -/
@[simp]
theorem submatrix_one_mul_mul_submatrix_one {m n R : Type*} [Fintype n] [DecidableEq n]
    [NonAssocSemiring R] (f : m → n) (A : Matrix n n R) :
    (1 : Matrix n n R).submatrix f id * A * (1 : Matrix n n R).submatrix id f =
      A.submatrix f f := by
  rw [submatrix_mul_mul_submatrix, Matrix.one_mul, Matrix.mul_one]

/-- **Congruence from a double expansion of the weights.** Pushing a matrix `M` through both
indices of a doubly indexed family `T` in a module turns the weight matrix `A` into the congruate
`M * A * Mᵀ`. The family is arbitrary, so the regrouping serves both a bivector in a tensor square
and two slots of a larger tensor power, where those two slots cannot be split off as a tensor
square. -/
theorem sum_sum_smul_congruence {m n R P : Type*} [Fintype m] [Fintype n] [CommSemiring R]
    [AddCommMonoid P] [Module R P] (M : Matrix m n R) (A : Matrix n n R) (T : m → m → P) :
    ∑ x : n, ∑ y : n, A x y • ∑ a : m, ∑ b : m, (M a x * M b y) • T a b =
      ∑ a : m, ∑ b : m, (M * A * Mᵀ) a b • T a b := by
  calc ∑ x : n, ∑ y : n, A x y • ∑ a : m, ∑ b : m, (M a x * M b y) • T a b
      = ∑ x : n, ∑ y : n, ∑ a : m, ∑ b : m, (M a x * (A x y * M b y)) • T a b := by
        simp only [Finset.smul_sum, smul_smul, mul_left_comm (A _ _)]
    -- bring `a` to the front and `b` right behind it, each by cycling three nested sums
    _ = ∑ a : m, ∑ b : m, ∑ x : n, ∑ y : n, (M a x * (A x y * M b y)) • T a b :=
        Finset.sum_comm_cycle.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm_cycle)
    _ = ∑ a : m, ∑ b : m, (M * A * Mᵀ) a b • T a b := by
        rw [Matrix.mul_assoc]
        simp only [Matrix.mul_apply, transpose_apply, Finset.mul_sum, Finset.sum_smul]

/-- Twisted congruence by a product is congruence by one factor after the other:
`((M N) ^ σ)ᵀ Q (M N) = (N ^ σ)ᵀ ((M ^ σ)ᵀ Q M) N`, where `^ σ` applies `σ` to every entry. -/
theorem transpose_map_mul_mul_mul {l m n R : Type*} [Fintype l] [Fintype m] [CommSemiring R]
    (σ : R →+* R) (Q : Matrix l l R) (M : Matrix l m R) (N : Matrix m n R) :
    ((M * N).map σ)ᵀ * Q * (M * N) = (N.map σ)ᵀ * ((M.map σ)ᵀ * Q * M) * N := by
  rw [Matrix.map_mul, transpose_mul]
  simp only [Matrix.mul_assoc]

/-- **Change of basis in a twisted Gram determinant.** For a ring endomorphism `σ` of a commutative
ring and a square matrix `C`, `det (((k C) ^ σ)ᵀ J (k C)) = σ (det C) * det ((k ^ σ)ᵀ J k) * det C`.
-/
theorem det_transpose_map_mul_mul_mul {m n R S : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [CommRing R] [FunLike S R R] [RingHomClass S R R] (σ : S) (J : Matrix m m R)
    (k : Matrix m n R) (C : Matrix n n R) :
    det (((k * C).map σ)ᵀ * J * (k * C)) = σ C.det * det ((k.map σ)ᵀ * J * k) * C.det := by
  rw [← RingHom.coe_coe σ, transpose_map_mul_mul_mul, det_mul, det_mul, det_transpose,
    RingHom.map_det, RingHom.mapMatrix_apply]

/-- The congruence `g* f(J) g` of the image of a matrix `J` under a ring homomorphism `f` by a
square matrix `g` has determinant `det g · conj(det g) · f(det J)`. -/
theorem det_star_mul_map_mul {n R S : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    [StarRing R] [CommRing S] (f : S →+* R) (g : Matrix n n R) (J : Matrix n n S) :
    (star g * J.map f * g).det = g.det * star g.det * f J.det := by
  rw [det_mul, det_mul, star_eq_conjTranspose, det_conjTranspose, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det]
  ring

/-- **Change of basis in a Gram matrix with an added block.** For `F = k C` with `C` square, the
Gram matrix `(F | p)ᴴ J (F | p)` with `d` added on the block of `p` has determinant
`star (det C) · det C` times that of `(k | p)ᴴ J (k | p)` with `d` added. -/
theorem det_conjTranspose_fromCols_mul_mul_add_fromBlocks {ν α ρ R : Type*} [Fintype ν]
    [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ] [CommRing R] [StarRing R]
    (k : Matrix ν α R) (C : Matrix α α R) (p : Matrix ν ρ R) (J : Matrix ν ν R)
    (d : Matrix ρ ρ R) :
    det ((fromCols (k * C) p)ᴴ * J * fromCols (k * C) p + fromBlocks 0 0 0 d) =
      star (det C) * det C * det ((fromCols k p)ᴴ * J * fromCols k p + fromBlocks 0 0 0 d) := by
  -- `(k C | p) = (k | p) D` and `D = diag (C, 1)` fixes the added block: `Dᴴ diag (0, d) D`
  have hD : fromCols (k * C) p = fromCols k p * fromBlocks C 0 0 1 := by
    simp [fromCols_mul_fromBlocks]
  have hd :
      fromBlocks 0 0 0 d = (fromBlocks C 0 0 1)ᴴ * fromBlocks 0 0 0 d * fromBlocks C 0 0 1 := by
    simp [fromBlocks_conjTranspose, fromBlocks_multiply]
  have hN : (fromCols (k * C) p)ᴴ * J * fromCols (k * C) p + fromBlocks 0 0 0 d =
      (fromBlocks C 0 0 1)ᴴ * ((fromCols k p)ᴴ * J * fromCols k p + fromBlocks 0 0 0 d) *
        fromBlocks C 0 0 1 := by
    rw [Matrix.mul_add, Matrix.add_mul, ← hd, hD, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hN, det_mul, det_mul, det_conjTranspose, det_fromBlocks_zero₂₁, det_one, mul_one,
    mul_right_comm]

/-- For an involutive non-unital ring endomorphism `σ` of a commutative non-unital semiring, the
`σ`-twisted transpose of `(X ^ σ)ᵀ J Y` is `(Y ^ σ)ᵀ (J ^ σ)ᵀ X`; so `(X ^ σ)ᵀ J X` is
`σ`-hermitian when `J` is. -/
theorem transpose_map_transpose_map_mul_mul {l m n p R S : Type*} [Fintype l] [Fintype n]
    [NonUnitalCommSemiring R] [FunLike S R R] [NonUnitalRingHomClass S R R] {σ : S}
    (hσ : Function.Involutive σ) (J : Matrix l n R) (X : Matrix l m R) (Y : Matrix n p R) :
    ((((X.map σ)ᵀ * J * Y).map σ)ᵀ) = (Y.map σ)ᵀ * (J.map σ)ᵀ * X := by
  rw [transpose_map_mul, transpose_map_mul, transpose_map_transpose_map hσ, Matrix.mul_assoc]

/-- Entrywise expansion of a bilinear congruence `(P * M * Qᵀ) i j` as a double sum over the
inner indices. -/
theorem mul_mul_transpose_apply {l m n p R : Type*} [Fintype m] [Fintype n]
    [NonUnitalNonAssocSemiring R] (P : Matrix l m R) (M : Matrix m n R) (Q : Matrix p n R)
    (i : l) (j : p) :
    (P * M * Qᵀ) i j = ∑ x : m, ∑ y : n, P i x * M x y * Q j y := by
  simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- Congruence by a left inverse undoes congruence: if `W X = 1`, then `W (X D Xᵀ) Wᵀ = D`. -/
theorem mul_mul_mul_transpose_mul_transpose_of_mul_eq_one {n R : Type*} [Fintype n]
    [DecidableEq n] [CommSemiring R] {W X : Matrix n n R} (hW : W * X = 1) (D : Matrix n n R) :
    W * (X * D * Xᵀ) * Wᵀ = D := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hW, Matrix.one_mul, Matrix.mul_assoc,
    ← Matrix.transpose_mul, hW, Matrix.transpose_one, Matrix.mul_one]

/-- Congruence by an invertible matrix keeps an invertible matrix invertible: `V * F * Vᵀ` has
inverse `(⅟V)ᵀ * ⅟F * ⅟V`. -/
instance invertibleMulMulTranspose {n R : Type*} [Fintype n] [DecidableEq n] [CommSemiring R]
    (V F : Matrix n n R) [Invertible V] [Invertible F] : Invertible (V * F * Vᵀ) :=
  letI := invertibleMul V F
  invertibleMul (V * F) Vᵀ

section Similitude

variable {n R : Type*} [Fintype n] [CommRing R]

/-- **The similitude defect of a product**: for `f(X, r) = X D Xᵀ - r D`,
`f(Y Z, r₁ r₂) = Y f(Z, r₂) Yᵀ + r₂ f(Y, r₁)`. -/
theorem mul_mul_mul_transpose_sub_mul_smul (Y Z D : Matrix n n R) (r₁ r₂ : R) :
    Y * Z * D * (Y * Z)ᵀ - (r₁ * r₂) • D =
      Y * (Z * D * Zᵀ - r₂ • D) * Yᵀ + r₂ • (Y * D * Yᵀ - r₁ • D) := by
  rw [Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul, smul_sub, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, mul_comm r₂ r₁]
  simp only [Matrix.mul_assoc]
  abel

/-- **The similitude defect of a left inverse**: for `f(X, r) = X D Xᵀ - r D`, if `W X = 1` and
`s r = 1`, then `f(W, s) = -(s W f(X, r) Wᵀ)`. -/
theorem mul_mul_transpose_sub_smul_of_mul_eq_one [DecidableEq n] {W X : Matrix n n R} {r s : R}
    (hW : W * X = 1) (hs : s * r = 1) (D : Matrix n n R) :
    W * D * Wᵀ - s • D = -(s • (W * (X * D * Xᵀ - r • D) * Wᵀ)) := by
  rw [Matrix.mul_sub, Matrix.sub_mul, mul_mul_mul_transpose_mul_transpose_of_mul_eq_one hW,
    Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_smul, hs, one_smul, neg_sub]

/-- A change of basis `P` keeps an invertible Gram matrix invertible. -/
theorem isUnit_det_transpose_mul_mul [DecidableEq n] {P G : Matrix n n R} (hP : IsUnit P.det)
    (hG : IsUnit G.det) : IsUnit (Pᵀ * G * P).det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  exact (hP.mul hG).mul hP

/-- **The row and column conventions for similitudes agree.** For an invertible matrix `C` and a
unit `r`, a matrix `M` satisfies `M C Mᵀ = r C` exactly when `Mᵀ C⁻¹ M = r C⁻¹`. -/
theorem mul_mul_transpose_eq_smul_iff [DecidableEq n] {C : Matrix n n R} (hC : IsUnit C.det)
    (M : Matrix n n R) (r : Rˣ) :
    M * C * Mᵀ = (r : R) • C ↔ Mᵀ * C⁻¹ * M = (r : R) • C⁻¹ := by
  have key {D N : Matrix n n R} (hD : IsUnit D.det) (h : N * D * Nᵀ = (r : R) • D) :
      Nᵀ * D⁻¹ * N = (r : R) • D⁻¹ := by
    have h1 : N * (((r⁻¹ : Rˣ) : R) • (D * Nᵀ * D⁻¹)) = 1 := by
      rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.smul_mul, smul_smul,
        Units.inv_mul, one_smul, Matrix.mul_nonsing_inv _ hD]
    have h2 := congrArg (fun X ↦ (r : R) • (D⁻¹ * X)) (mul_eq_one_comm.mp h1)
    simpa [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hD] using h2
  refine ⟨key hC, fun h ↦ ?_⟩
  have := key (N := Mᵀ) (Matrix.isUnit_nonsing_inv_det C hC) (by rwa [Matrix.transpose_transpose])
  rwa [Matrix.transpose_transpose, Matrix.nonsing_inv_nonsing_inv _ hC] at this

/-- An invertible matrix `C` satisfies `Cᵀ = ε C` exactly when its inverse does. For `ε = 1` and
`ε = -1` these are the symmetric and the skew-symmetric matrices. -/
theorem transpose_inv_eq_smul_iff [DecidableEq n] {C : Matrix n n R} (hC : IsUnit C)
    {ε : R} : C⁻¹ᵀ = ε • C⁻¹ ↔ Cᵀ = ε • C := by
  have key {D : Matrix n n R} (hD : IsUnit D) (h : Dᵀ = ε • D) : D⁻¹ᵀ = ε • D⁻¹ := by
    have hdet := (isUnit_iff_isUnit_det D).mp hD
    have h1 : ε • D⁻¹ᵀ * D = 1 := by
      rw [Matrix.smul_mul, ← Matrix.mul_smul, ← h, ← transpose_mul, mul_nonsing_inv _ hdet,
        transpose_one]
    simpa using congrArg transpose (inv_eq_left_inv h1)
  refine ⟨fun h ↦ ?_, key hC⟩
  simpa [nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det C).mp hC)] using
    key (isUnit_nonsing_inv_iff.mpr hC) h

/-- **Row and column similitudes agree for a form squaring to `-1`**: if `J * J = -1` and
`M J Mᵀ = r J` with `r` a unit, then `Mᵀ J M = r J`. -/
theorem transpose_mul_mul_eq_smul_of_mul_mul_transpose_eq_smul [DecidableEq n]
    {J M : Matrix n n R} (hJ : J * J = -1) (r : Rˣ) (h : M * J * Mᵀ = (r : R) • J) :
    Mᵀ * J * M = (r : R) • J := by
  have hinv : J⁻¹ = -J := Matrix.inv_eq_right_inv (by rw [Matrix.mul_neg, hJ, neg_neg])
  have hdet : IsUnit J.det :=
    (Matrix.isUnit_iff_isUnit_det J).mp (TauCeti.isUnit_of_mul_self_eq_neg_one hJ)
  have h' := (mul_mul_transpose_eq_smul_iff hdet M r).mp h
  rwa [hinv, Matrix.mul_neg, Matrix.neg_mul, smul_neg, neg_inj] at h'

/-- If a similitude `r` has multiplier `μ` for the Gram matrix `J`, its contragredient twisted
by `θ` scales `J⁻¹` by `μ⁻¹ θ²`. The identity uses the totalized inverse for singular matrices. -/
theorem _root_.TauCeti.transpose_smul_transpose_inv_mul_inv_mul_eq_smul {n R : Type*}
    [Fintype n] [DecidableEq n] [CommRing R] {r J : Matrix n n R} {μ : Rˣ} (θ : R)
    (h : rᵀ * J * r = (μ : R) • J) :
    (θ • r⁻¹ᵀ)ᵀ * J⁻¹ * (θ • r⁻¹ᵀ) = (((μ⁻¹ : Rˣ) : R) * θ ^ 2) • J⁻¹ := by
  by_cases hJ : IsUnit J.det
  · have hinv := congrArg (fun M : Matrix n n R => M⁻¹) h
    simp only [Matrix.mul_inv_rev, ← transpose_nonsing_inv, ← Matrix.mul_assoc] at hinv
    rw [← Units.smul_def, inv_smul' J μ hJ, Units.smul_def] at hinv
    calc
      _ = θ ^ 2 • (r⁻¹ * J⁻¹ * r⁻¹ᵀ) := by
        simp only [transpose_smul, transpose_transpose, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, pow_two]
      _ = _ := by rw [hinv, smul_smul, mul_comm]
  · simp [nonsing_inv_apply_not_isUnit J hJ]

section Twisted

variable {S : Type*} [CommSemiring S] (σ : S →+* S) {l m p : Type*} [Fintype l] [Fintype m]

/-- **Twisted similitudes compose**: for forms `Q`, `Q'`, `Q''` on `l`, `m`, `p`, if
`a • σ(g)ᵀ Q g = e • Q'` and `b • σ(h)ᵀ Q' h = f • Q''`, then
`(a b) • σ(g h)ᵀ Q (g h) = (e f) • Q''`, where `σ(g)` applies `σ` to every entry. -/
theorem smul_transpose_map_mul_mul_mul_eq {Q : Matrix l l S} {Q' : Matrix m m S}
    {Q'' : Matrix p p S} {a b e f : S} {g : Matrix l m S} {h : Matrix m p S}
    (hg : a • ((g.map σ)ᵀ * Q * g) = e • Q') (hh : b • ((h.map σ)ᵀ * Q' * h) = f • Q'') :
    (a * b) • (((g * h).map σ)ᵀ * Q * (g * h)) = (e * f) • Q'' := by
  calc (a * b) • (((g * h).map σ)ᵀ * Q * (g * h))
      = b • ((h.map σ)ᵀ * (a • ((g.map σ)ᵀ * Q * g)) * h) := by
        rw [transpose_map_mul_mul_mul, mul_comm, mul_smul, Matrix.mul_smul, Matrix.smul_mul]
    _ = (e * f) • Q'' := by
        rw [hg, Matrix.mul_smul, Matrix.smul_mul, smul_comm, hh, smul_smul]

/-- **A right inverse of a twisted similitude is a similitude**: for forms `Q` on `l` and `Q'` on
`m`, if `g g' = 1` and `a • σ(g)ᵀ Q g = e • Q'`, then `e • σ(g')ᵀ Q' g' = a • Q`. -/
theorem smul_transpose_map_mul_mul_eq_of_mul_eq_one [DecidableEq l] {Q : Matrix l l S}
    {Q' : Matrix m m S} {a e : S} {g : Matrix l m S} {g' : Matrix m l S} (hgg' : g * g' = 1)
    (hg : a • ((g.map σ)ᵀ * Q * g) = e • Q') :
    e • ((g'.map σ)ᵀ * Q' * g') = a • Q := by
  calc e • ((g'.map σ)ᵀ * Q' * g') = (g'.map σ)ᵀ * (a • ((g.map σ)ᵀ * Q * g)) * g' := by
        rw [hg, Matrix.mul_smul, Matrix.smul_mul]
    _ = a • Q := by
        rw [Matrix.mul_smul, Matrix.smul_mul, ← transpose_map_mul_mul_mul, hgg',
          Matrix.map_one _ (map_zero σ) (map_one σ), transpose_one, Matrix.one_mul, Matrix.mul_one]

end Twisted

end Similitude

section ScalarAndBlocks

variable {n R : Type*} [Fintype n] [CommSemiring R]

/-- Rescaling a matrix `M` by a scalar `a` rescales the congruate `Mᵀ A M` by `a²`. -/
theorem transpose_mul_scalar_mul_mul_scalar [DecidableEq n] (A M : Matrix n n R) (a : R) :
    (M * scalar n a)ᵀ * A * (M * scalar n a) = (a * a) • (Mᵀ * A * M) := by
  simp only [scalar_apply, ← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, transpose_smul,
    Matrix.smul_mul, smul_smul]

/-- The congruate of `fromBlocks A 0 0 0` by `g` only involves the first block row of `g`. -/
theorem transpose_mul_fromBlocks_zero_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι R) (g : Matrix (ι ⊕ κ) (ι ⊕ κ) R) :
    gᵀ * fromBlocks A 0 0 (0 : Matrix κ κ R) * g =
      fromBlocks (g.toBlocks₁₁ᵀ * A * g.toBlocks₁₁) (g.toBlocks₁₁ᵀ * A * g.toBlocks₁₂)
        (g.toBlocks₁₂ᵀ * A * g.toBlocks₁₁) (g.toBlocks₁₂ᵀ * A * g.toBlocks₁₂) := by
  conv_lhs => rw [← fromBlocks_toBlocks g]
  rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  simp [Matrix.mul_assoc]

end ScalarAndBlocks

section AlgebraMap

variable {R A B : Type*} [CommSemiring R]

/-- Reading a matrix over `R` in an `R`-algebra `A` and then mapping it by an algebra morphism
`phi : A → B` reads it in `B`. -/
theorem map_map_algebraMap {m n : Type*} [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
    (phi : A →ₐ[R] B) (M : Matrix m n R) :
    (M.map (algebraMap R A)).map phi = M.map (algebraMap R B) := by
  rw [Matrix.map_map]
  exact congrArg _ (funext phi.commutes)

variable {n : Type*} [Fintype n] [Ring A] [Algebra R A] [Ring B] [Algebra R B]

/-- **The similitude defect `gᵀ M g - c M` under an algebra morphism**: for a matrix `M` over `R`
read in `A` and in `B`, mapping by `phi : A → B` applies `phi` to `g` and to `c`. -/
theorem map_transpose_mul_mul_sub_smul (phi : A →ₐ[R] B) (M : Matrix n n R)
    (g : Matrix n n A) (c : A) :
    (gᵀ * M.map (algebraMap R A) * g - c • M.map (algebraMap R A)).map phi =
      (g.map phi)ᵀ * M.map (algebraMap R B) * g.map phi - phi c • M.map (algebraMap R B) := by
  rw [Matrix.map_sub _ (map_sub phi), Matrix.map_mul, Matrix.map_mul,
    Matrix.map_smul' _ _ _ (map_mul phi), map_map_algebraMap, Matrix.transpose_map]

/-- The isometry defect `gᵀ M g - M` under an algebra morphism: the case `c = 1` of
`Matrix.map_transpose_mul_mul_sub_smul`. -/
theorem map_transpose_mul_mul_sub (phi : A →ₐ[R] B) (M : Matrix n n R) (g : Matrix n n A) :
    (gᵀ * M.map (algebraMap R A) * g - M.map (algebraMap R A)).map phi =
      (g.map phi)ᵀ * M.map (algebraMap R B) * g.map phi - M.map (algebraMap R B) := by
  simpa only [one_smul, map_one] using map_transpose_mul_mul_sub_smul phi M g 1

end AlgebraMap

section BasisSubstitution

variable {R κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Replacing the basis vector `r` by `r + a + b` is unimodular. -/
theorem det_one_add_vecMulVec_single_add_single [CommRing R] {r a b : κ} (ha : r ≠ a)
    (hb : r ≠ b) :
    (1 + vecMulVec (Pi.single r (1 : R)) (Pi.single a 1 + Pi.single b 1)).det = 1 := by
  rw [vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow, dotProduct_single]
  simp [Ne.symm ha, Ne.symm hb]

/-- The entries of a bilinear form after replacing the basis vector `r` by `r + a + b`. -/
theorem one_add_vecMulVec_single_add_single_mul_mul_transpose_apply [NonAssocSemiring R]
    (M : Matrix κ κ R) (r a b x y : κ) :
    ((1 + vecMulVec (Pi.single r 1) (Pi.single a 1 + Pi.single b 1)) * M *
        (1 + vecMulVec (Pi.single r 1) (Pi.single a 1 + Pi.single b 1))ᵀ : Matrix κ κ R) x y =
      M x y + (if x = r then M a y + M b y else 0) + (if y = r then M x a + M x b else 0) +
        (if x = r ∧ y = r then M a a + M a b + M b a + M b b else 0) := by
  simp only [add_mul, one_mul, transpose_add, transpose_one, Matrix.mul_apply, Matrix.add_apply,
    vecMulVec_apply, Pi.single_apply, Pi.add_apply, mul_add, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Matrix.one_apply, transpose_apply, ite_and]
  split_ifs <;> simp_all
  abel

end BasisSubstitution

end Matrix
