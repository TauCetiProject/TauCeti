/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Polynomial.Interlacing.Basic
public import TauCeti.Order.Fin.Interlacing
import TauCeti.Analysis.InnerProductSpace.TightInterlacing
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Cauchy interlacing for principal submatrices and compressions

Let `A` be a Hermitian matrix indexed by a finite type `n`, and let `B = A.submatrix f f` be the
principal submatrix selected by an embedding `f : m ↪ n`. With the decreasing enumeration
`Matrix.IsHermitian.eigenvalues₀` of the eigenvalues, repeated by multiplicity, Cauchy's
interlacing theorem states
`λ_{i + (|n| - |m|)}(A) ≤ λᵢ(B) ≤ λᵢ(A)`
for every `i < |m|`.

Both inequalities are first proved for symmetric operators `S` on `F` and `T` on `E` related by a
linear isometry `ι : F → E` with `⟪S x, x⟫ = ⟪T (ι x), ι x⟫`. The matrix statements follow by
extending vectors by zero along `f`, which identifies the Rayleigh form of `B` with that of `A`
on the range of the extension. The two bounds are the two directions of the Courant–Fischer
theorem in `TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic`: the upper bound transports a
subspace of the smaller space into the larger one, and the lower bound pulls a subspace of the
larger space back, with a dimension count.

For a real symmetric matrix the sorted eigenvalues are the sorted roots of the characteristic
polynomial, so the sorted roots of the characteristic polynomial of a principal submatrix
interlace those of the characteristic polynomial of the matrix.

More generally, a matrix `S` with orthonormal columns, `Sᴴ * S = 1`, is a linear isometry, and
the eigenvalues of the compression `Sᴴ * A * S` interlace those of `A` in the sense of
`TauCeti.Interlaces`; a principal submatrix is the compression along the columns of the identity
that it selects. When this interlacing is tight (`TauCeti.IsTightInterlacing`), the column space
of `S` is invariant under `A`, and `A * S = S * (Sᴴ * A * S)`
[Brouwer–Haemers, Theorem 2.5.1 (iv)]. This is the operator statement
`LinearMap.IsSymmetric.apply_isometry_eq_of_eigenvalues_eq` read through
`Matrix.toEuclideanLin`.

## Main results

* `LinearMap.IsSymmetric.eigenvalues_le_eigenvalues_of_isometry` and
  `LinearMap.IsSymmetric.eigenvalues_le_eigenvalues_of_isometry'` in
  `TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic`: the operator-level bounds.
* `Matrix.IsHermitian.eigenvalues₀_submatrix_le`: `λᵢ(B) ≤ λᵢ(A)`.
* `Matrix.IsHermitian.eigenvalues₀_le_eigenvalues₀_submatrix`:
  `λ_{i + (|n| - |m|)}(A) ≤ λᵢ(B)`.
* `Matrix.IsHermitian.interlaces_eigenvalues₀_submatrix` and
  `Matrix.IsHermitian.interlaces_eigenvalues₀_conjTranspose_mul_mul`: both bounds together, as
  `TauCeti.Interlaces`, for a principal submatrix and for a compression.
* `Matrix.IsHermitian.interlaces_sortedRoots_charpoly_submatrix`: for a real symmetric matrix,
  the same for the sorted roots of the characteristic polynomials.
* `Matrix.IsHermitian.mul_eq_of_isTightInterlacing`: tight interlacing of a compression gives
  `A * S = S * (Sᴴ * A * S)`.

## References

* R. A. Horn, C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press (2013),
  Theorem 4.3.28 (Cauchy interlacing theorem).
* R. Bhatia, *Matrix Analysis*, Springer (1997), Corollary III.1.5.
* A. E. Brouwer, W. H. Haemers, *Spectra of Graphs*, Universitext, Springer (2012),
  Theorem 2.5.1, pp. 26–27.
-/

public section

open Module (finrank)
open scoped InnerProductSpace

namespace Matrix.IsHermitian

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  {A : Matrix n n 𝕜}

/-- **Cauchy interlacing, upper bound.** Each sorted eigenvalue of a principal submatrix of a
Hermitian matrix is at most the sorted eigenvalue of the same index of the full matrix. -/
theorem eigenvalues₀_submatrix_le (hA : A.IsHermitian) (f : m ↪ n) (i : Fin (Fintype.card m)) :
    (hA.submatrix f).eigenvalues₀ i ≤
      hA.eigenvalues₀ (Fin.castLE (Fintype.card_le_of_embedding f) i) :=
  LinearMap.IsSymmetric.eigenvalues_le_eigenvalues_of_isometry
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA)
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (hA.submatrix f)) finrank_euclideanSpace
    finrank_euclideanSpace (LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 f)
    (fun x ↦ (Matrix.inner_toEuclideanLin_piLpExtendByZero A f x).symm)
    (Fintype.card_le_of_embedding f) i

/-- **Cauchy interlacing, lower bound.** The sorted eigenvalue of index `i + (|n| - |m|)` of a
Hermitian matrix is at most the `i`-th sorted eigenvalue of any principal submatrix of size
`|m|`. -/
theorem eigenvalues₀_le_eigenvalues₀_submatrix (hA : A.IsHermitian) (f : m ↪ n)
    (i : Fin (Fintype.card m)) :
    hA.eigenvalues₀ (Fin.cast (Nat.add_sub_of_le (Fintype.card_le_of_embedding f))
        (i.addNat (Fintype.card n - Fintype.card m))) ≤ (hA.submatrix f).eigenvalues₀ i :=
  LinearMap.IsSymmetric.eigenvalues_le_eigenvalues_of_isometry'
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA)
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (hA.submatrix f)) finrank_euclideanSpace
    finrank_euclideanSpace (LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 f)
    (fun x ↦ (Matrix.inner_toEuclideanLin_piLpExtendByZero A f x).symm)
    (Fintype.card_le_of_embedding f) i

/-- **Cauchy interlacing.** The sorted eigenvalues of a principal submatrix of a Hermitian
matrix interlace those of the matrix. -/
theorem interlaces_eigenvalues₀_submatrix (hA : A.IsHermitian) (f : m ↪ n) :
    TauCeti.Interlaces (hA.submatrix f).eigenvalues₀ hA.eigenvalues₀ := by
  refine TauCeti.interlaces_iff.mpr
    ⟨Fintype.card_le_of_embedding f, fun i j hj ↦ ?_, fun i j hj ↦ ?_⟩
  · obtain rfl : j = Fin.castLE (Fintype.card_le_of_embedding f) i := Fin.ext hj
    exact hA.eigenvalues₀_submatrix_le f i
  · obtain rfl : j = Fin.cast (Nat.add_sub_of_le (Fintype.card_le_of_embedding f))
        (i.addNat (Fintype.card n - Fintype.card m)) := Fin.ext hj
    exact hA.eigenvalues₀_le_eigenvalues₀_submatrix f i

/-- For a real symmetric matrix, the number of roots of the characteristic polynomial at least
`a`, counted with multiplicity, is the number of sorted eigenvalues at least `a`. -/
private theorem countP_roots_charpoly_eq_card {B : Matrix n n ℝ} (hB : B.IsHermitian) (a : ℝ) :
    B.charpoly.roots.countP (a ≤ ·) = (Finset.univ.filter (a ≤ hB.eigenvalues₀ ·)).card := by
  rw [hB.roots_charpoly_eq_eigenvalues₀, Multiset.countP_map, Finset.card_def, Finset.filter_val]
  simp

/-- **Cauchy interlacing for characteristic polynomials.** The sorted roots of the characteristic
polynomial of a principal submatrix of a real symmetric matrix interlace those of the
characteristic polynomial of the matrix. -/
theorem interlaces_sortedRoots_charpoly_submatrix {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (f : m ↪ n) :
    TauCeti.Interlaces (A.submatrix f f).charpoly.sortedRoots.get A.charpoly.sortedRoots.get := by
  have h := hA.interlaces_eigenvalues₀_submatrix f
  rw [TauCeti.interlaces_iff_card_le (hA.submatrix f).eigenvalues₀_antitone
    hA.eigenvalues₀_antitone] at h
  rw [Polynomial.interlaces_sortedRoots_iff]
  simpa [countP_roots_charpoly_eq_card hA, countP_roots_charpoly_eq_card (hA.submatrix f),
    hA.roots_charpoly_eq_eigenvalues₀, (hA.submatrix f).roots_charpoly_eq_eigenvalues₀] using h

variable {S : Matrix n m 𝕜}

/-- **Cauchy interlacing for a compression.** If `S` has orthonormal columns, `Sᴴ * S = 1`, the
sorted eigenvalues of the compression `Sᴴ * A * S` of a Hermitian matrix `A` interlace those of
`A`. -/
theorem interlaces_eigenvalues₀_conjTranspose_mul_mul (hA : A.IsHermitian) (hS : Sᴴ * S = 1) :
    TauCeti.Interlaces (isHermitian_conjTranspose_mul_mul S hA).eigenvalues₀
      hA.eigenvalues₀ := by
  have hB := isHermitian_conjTranspose_mul_mul S hA
  set ι := toEuclideanLinearIsometry hS
  have hST x := (inner_toEuclideanLin_toEuclideanLinearIsometry hS A x).symm
  have hT := isSymmetric_toEuclideanLin_iff.mpr hA
  have hTB := isSymmetric_toEuclideanLin_iff.mpr hB
  have hmn : Fintype.card m ≤ Fintype.card n := by
    simpa using ι.toLinearMap.finrank_le_finrank_of_injective ι.injective
  refine TauCeti.interlaces_iff.mpr ⟨hmn, fun i j hj ↦ ?_, fun i j hj ↦ ?_⟩
  · obtain rfl : j = Fin.castLE hmn i := Fin.ext hj
    exact hT.eigenvalues_le_eigenvalues_of_isometry hTB finrank_euclideanSpace
      finrank_euclideanSpace ι hST hmn i
  · obtain rfl : j = Fin.cast (Nat.add_sub_of_le hmn)
        (i.addNat (Fintype.card n - Fintype.card m)) := Fin.ext hj
    exact hT.eigenvalues_le_eigenvalues_of_isometry' hTB finrank_euclideanSpace
      finrank_euclideanSpace ι hST hmn i

/-- **Tight interlacing.** If `S` has orthonormal columns, `Sᴴ * S = 1`, and the sorted
eigenvalues of the compression `B = Sᴴ * A * S` of a Hermitian matrix `A` interlace those of `A`
tightly, then `A * S = S * B`: the column space of `S` is invariant under `A`. The interlacing
itself always holds (`Matrix.IsHermitian.interlaces_eigenvalues₀_conjTranspose_mul_mul`); the
content of the hypothesis is the tightness. -/
theorem mul_eq_of_isTightInterlacing (hA : A.IsHermitian) (hS : Sᴴ * S = 1)
    (h : TauCeti.IsTightInterlacing (isHermitian_conjTranspose_mul_mul S hA).eigenvalues₀
      hA.eigenvalues₀) :
    A * S = S * (Sᴴ * A * S) := by
  have hB := isHermitian_conjTranspose_mul_mul S hA
  set ι := toEuclideanLinearIsometry hS
  have hST x := (inner_toEuclideanLin_toEuclideanLinearIsometry hS A x).symm
  obtain ⟨-, k, -, hup, hlow⟩ := TauCeti.isTightInterlacing_iff.mp h
  rw [hA.eigenvalues₀_eq_eigenvalues, hB.eigenvalues₀_eq_eigenvalues] at hup hlow
  have key := (isSymmetric_toEuclideanLin_iff.mpr hA).apply_isometry_eq_of_eigenvalues_eq
    (isSymmetric_toEuclideanLin_iff.mpr hB) finrank_euclideanSpace finrank_euclideanSpace ι hST
    k hup hlow
  refine toEuclideanLin.injective (LinearMap.ext fun x ↦ ?_)
  simpa [ι, toEuclideanLin, toLpLin_mul_same] using key x

end Matrix.IsHermitian
