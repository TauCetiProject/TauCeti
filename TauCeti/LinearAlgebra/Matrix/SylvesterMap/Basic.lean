/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import TauCeti.LinearAlgebra.Eigenspace.Intertwining
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.RingTheory.Norm.Transitivity
import TauCeti.LinearAlgebra.Charpoly.CoprimeFactor
import TauCeti.LinearAlgebra.Matrix.Charpoly.Resultant
import TauCeti.LinearAlgebra.Matrix.StdBasis

/-!
# The Sylvester operator on matrices

For square matrices `A` of size `m` and `B` of size `n` over a commutative ring, the Sylvester
map `Matrix.sylvesterMap A B` is the linear map `X ↦ A * X - X * B` on `m × n` matrices, the
difference of `Matrix.mulLeftLinearMap` and `Matrix.mulRightLinearMap`. Its equation
`A * X - X * B = C` is the Sylvester equation.

Over every commutative ring the determinant of the Sylvester map is `det χ_B(A)`, where `χ_B` is
the characteristic polynomial of `B`. This is the resultant `Res(χ_A, χ_B)`, with the degree
bounds `m` and `n`. So the Sylvester map is bijective exactly when `χ_A` and `χ_B` are coprime.

Over an algebraically closed field the spectrum of the Sylvester map is the set of differences
`λ - μ` of an eigenvalue `λ` of `A` and an eigenvalue `μ` of `B`, so the Sylvester equation has a
unique solution for every right side exactly when `A` and `B` have no common eigenvalue. Both
statements fail over `ℝ`: the rotation `A = !![0, -1; 1, 0]` has no real eigenvalue, yet
`X ↦ A * X - X * A` kills `X = 1`. When `m` or `n` is empty both spectra of the conclusion are
empty and the map is bijective.

The inclusion of the spectrum in the set of differences rests on an abstract statement: if a
nonzero linear map `X : E → F` from a finite-dimensional space satisfies `A ∘ X = X ∘ B + z • X`,
then `z = a - b` for spectral values `a` of `A` and `b` of `B`. The reverse inclusion uses the
rank-one matrices `u vᵀ` built from right and left eigenvectors of `A` and `B`, respectively.

## Main results

* `Matrix.sylvesterMap A B`: the Sylvester map `X ↦ A * X - X * B`.
* `Matrix.det_sylvesterMap`, `Matrix.det_sylvesterMap_eq_resultant`: over a commutative ring,
  the determinant of the Sylvester map is `det χ_B(A) = Res(χ_A, χ_B)`.
* `Matrix.bijective_sylvesterMap_iff_isCoprime`: over a commutative ring, the Sylvester map is
  bijective if and only if `χ_A` and `χ_B` are coprime.
* `Matrix.image2_sub_subset_spectrum_sylvesterMap`: over any field, differences of eigenvalues
  belong to the Sylvester spectrum.
* `Matrix.disjoint_spectrum_of_bijective_sylvesterMap`: over any field, bijectivity implies
  disjoint spectra.
* `Matrix.spectrum_sylvesterMap`: over an algebraically closed field, the spectrum of the
  Sylvester map is `{λ - μ | λ ∈ σ(A), μ ∈ σ(B)}`.
* `Matrix.bijective_sylvesterMap_iff`: over an algebraically closed field, the Sylvester map is
  bijective if and only if the spectra of `A` and `B` are disjoint.

## References

* G. W. Stewart, J.-G. Sun, *Matrix Perturbation Theory*, Academic Press, 1990: Theorem V.1.3,
  p. 222, and Corollary V.1.4, p. 223.
* N. J. Higham, *Functions of Matrices*, SIAM, 2008: Lemma 15.1, p. 370 (with `B` replaced by
  `-B`).
* J. R. Silvester, *Determinants of Block Matrices*, The Mathematical Gazette (2000): its main
  result, formalized in Mathlib as `Matrix.det_det`, is the key step of `det_sylvesterMap`.

The definition and the spectrum computation are adapted from the Lean project `lean-NASC`
(https://github.com/bjbraams/lean-NASC), file
`NASC/MatrixFunctions/FunctionalCalculusAndEquations.lean` (`sylvesterLinearMap`,
`exists_sub_mem_spectrum_of_intertwining`, `spectrum_sylvesterLinearMap`).
-/

public section

open Set
open scoped Matrix

namespace Matrix

variable {m n R : Type*} [Fintype m] [Fintype n]

section CommRing

variable [CommRing R]

/-- The *Sylvester map* `X ↦ A * X - X * B` on `m × n` matrices, for square matrices `A` of size
`m` and `B` of size `n`. Its equation `sylvesterMap A B X = C` is the Sylvester equation. -/
def sylvesterMap (A : Matrix m m R) (B : Matrix n n R) :
    Matrix m n R →ₗ[R] Matrix m n R :=
  mulLeftLinearMap n R A - mulRightLinearMap m R B

/-- The Sylvester map is the difference of left multiplication by `A` and right multiplication
by `B`. -/
theorem sylvesterMap_def (A : Matrix m m R) (B : Matrix n n R) :
    sylvesterMap A B = mulLeftLinearMap n R A - mulRightLinearMap m R B :=
  (rfl)

/-- The Sylvester map sends `X` to `A * X - X * B`. -/
@[simp]
theorem sylvesterMap_apply (A : Matrix m m R) (B : Matrix n n R) (X : Matrix m n R) :
    sylvesterMap A B X = A * X - X * B :=
  (rfl)

/-- On square matrices the Sylvester map is the difference of the two regular actions. -/
theorem sylvesterMap_eq_mulLeft_sub_mulRight {ι : Type*} [Fintype ι]
    (Y X : Matrix ι ι R) :
    sylvesterMap Y X = LinearMap.mulLeft R Y - LinearMap.mulRight R X :=
  LinearMap.ext fun A ↦ sylvesterMap_apply Y X A

section Determinant

open Polynomial

variable [DecidableEq m] [DecidableEq n]

/-- **The determinant of the Sylvester map.** For square matrices `A` of size `m` and `B` of size
`n` over a commutative ring, the map `X ↦ A * X - X * B` on `m × n` matrices has determinant
`det χ_B(A)`, where `χ_B` is the characteristic polynomial of `B`. -/
theorem det_sylvesterMap (A : Matrix m m R) (B : Matrix n n R) :
    LinearMap.det (sylvesterMap A B) = (aeval A B.charpoly).det := by
  -- Read `χ_{Bᵀ}(A)` as a determinant over `R[A]`, then as a block determinant over `R`.
  rw [← charpoly_transpose, charpoly, ← AlgHom.coe_toRingHom, det_det]
  rw [sylvesterMap_def, ← LinearMap.det_toMatrix (stdBasis R m n),
    ← det_reindex_self (Equiv.prodComm m n)]
  congr 1
  ext ⟨j, i⟩ ⟨l, k⟩
  simp [LinearMap.toMatrix_apply, stdBasis_eq_single, Matrix.mul_apply, charmatrix_apply,
    Matrix.single_apply, diagonal_apply, apply_ite, algebraMap_matrix_apply]
  split_ifs <;> simp_all [eq_comm]

/-- **The determinant of the Sylvester map is a resultant.** For square matrices `A` of size `m`
and `B` of size `n` over a commutative ring, the map `X ↦ A * X - X * B` on `m × n` matrices has
determinant `Res(χ_A, χ_B)`, the resultant of the characteristic polynomials with degree bounds
`m` and `n`. -/
theorem det_sylvesterMap_eq_resultant (A : Matrix m m R) (B : Matrix n n R) :
    LinearMap.det (sylvesterMap A B) =
      A.charpoly.resultant B.charpoly (Fintype.card m) (Fintype.card n) := by
  nontriviality R
  rw [det_sylvesterMap, det_aeval_eq_resultant _ _ (charpoly_natDegree_eq_dim B).le]

/-- **Unique solvability of the Sylvester equation over a commutative ring.** For square
matrices `A` and `B`, the equation `A * X - X * B = C` has a unique solution `X` for every right
side `C` if and only if the characteristic polynomials of `A` and `B` are coprime. -/
theorem bijective_sylvesterMap_iff_isCoprime {A : Matrix m m R} {B : Matrix n n R} :
    Function.Bijective (sylvesterMap A B) ↔ IsCoprime A.charpoly B.charpoly := by
  rw [← Module.End.isUnit_iff, LinearMap.isUnit_iff_isUnit_det, det_sylvesterMap,
    ← isUnit_iff_isUnit_det, isUnit_aeval_iff_isCoprime_charpoly]

end Determinant

end CommRing

variable {K : Type*} [Field K] [DecidableEq m] [DecidableEq n]

/-- Over any field, each difference of a spectral value of `A` and a spectral value of `B`
belongs to the spectrum of the Sylvester map. -/
theorem image2_sub_subset_spectrum_sylvesterMap (A : Matrix m m K) (B : Matrix n n K) :
    image2 (· - ·) (spectrum K A) (spectrum K B) ⊆ spectrum K (sylvesterMap A B) := by
  rintro _ ⟨a, ha, b, hb, rfl⟩
  rw [← spectrum_mulVecLin] at ha
  rw [← spectrum_transpose B, ← spectrum_mulVecLin] at hb
  obtain ⟨u, hu⟩ := (Module.End.HasEigenvalue.of_mem_spectrum ha).exists_hasEigenvector
  obtain ⟨v, hv⟩ := (Module.End.HasEigenvalue.of_mem_spectrum hb).exists_hasEigenvector
  have hu' : A *ᵥ u = a • u := Module.End.mem_eigenspace_iff.mp hu.1
  have hv' : v ᵥ* B = b • v := by
    rw [← transpose_transpose B, vecMul_transpose]
    exact Module.End.mem_eigenspace_iff.mp hv.1
  have hX : Module.End.HasEigenvector (sylvesterMap A B) (a - b) (vecMulVec u v) := by
    refine Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
    · rw [sylvesterMap_apply, mul_vecMulVec, vecMulVec_mul, hu', hv', smul_vecMulVec,
        vecMulVec_smul, sub_smul]
    · simp [hu.2, hv.2]
  exact (Module.End.hasEigenvalue_of_hasEigenvector hX).mem_spectrum

/-- Over any field, bijectivity of the Sylvester map implies that the spectra of `A` and `B`
are disjoint. -/
theorem disjoint_spectrum_of_bijective_sylvesterMap (A : Matrix m m K) (B : Matrix n n K)
    (h : Function.Bijective (sylvesterMap A B)) : Disjoint (spectrum K A) (spectrum K B) := by
  have hzero : (0 : K) ∉ spectrum K (sylvesterMap A B) :=
    (spectrum.zero_notMem_iff K).mpr ((Module.End.isUnit_iff _).mpr h)
  refine Set.disjoint_left.mpr fun a ha hb ↦ hzero ?_
  exact image2_sub_subset_spectrum_sylvesterMap A B
    (sub_self a ▸ mem_image2_of_mem ha hb)

variable [IsAlgClosed K]

/-- **The spectrum of the Sylvester map.** Over an algebraically closed field, the spectrum of
`X ↦ A * X - X * B` is the set of differences `λ - μ` of an eigenvalue `λ` of `A` and an
eigenvalue `μ` of `B`. -/
theorem spectrum_sylvesterMap (A : Matrix m m K) (B : Matrix n n K) :
    spectrum K (sylvesterMap A B) = image2 (· - ·) (spectrum K A) (spectrum K B) := by
  apply Set.Subset.antisymm
  · intro z hz
    obtain ⟨X, hX⟩ := (Module.End.HasEigenvalue.of_mem_spectrum hz).exists_hasEigenvector
    have hx := Module.End.mem_eigenspace_iff.mp hX.1
    rw [sylvesterMap_apply, sub_eq_iff_eq_add] at hx
    have hne : X.mulVecLin ≠ 0 := fun h ↦ hX.2 (mulVecLin_injective (h.trans mulVecLin_zero.symm))
    have hint (w : n → K) :
        A.mulVecLin (X.mulVecLin w) = X.mulVecLin (B.mulVecLin w) + z • X.mulVecLin w := by
      simp only [mulVecLin_apply, mulVec_mulVec, hx, add_mulVec, smul_mulVec, add_comm]
    obtain ⟨a, ha, b, hb, hz⟩ :=
      Module.End.exists_sub_mem_spectrum_of_intertwining _ _ X.mulVecLin hne hint
    rw [spectrum_mulVecLin] at ha hb
    exact hz ▸ mem_image2_of_mem ha hb
  · exact image2_sub_subset_spectrum_sylvesterMap A B

/-- **Unique solvability of the Sylvester equation.** Over an algebraically closed field,
`A * X - X * B = C` has a unique solution `X` for every right side `C` if and only if `A` and `B`
have no common eigenvalue. -/
theorem bijective_sylvesterMap_iff (A : Matrix m m K) (B : Matrix n n K) :
    Function.Bijective (sylvesterMap A B) ↔ Disjoint (spectrum K A) (spectrum K B) := by
  refine ⟨disjoint_spectrum_of_bijective_sylvesterMap A B, fun h ↦ ?_⟩
  apply (Module.End.isUnit_iff _).mp
  apply (spectrum.zero_notMem_iff K).mp
  rw [spectrum_sylvesterMap]
  rintro ⟨a, ha, b, hb, hab⟩
  exact Set.disjoint_left.mp h ha (sub_eq_zero.mp hab ▸ hb)

end Matrix
