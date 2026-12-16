/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import TauCeti.LinearAlgebra.Eigenspace.Intertwining
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Algebra.Polynomial.AlgebraMap

/-!
# The Sylvester operator on matrices

For square matrices `A` of size `m` and `B` of size `n` over a commutative ring, the Sylvester
map `Matrix.sylvesterMap A B` is the linear map `X ↦ A * X - X * B` on `m × n` matrices, the
difference of `Matrix.mulLeftLinearMap` and `Matrix.mulRightLinearMap`. Its equation
`A * X - X * B = C` is the Sylvester equation.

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
* `Matrix.isUnit_sylvesterMap_of_isCoprime`: over a commutative ring, coprime characteristic
  polynomials make the Sylvester map invertible.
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

end CommRing

section CommSemiring

variable [CommSemiring R]

omit [Fintype n] in
open Polynomial in
/-- Polynomial evaluation at left multiplication on rectangular matrices is left multiplication
by the value of the polynomial. -/
@[simp]
theorem aeval_mulLeftLinearMap [DecidableEq m] (A : Matrix m m R) (p : R[X]) :
    aeval (mulLeftLinearMap n R A) p = mulLeftLinearMap n R (aeval A p) := by
  ext X i j
  simp [aeval_eq_sum_range, pow_mulLeftLinearMap, Matrix.sum_mul, Matrix.smul_mul, Matrix.sum_apply]

omit [Fintype m] in
open Polynomial in
/-- Polynomial evaluation at right multiplication on rectangular matrices is right multiplication
by the value of the polynomial. -/
@[simp]
theorem aeval_mulRightLinearMap [DecidableEq n] (B : Matrix n n R) (p : R[X]) :
    aeval (mulRightLinearMap m R B) p = mulRightLinearMap m R (aeval B p) := by
  ext X i j
  simp [aeval_eq_sum_range, pow_mulRightLinearMap, Matrix.mul_sum, Matrix.mul_smul,
    Matrix.sum_apply]

end CommSemiring

section CommRing

variable [CommRing R]

open Polynomial IsMulCommutative in
/-- The Sylvester map on rectangular matrices is invertible when the characteristic polynomials
of the two square matrices are coprime. -/
theorem isUnit_sylvesterMap_of_isCoprime [DecidableEq m] [DecidableEq n]
    (A : Matrix m m R) (B : Matrix n n R) (h : IsCoprime A.charpoly B.charpoly) :
    IsUnit (sylvesterMap A B) := by
  let L := mulLeftLinearMap n R A
  let Q := mulRightLinearMap m R B
  have hc : Commute L Q := commute_mulLeftLinearMap_mulRightLinearMap A B
  let S := Algebra.adjoin R ({L, Q} : Set (Module.End R (Matrix m n R)))
  let comm : IsMulCommutative S := Algebra.isMulCommutative_adjoin R (by
    intro x hx y hy _
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    exacts [Commute.refl _, hc, hc.symm, Commute.refl _])
  let ring : CommRing S := inferInstance
  let l : S := ⟨L, Algebra.subset_adjoin (by simp)⟩
  let q : S := ⟨Q, Algebra.subset_adjoin (by simp)⟩
  have hl : aeval l A.charpoly = 0 := by
    apply (Subtype.val_injective : Function.Injective S.val)
    simp [l, L, aeval_self_charpoly]
  have hq : aeval q B.charpoly = 0 := by
    apply (Subtype.val_injective : Function.Injective S.val)
    simp [q, Q, aeval_self_charpoly]
  have hu := isUnit_aeval_of_isCoprime hl h
  have hd : l - q ∣ aeval l B.charpoly := by
    simpa [hq] using (Commute.all l q).sub_dvd_aeval_sub_aeval B.charpoly
  exact (isUnit_of_dvd_unit hd hu).map S.val.toMonoidHom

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
