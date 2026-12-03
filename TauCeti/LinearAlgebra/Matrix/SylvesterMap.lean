/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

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
then `z = a - b` for eigenvalues `a` of `A` and `b` of `B`. The reverse inclusion uses the rank-one
matrices `u vᵀ` built from a right eigenvector `u` of `A` and a left eigenvector `v` of `B`.

## Main results

* `Matrix.sylvesterMap A B`: the Sylvester map `X ↦ A * X - X * B`.
* `Module.End.exists_sub_mem_spectrum_of_intertwining`: a nonzero solution of
  `A ∘ X = X ∘ B + z • X` makes `z` a difference of eigenvalues of `A` and `B`.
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

namespace Module.End

variable {K E F : Type*} [Field K] [IsAlgClosed K] [AddCommGroup E] [Module K E]
  [FiniteDimensional K E] [AddCommGroup F] [Module K F]

/-- Let `X : E →ₗ[K] F` be a nonzero linear map from a finite-dimensional space over an
algebraically closed field, with `A (X w) = X (B w) + z • X w` for all `w`. Then `z = a - b` for
an eigenvalue `a` of `A` and an eigenvalue `b` of `B`.

The range of `X` is a nonzero `A`-invariant subspace, on which `A` has an eigenvalue `a`; if
`a - z` were not an eigenvalue of `B`, then `a - A` would be surjective on that range, hence
injective, which contradicts the eigenvector. -/
theorem exists_sub_mem_spectrum_of_intertwining (A : End K F) (B : End K E) (X : E →ₗ[K] F)
    {z : K} (hX : X ≠ 0) (h : ∀ w, A (X w) = X (B w) + z • X w) :
    ∃ a ∈ spectrum K A, ∃ b ∈ spectrum K B, z = a - b := by
  let U := LinearMap.range X
  have : Nontrivial U :=
    Submodule.nontrivial_iff_ne_bot.mpr fun he ↦ hX (LinearMap.range_eq_bot.mp he)
  have hAU : ∀ v ∈ U, A v ∈ U := by
    rintro _ ⟨w, rfl⟩
    exact ⟨B w + z • w, by rw [map_add, map_smul, h]⟩
  let A' : End K U := A.restrict hAU
  obtain ⟨a, ha⟩ := exists_eigenvalue A'
  obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
  have hvA : A' v = a • v := mem_eigenspace_iff.mp hv.1
  have hne : (v : F) ≠ 0 := fun he ↦ hv.2 (Subtype.ext he)
  have ha' : A.HasEigenvector a (v : F) :=
    hasEigenvector_iff.mpr ⟨mem_eigenspace_iff.mpr (congrArg Subtype.val hvA), hne⟩
  refine ⟨a, (hasEigenvalue_of_hasEigenvector ha').mem_spectrum, a - z, ?_, by ring⟩
  by_contra hz
  let C : End K E := algebraMap K (End K E) (a - z) - B
  let D : End K U := algebraMap K (End K U) a - A'
  have hC : Function.Surjective C := ((isUnit_iff C).mp (spectrum.notMem_iff.mp hz)).2
  have hD : Function.Surjective D := by
    rintro ⟨_, w, rfl⟩
    obtain ⟨t, rfl⟩ := hC w
    refine ⟨⟨X t, LinearMap.mem_range_self X t⟩, Subtype.ext ?_⟩
    simp only [D, C, LinearMap.sub_apply, algebraMap_end_apply, Submodule.coe_sub,
      Submodule.coe_smul, LinearMap.coe_restrict_apply, A', map_sub, map_smul, h]
    abel
  have hzero : D v = D 0 := by
    simp only [D, LinearMap.sub_apply, algebraMap_end_apply, hvA, sub_self, map_zero]
  exact hv.2 (LinearMap.injective_iff_surjective.mpr hD hzero)

end Module.End

namespace Matrix

variable {m n R : Type*} [Fintype m] [Fintype n]

section CommRing

variable [CommRing R]

/-- The *Sylvester map* `X ↦ A * X - X * B` on `m × n` matrices, for square matrices `A` of size
`m` and `B` of size `n`. Its equation `sylvesterMap A B X = C` is the Sylvester equation. -/
@[expose] def sylvesterMap (A : Matrix m m R) (B : Matrix n n R) :
    Matrix m n R →ₗ[R] Matrix m n R :=
  mulLeftLinearMap n R A - mulRightLinearMap m R B

/-- The Sylvester map is the difference of left multiplication by `A` and right multiplication
by `B`. -/
theorem sylvesterMap_def (A : Matrix m m R) (B : Matrix n n R) :
    sylvesterMap A B = mulLeftLinearMap n R A - mulRightLinearMap m R B :=
  rfl

/-- The Sylvester map sends `X` to `A * X - X * B`. -/
@[simp]
theorem sylvesterMap_apply (A : Matrix m m R) (B : Matrix n n R) (X : Matrix m n R) :
    sylvesterMap A B X = A * X - X * B :=
  rfl

end CommRing

variable {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq m] [DecidableEq n]

/-- **The spectrum of the Sylvester map.** Over an algebraically closed field, the spectrum of
`X ↦ A * X - X * B` is the set of differences `λ - μ` of an eigenvalue `λ` of `A` and an
eigenvalue `μ` of `B`. -/
theorem spectrum_sylvesterMap (A : Matrix m m K) (B : Matrix n n K) :
    spectrum K (sylvesterMap A B) = image2 (· - ·) (spectrum K A) (spectrum K B) := by
  ext z
  constructor
  · intro hz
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
  · rintro ⟨a, ha, b, hb, rfl⟩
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

/-- **Unique solvability of the Sylvester equation.** Over an algebraically closed field,
`A * X - X * B = C` has a unique solution `X` for every right side `C` if and only if `A` and `B`
have no common eigenvalue. -/
theorem bijective_sylvesterMap_iff (A : Matrix m m K) (B : Matrix n n K) :
    Function.Bijective (sylvesterMap A B) ↔ Disjoint (spectrum K A) (spectrum K B) := by
  rw [← Module.End.isUnit_iff, ← not_not (a := IsUnit _), ← spectrum.zero_mem_iff K,
    spectrum_sylvesterMap, Set.disjoint_left]
  simp only [mem_image2, sub_eq_zero, not_exists, not_and]
  exact ⟨fun h a ha hb ↦ h a ha a hb rfl, fun h a ha b hb hab ↦ h ha (hab ▸ hb)⟩

end Matrix
