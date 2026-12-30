/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.InnerProductSpace.NormalOperator
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import TauCeti.Analysis.InnerProductSpace.Orthonormal.ChangeBasis
import TauCeti.LinearAlgebra.Eigenspace.Diagonalizable

/-!
# Unitary diagonalization of commuting normal matrices

A complex square matrix `A` is **normal** when it commutes with its conjugate transpose,
`IsStarNormal A`. The spectral theorem for normal matrices says that such a matrix is unitarily
diagonalizable: `star U * A * U` is diagonal for some unitary `U`. Mathlib proves this for Hermitian
matrices (`Matrix.IsHermitian.spectral_theorem`); this file extends it to normal ones as the
singleton case of `TauCeti.exists_mem_unitaryGroup_forall_star_mul_mul_eq_diagonal`.
The columns of `U` are an orthonormal basis of eigenvectors of `A`.
The family theorem gives a single unitary diagonalizer for any commuting family of complex
normal matrices; the family need not be finite.
For real and complex normal matrices, conjugate transposition takes right eigenvectors to left ones.

Unitary matrices are normal, so in particular every unitary matrix is conjugate within the unitary
group to a diagonal one. This is the statement that every element of `U(n)` lies in a conjugate of
the diagonal torus.

Through the continuous functional calculus for the `ℓ²` operator norm, a polynomial `p` that
satisfies `|p| ≤ M` on the spectrum of a normal matrix `A` gives `‖p(A) v‖ ≤ M ‖v‖` for every
vector `v`.

## Main results

* `TauCeti.exists_mem_unitaryGroup_forall_star_mul_mul_eq_diagonal`: a common unitary
  diagonalizer for any commuting family of complex normal matrices.

* `Matrix.exists_mem_unitaryGroup_star_mul_mul_eq_diagonal`: **the spectral theorem for normal
  matrices**, a normal complex matrix is diagonalized by a unitary matrix.

* `Matrix.isSemisimple_toLin'_of_isStarNormal`: a normal complex matrix is semisimple.

* `Matrix.star_vecMul_eq_smul_of_isStarNormal` gives `xᴴ A = μ xᴴ` from `A x = μ x` for a normal
  real or complex matrix.

* `Matrix.rootMultiplicity_charpoly_of_isStarNormal`: the algebraic multiplicity of an
  eigenvalue of a normal complex matrix is its geometric multiplicity.

* `Matrix.norm_aeval_mulVec_le_of_isStarNormal`: if a complex polynomial satisfies `|p| ≤ M` on
  the spectrum of a normal matrix `A`, then `‖p(A) v‖ ≤ M ‖v‖` in the Euclidean norm. This is how
  a polynomial that is small on the eigenvalues bounds the residuals of a Krylov method.

## References

* S. Axler, *Linear Algebra Done Right*, 3rd ed., Springer (2015), Theorem 7.24 (the complex
  spectral theorem).
-/

public section

namespace TauCeti

open Matrix Module

variable {n ι : Type*} [Fintype n] [DecidableEq n]

/-- A commuting family of complex normal matrices has a common unitary diagonalizer.
The index type of the family need not be finite. -/
theorem exists_mem_unitaryGroup_forall_star_mul_mul_eq_diagonal
    (A : ι → Matrix n n ℂ) (hA : ∀ i, IsStarNormal (A i))
    (hC : Pairwise (fun i j => Commute (A i) (A j))) :
    ∃ U ∈ unitaryGroup n ℂ, ∃ d : ι → n → ℂ,
      ∀ i, star U * A i * U = diagonal (d i) := by
  have hT (i : ι) : IsStarNormal (toEuclideanLin (A i)) := by
    have := hA i
    infer_instance
  have hcomm : Pairwise (fun i j => Commute (toEuclideanLin (A i))
      (toEuclideanLin (A j))) := by
    intro i j hij
    simpa only [commute_iff_eq, Module.End.mul_eq_comp, ← toLpLin_mul_same] using
      congrArg toEuclideanLin (hC hij).eq
  obtain ⟨b, d, hb⟩ := TauCeti.exists_orthonormalBasis_apply_eq_smul_of_pairwise_commute
    (fun i => toEuclideanLin (A i)) hT hcomm (κ := n) finrank_euclideanSpace.symm
  let s := (EuclideanSpace.basisFun n ℂ).toBasis
  have hU : s.toMatrix b.toBasis ∈ unitaryGroup n ℂ :=
    (EuclideanSpace.basisFun n ℂ).toMatrix_orthonormalBasis_mem_unitary b
  refine ⟨_, hU, d, fun k => ?_⟩
  rw [star_eq_conjTranspose, conjTranspose_toMatrix_mul_mul_toMatrix]
  ext i j
  by_cases h : i = j <;> simp [LinearMap.toMatrix_apply, hb, h]

end TauCeti

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
open WithLp in
/-- For a normal matrix, the conjugate transpose of a right eigenvector is a left
eigenvector for the same eigenvalue. -/
theorem star_vecMul_eq_smul_of_isStarNormal {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix n n 𝕜) [IsStarNormal A] {μ : 𝕜} {x : n → 𝕜} (hx : A *ᵥ x = μ • x) :
    star x ᵥ* A = μ • star x := by
  classical
  have hN := IsStarNormal.map (toEuclideanCLM (𝕜 := 𝕜)) A
  have h := (hN.adjoint_apply_eq_smul_iff μ (toLp 2 x)).mpr (by
    rw [toEuclideanCLM_toLp, hx, toLp_smul])
  rw [← star_inj, star_vecMul, star_star, star_smul, star_star]
  simpa only [adjoint_toEuclideanCLM, ofLp_toEuclideanCLM, ofLp_smul, ofLp_toLp,
    RCLike.star_def] using congrArg ofLp h

/-- **The spectral theorem for normal matrices.** A normal complex matrix is unitarily
diagonalizable: there is a unitary matrix `U` with `star U * A * U` diagonal. -/
theorem exists_mem_unitaryGroup_star_mul_mul_eq_diagonal (A : Matrix n n ℂ) [IsStarNormal A] :
    ∃ U ∈ unitaryGroup n ℂ, ∃ d : n → ℂ, star U * A * U = diagonal d := by
  obtain ⟨U, hU, d, hd⟩ := TauCeti.exists_mem_unitaryGroup_forall_star_mul_mul_eq_diagonal
    (fun _ : Unit => A) (fun _ => inferInstance) (fun _ _ _ => Commute.refl _)
  exact ⟨U, hU, d (), hd ()⟩

/-- A normal complex matrix is semisimple. -/
theorem isSemisimple_toLin'_of_isStarNormal (A : Matrix n n ℂ) [IsStarNormal A] :
    Module.End.IsSemisimple A.toLin' := by
  obtain ⟨U, hU, d, hd⟩ := exists_mem_unitaryGroup_star_mul_mul_eq_diagonal A
  exact isSemisimple_toLin'_of_inv_mul_mul_eq_diagonal (E := Unitary.toUnits ⟨U, hU⟩) hd

open Module Module.End in
/-- For a normal complex matrix the algebraic multiplicity of an eigenvalue, its multiplicity as a
root of the characteristic polynomial, is its geometric multiplicity. -/
theorem rootMultiplicity_charpoly_of_isStarNormal (A : Matrix n n ℂ) [IsStarNormal A]
    (μ : ℂ) : A.charpoly.rootMultiplicity μ = finrank ℂ (eigenspace (toEuclideanLin A) μ) := by
  rw [← (toEuclideanLin A).rootMultiplicity_charpoly_of_isStarNormal,
    toEuclideanLin_eq_toLin_orthonormal,
    ← LinearMap.charpoly_toMatrix _ (EuclideanSpace.basisFun n ℂ).toBasis, LinearMap.toMatrix_toLin]

open Polynomial in
open scoped Matrix.Norms.L2Operator in
/-- **Spectral bound for a normal matrix.** If a complex polynomial satisfies `|p(z)| ≤ M` at
every eigenvalue `z` of a normal complex matrix `A`, then `‖p(A) v‖ ≤ M ‖v‖` for every vector `v`,
in the Euclidean norm. -/
theorem norm_aeval_mulVec_le_of_isStarNormal (A : Matrix n n ℂ) [IsStarNormal A] (v : n → ℂ)
    {p : ℂ[X]} {M : ℝ} (hM : ∀ z ∈ spectrum ℂ A, ‖p.eval z‖ ≤ M) :
    ‖WithLp.toLp 2 (aeval A p *ᵥ v)‖ ≤ M * ‖WithLp.toLp 2 v‖ := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [Subsingleton.elim v 0]
  obtain ⟨z, hz⟩ := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ A
  -- In the `ℓ²` operator norm, `p(A)` is the continuous functional calculus of `A` at `p`, whose
  -- norm is the largest value of `|p|` on the spectrum.
  have h : ‖aeval A p‖ ≤ M := by
    rw [← cfc_polynomial p A]
    exact norm_cfc_le ((norm_nonneg _).trans (hM z hz)) hM
  calc ‖WithLp.toLp 2 (aeval A p *ᵥ v)‖ ≤ ‖aeval A p‖ * ‖WithLp.toLp 2 v‖ :=
        l2_opNorm_mulVec _ (WithLp.toLp 2 v)
    _ ≤ M * ‖WithLp.toLp 2 v‖ := by gcongr

end Matrix
