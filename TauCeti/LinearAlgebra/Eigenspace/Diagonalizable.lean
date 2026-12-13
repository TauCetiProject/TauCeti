/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.StdBasis

/-!
# Eigenbases of diagonalizable endomorphisms

An endomorphism `f` of a finite-dimensional vector space is diagonalizable when its eigenspaces
span the space, `⨆ μ, f.eigenspace μ = ⊤`; over an algebraically closed field this is the case
exactly when `f` is semisimple (`Module.End.IsSemisimple.iSup_eigenspace_eq_top` and
`TauCeti.isSemisimple_of_iSup_eigenspace_eq_top`). This file produces the diagonalizing data:
a basis of eigenvectors, and for a square matrix `A` a matrix `P` of determinant one with
`A * P = P * diagonal d`. So a diagonalizable matrix is conjugate to a diagonal matrix inside the
special linear group, not merely inside the general linear group: a column of `P` may be rescaled
by the inverse of the determinant without changing the eigenvector it holds.

## Main results

* `Module.End.exists_basis_apply_eq_smul_of_iSup_eigenspace_eq_top`: a diagonalizable
  endomorphism has a basis of eigenvectors.
* `Matrix.exists_mul_eq_mul_diagonal_of_iSup_eigenspace_eq_top`: a diagonalizable square matrix is
  conjugate to a diagonal matrix by an element of the special linear group.
-/

public section

open Module

variable {K V : Type*} [Field K]

namespace Module.End

variable [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- **A diagonalizable endomorphism has a basis of eigenvectors**: if the eigenspaces of `f` span
the space, some basis `b` satisfies `f (b i) = d i • b i`. -/
theorem exists_basis_apply_eq_smul_of_iSup_eigenspace_eq_top {f : Module.End K V}
    (hf : ⨆ μ : K, f.eigenspace μ = ⊤) :
    ∃ (b : Basis (Fin (finrank K V)) K V) (d : Fin (finrank K V) → K),
      ∀ i, f (b i) = d i • b i := by
  -- A linearly independent family of eigenvectors spanning the span of all eigenvectors.
  obtain ⟨t, hts, hspan, hli⟩ := exists_linearIndependent K (⋃ μ : K, (f.eigenspace μ : Set V))
  have htop : ⊤ ≤ Submodule.span K (Set.range ((↑) : t → V)) := by
    rw [Subtype.range_coe, hspan, ← hf]
    exact iSup_le fun μ x hx => Submodule.subset_span (Set.mem_iUnion.2 ⟨μ, hx⟩)
  let b₀ := Basis.mk hli htop
  let b := b₀.reindex (b₀.indexEquiv (Module.finBasis K V))
  have hmem (i) : ∃ μ, b i ∈ f.eigenspace μ := by
    have : (b i : V) ∈ t := by simp [b, b₀]
    simpa using hts this
  choose d hd using hmem
  exact ⟨b, d, fun i => mem_eigenspace_iff.1 (hd i)⟩

end Module.End

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **A diagonalizable matrix is conjugate to a diagonal matrix in the special linear group**: if
the eigenspaces of `A` span `n → K`, then `A * P = P * diagonal d` for some `P` of determinant
one. The columns of `P` are eigenvectors of `A`, one of them rescaled to make the determinant one.
The index type must be nonempty, to have a column to rescale. -/
theorem exists_mul_eq_mul_diagonal_of_iSup_eigenspace_eq_top [Nonempty n] {A : Matrix n n K}
    (hA : ⨆ μ : K, Module.End.eigenspace A.mulVecLin μ = ⊤) :
    ∃ (P : SpecialLinearGroup n K) (d : n → K), A * P = P * diagonal d := by
  obtain ⟨b, d, hbd⟩ := Module.End.exists_basis_apply_eq_smul_of_iSup_eigenspace_eq_top hA
  let e := b.indexEquiv (Pi.basisFun K n)
  -- The matrix whose columns are the eigenvectors `b (e.symm j)`.
  let Q : Matrix n n K := (Pi.basisFun K n).toMatrix (b.reindex e)
  have hQ : A * Q = Q * diagonal (d ∘ e.symm) := by
    ext i j
    have h := congrFun (hbd (e.symm j)) i
    simp only [mulVecLin_apply, mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
    rw [Matrix.mul_apply, mul_diagonal]
    simp only [Q, Basis.toMatrix_apply, Pi.basisFun_repr, Basis.reindex_apply,
      Function.comp_apply]
    exact h.trans (mul_comm _ _)
  have hdet : IsUnit Q.det := by
    simpa only [Q, Basis.det_apply] using (Pi.basisFun K n).isUnit_det (b.reindex e)
  -- Rescale one column of `Q` to make the determinant one.
  let i₀ : n := Classical.arbitrary n
  let D : Matrix n n K := diagonal (Function.update 1 i₀ Q.det⁻¹)
  have hD : D.det = Q.det⁻¹ := by
    simp only [D, det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ i₀), Pi.one_apply,
      Finset.prod_const_one, mul_one]
  have hP : (Q * D).det = 1 := by
    rw [det_mul, hD, mul_inv_cancel₀ hdet.ne_zero]
  refine ⟨⟨Q * D, hP⟩, d ∘ e.symm, ?_⟩
  simp only [D]
  rw [← mul_assoc, hQ, mul_assoc, mul_assoc, diagonal_mul_diagonal, diagonal_mul_diagonal]
  exact congrArg (Q * ·) (congrArg diagonal (funext fun i => mul_comm _ _))

end Matrix
