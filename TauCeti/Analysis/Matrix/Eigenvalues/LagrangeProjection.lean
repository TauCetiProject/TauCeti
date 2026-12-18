/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.Transpose

/-!
# The projection onto a one-dimensional eigenspace as a polynomial

A real symmetric matrix `M` is annihilated by `∏ (X - θ)` over its distinct eigenvalues `θ`, so
for an eigenvalue `μ` the Lagrange basis polynomial `p = ∏_{θ ≠ μ} (X - θ)/(μ - θ)`
(`Lagrange.basis`) maps `M` to a matrix
whose columns lie in the eigenspace of `μ`. The matrix `p(M)` is symmetric and fixes that
eigenspace pointwise, since `p(μ) = 1`; it is therefore the orthogonal projection onto it. When
the eigenspace is the line spanned by `u`, this projection is the rank-one matrix
`u uᵀ / (u ⬝ u)`.

This is how Hoffman's polynomial of a connected regular graph is obtained: there the eigenspace
of the degree is spanned by the all-ones vector `𝟙`, and `𝟙 𝟙ᵀ` is the all-ones matrix.

## Main results

* `Matrix.IsHermitian.dotProduct_self_smul_aeval_lagrangeBasis_eq_vecMulVec`: if the eigenspace
  of a real symmetric `M` at `μ` is the line through `u`, then
  `(u ⬝ u) ∏_{θ ≠ μ} (M - θ)/(μ - θ) = u uᵀ`.

## References

* N. Biggs, *Algebraic Graph Theory*, 2nd ed., Cambridge University Press (1993),
  Proposition 3.2 and Corollary 3.3, p. 15.
-/

public section

open Polynomial

namespace Matrix.IsHermitian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The projection onto a simple eigenline as a polynomial.** Let `M` be a real symmetric
matrix whose eigenspace at `μ` is the line spanned by `u`. Then the Lagrange basis polynomial
`∏_{θ ≠ μ} (X - θ)/(μ - θ)` at `μ`, over the distinct eigenvalues `θ` of `M`, maps `M` to the
orthogonal projection onto that line: `(u ⬝ u) p(M) = u uᵀ`. If `u = 0`, both sides vanish. -/
theorem dotProduct_self_smul_aeval_lagrangeBasis_eq_vecMulVec {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian) {μ : ℝ} {u : ι → ℝ}
    (hu : Module.End.eigenspace M.mulVecLin μ = ℝ ∙ u) :
    (u ⬝ᵥ u) • aeval M (Lagrange.basis M.charpoly.roots.toFinset id μ) = vecMulVec u u := by
  set p := Lagrange.basis M.charpoly.roots.toFinset id μ with hp
  have hmem : u ∈ Module.End.eigenspace M.mulVecLin μ := hu ▸ Submodule.mem_span_singleton_self u
  rcases eq_or_ne u 0 with rfl | hu0
  · simp
  have hroot : μ ∈ M.charpoly.roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots (charpoly_monic M).ne_zero,
      ← Matrix.mem_spectrum_iff_isRoot_charpoly, ← Matrix.spectrum_mulVecLin,
      ← Module.End.hasEigenvalue_iff_mem_spectrum]
    exact Module.End.hasEigenvalue_of_hasEigenvector ⟨hmem, hu0⟩
  -- `(X - μ) p` is a scalar multiple of the nodal polynomial `∏ (X - θ)` over all distinct
  -- eigenvalues, which annihilates `M`, so `p(M)` maps every vector into the eigenspace of `μ`
  have hker (v : ι → ℝ) : aeval M p *ᵥ v ∈ ℝ ∙ u := by
    have h0 : aeval M ((X - C μ) * p) = 0 := by
      have hnodal := Lagrange.nodal_eq_mul_nodal_erase (v := id) hroot
      rw [id_eq] at hnodal
      rw [hp, Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hroot, ←
        Lagrange.nodal_erase_eq_nodal_div hroot, mul_left_comm, ← hnodal, map_mul,
        Lagrange.nodal_eq]
      simp [hM.aeval_prod_X_sub_C_roots_toFinset_charpoly_eq_zero]
    rw [← hu, Module.End.mem_eigenspace_iff, mulVecLin_apply, mulVec_mulVec, ← sub_eq_zero]
    simpa [Algebra.algebraMap_eq_smul_one, sub_mul, sub_mulVec, smul_mulVec] using
      congrArg (· *ᵥ v) h0
  -- `p(M)` is symmetric and fixes `u`, since `p(μ) = 1`
  have hsymm : (aeval M p)ᵀ = aeval M p := by rw [← aeval_transpose, hM.isSymm.eq]
  have heval : p.eval μ = 1 := Lagrange.eval_basis_self (v := id) (Set.injOn_id _) hroot
  have hPu : aeval M p *ᵥ u = u := by
    have h := Module.End.aeval_apply_of_hasEigenvector (p := p) ⟨hmem, hu0⟩
    have hlin : M.mulVecLin = Matrix.toLinAlgEquiv' M := LinearMap.ext fun v ↦ by simp
    rwa [heval, one_smul, hlin, aeval_algHom_apply, Matrix.toLinAlgEquiv'_apply] at h
  -- hence `(u ⬝ u) p(M) v = (u ⬝ v) u` for every `v`
  refine ext_iff_mulVec.2 fun v ↦ ?_
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hker v)
  have hdot : c * (u ⬝ᵥ u) = u ⬝ᵥ v := by
    rw [← smul_eq_mul, ← smul_dotProduct, hc, dotProduct_comm, dotProduct_mulVec,
      ← mulVec_transpose, hsymm, hPu]
  simp only [smul_mulVec, ← hc, vecMulVec_mulVec, op_smul_eq_smul, smul_smul, mul_comm _ c, hdot]

end Matrix.IsHermitian
