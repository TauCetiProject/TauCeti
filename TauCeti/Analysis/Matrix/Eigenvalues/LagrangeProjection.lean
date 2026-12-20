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
import TauCeti.LinearAlgebra.Lagrange
import TauCeti.LinearAlgebra.Matrix.Transpose

/-!
# Eigenspace projections as polynomials

For an eigenvalue `μ` of a Hermitian matrix `M` over `ℝ` or `ℂ`, let
`p = ∏_{θ ≠ μ} (X - θ)/(μ - θ)` be the Lagrange basis polynomial (`Lagrange.basis`) on the distinct
eigenvalues `θ` of `M`. In an orthonormal eigenvector basis `p(M)` is diagonal, with entry `1` at
the eigenvectors for `μ` and `0` at the others, so it is the orthogonal projection onto the
eigenspace of `μ`: a nonzero positive semidefinite matrix with `M p(M) = μ p(M)`.

When `M` is real symmetric and the eigenspace is the line spanned by `u`, this projection is the
rank-one matrix `u uᵀ / (u ⬝ u)`.

This is how Hoffman's polynomial of a connected regular graph is obtained: there the eigenspace
of the degree is spanned by the all-ones vector `𝟙`, and `𝟙 𝟙ᵀ` is the all-ones matrix.

## Main results

* `Matrix.IsHermitian.aeval_lagrangeBasis_eq_conjStarAlgAut_diagonal`: `p(M)` in the orthonormal
  eigenvector basis.
* `Matrix.IsHermitian.posSemidef_aeval_lagrangeBasis`,
  `Matrix.IsHermitian.mul_aeval_lagrangeBasis`,
  `Matrix.IsHermitian.aeval_lagrangeBasis_eq_zero_iff`: `p(M)` is positive semidefinite, satisfies
  `M p(M) = μ p(M)`, and vanishes exactly when `μ` is not an eigenvalue of `M`.
* `Matrix.IsHermitian.dotProduct_self_smul_aeval_lagrangeBasis_eq_vecMulVec`: if the eigenspace
  of a real symmetric `M` at `μ` is the line through `u`, then
  `(u ⬝ u) ∏_{θ ≠ μ} (M - θ)/(μ - θ) = u uᵀ`.

## References

* N. Biggs, *Algebraic Graph Theory*, 2nd ed., Cambridge University Press (1993),
  Proposition 3.2 and Corollary 3.3, p. 15.
-/

public section

open Polynomial Unitary

namespace Matrix.IsHermitian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜] {M : Matrix ι ι 𝕜}

/-- In the orthonormal eigenvector basis of a Hermitian matrix `M`, the Lagrange basis polynomial
`∏_{θ ≠ μ} (X - θ)/(μ - θ)` at `μ`, over the distinct eigenvalues `θ` of `M`, maps `M` to the
diagonal matrix with entry `1` at the eigenvectors for `μ` and `0` at the others. -/
theorem aeval_lagrangeBasis_eq_conjStarAlgAut_diagonal (hM : M.IsHermitian) (μ : 𝕜) :
    aeval M (Lagrange.basis M.charpoly.roots.toFinset id μ) =
      conjStarAlgAut 𝕜 (Matrix ι ι 𝕜) hM.eigenvectorUnitary
        (diagonal fun i ↦ if (hM.eigenvalues i : 𝕜) = μ then 1 else 0) := by
  set p := Lagrange.basis M.charpoly.roots.toFinset id μ with hp
  have hdiag : aeval (RCLike.ofReal ∘ hM.eigenvalues : ι → 𝕜) p =
      fun i ↦ if (hM.eigenvalues i : 𝕜) = μ then 1 else 0 := by
    funext i
    have hi : (hM.eigenvalues i : 𝕜) ∈ M.charpoly.roots.toFinset := by
      simp [hM.roots_charpoly_eq_eigenvalues]
    rw [aeval_pi_apply₂, coe_aeval_eq_eval, hp, Function.comp_apply,
      Lagrange.eval_basis_id_of_mem hi]
  have hM' : M = conjStarAlgAut 𝕜 (Matrix ι ι 𝕜) hM.eigenvectorUnitary
      (diagonalAlgHom 𝕜 (RCLike.ofReal ∘ hM.eigenvalues)) := by
    simpa only [diagonalAlgHom_apply] using hM.spectral_theorem
  clear_value p
  conv_lhs => rw [hM', aeval_algHom_apply, aeval_algHom_apply, hdiag, diagonalAlgHom_apply]

open scoped ComplexOrder in
/-- The value at a Hermitian matrix `M` of a Lagrange basis polynomial on the distinct eigenvalues
of `M` is positive semidefinite. -/
theorem posSemidef_aeval_lagrangeBasis (hM : M.IsHermitian) (μ : 𝕜) :
    (aeval M (Lagrange.basis M.charpoly.roots.toFinset id μ)).PosSemidef := by
  rw [hM.aeval_lagrangeBasis_eq_conjStarAlgAut_diagonal μ, conjStarAlgAut_apply,
    star_eq_conjTranspose]
  refine (PosSemidef.diagonal fun i ↦ ?_).mul_mul_conjTranspose_same _
  split_ifs <;> simp

/-- The columns of the value at a Hermitian matrix `M` of the Lagrange basis polynomial at `μ` on
the distinct eigenvalues of `M` lie in the eigenspace of `μ`. If `μ` is not an eigenvalue, both
sides vanish. -/
theorem mul_aeval_lagrangeBasis (hM : M.IsHermitian) (μ : 𝕜) :
    M * aeval M (Lagrange.basis M.charpoly.roots.toFinset id μ) =
      μ • aeval M (Lagrange.basis M.charpoly.roots.toFinset id μ) := by
  rw [hM.aeval_lagrangeBasis_eq_conjStarAlgAut_diagonal μ]
  conv_lhs => enter [1]; rw [hM.spectral_theorem]
  rw [← map_mul, diagonal_mul_diagonal, ← map_smul, ← diagonal_smul]
  congr 2
  funext i
  by_cases h : (hM.eigenvalues i : 𝕜) = μ <;> simp [h]

/-- The value at a Hermitian matrix `M` of the Lagrange basis polynomial at `μ` on the distinct
eigenvalues of `M` vanishes exactly when `μ` is not an eigenvalue of `M`. -/
theorem aeval_lagrangeBasis_eq_zero_iff (hM : M.IsHermitian) {μ : 𝕜} :
    aeval M (Lagrange.basis M.charpoly.roots.toFinset id μ) = 0 ↔ μ ∉ spectrum 𝕜 M := by
  rw [hM.aeval_lagrangeBasis_eq_conjStarAlgAut_diagonal μ,
    EmbeddingLike.map_eq_zero_iff, diagonal_eq_zero, hM.spectrum_eq_image_range]
  simp [funext_iff]

end RCLike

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
  -- `p(M)` maps every vector into the eigenspace of `μ`
  have hker (v : ι → ℝ) : aeval M p *ᵥ v ∈ ℝ ∙ u := by
    rw [← hu, Module.End.mem_eigenspace_iff, mulVecLin_apply, mulVec_mulVec, hp,
      hM.mul_aeval_lagrangeBasis, smul_mulVec]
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
