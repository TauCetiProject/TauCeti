/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# The characteristic polynomial as the nodal polynomial of the eigenvalues

The characteristic polynomial of a self-adjoint matrix over `ℝ` or `ℂ` is `∏ᵢ (X - λᵢ)`, the
polynomial `Lagrange.nodal` of its ordered eigenvalues. Mathlib's and Tau Ceti's results on nodal
polynomials, their derivatives and nodal weights then apply to the spectrum. For a Hermitian matrix
`A` with eigenbasis `uₖ` this gives the derivative `∏_{k ≠ i} (λᵢ - λₖ)` of the characteristic
polynomial at `λᵢ`, and the action of the adjugate of `λᵢ - A`, which multiplies `uᵢ` by that
derivative and maps the other `uₖ` to zero.

## Main results

* `selfAdjoint.charpoly_eq_nodal_orderedEigenvalues`: this formula for the characteristic
  polynomial.
* `Matrix.IsHermitian.eval_derivative_charpoly_eigenvalues`: its derivative at an eigenvalue.
* `Matrix.IsHermitian.adjugate_scalar_sub_mulVec_eigenvectorBasis`: the adjugate of `λᵢ - A` on the
  eigenbasis of `A`.
-/

public section

namespace Matrix.IsHermitian

open Polynomial

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] {A : Matrix ι ι 𝕜}

/-- The derivative of the characteristic polynomial of a Hermitian matrix at the eigenvalue `λᵢ` is
`∏_{k ≠ i} (λᵢ - λₖ)`. -/
theorem eval_derivative_charpoly_eigenvalues (hA : A.IsHermitian) (i : ι) :
    (derivative A.charpoly).eval (hA.eigenvalues i : 𝕜) =
      ∏ k ∈ Finset.univ.erase i, ((hA.eigenvalues i - hA.eigenvalues k : ℝ) : 𝕜) := by
  have h := Lagrange.eval_nodal_derivative_eval_node_eq
    (v := fun k ↦ (hA.eigenvalues k : 𝕜)) (Finset.mem_univ i)
  rw [Lagrange.nodal_eq, ← hA.charpoly_eq, Lagrange.eval_nodal] at h
  simpa only [RCLike.ofReal_sub] using h

/-- The adjugate of `λᵢ - A` acts on the eigenbasis of a Hermitian matrix `A` through the
eigenvector `uᵢ` only: it multiplies `uᵢ` by the derivative of the characteristic polynomial at `λᵢ`
and maps the other eigenvectors to zero, also those with the eigenvalue `λᵢ`. -/
theorem adjugate_scalar_sub_mulVec_eigenvectorBasis (hA : A.IsHermitian) (i k : ι) :
    (scalar ι (hA.eigenvalues i : 𝕜) - A).adjugate *ᵥ hA.eigenvectorBasis k =
      if k = i then (derivative A.charpoly).eval (hA.eigenvalues i : 𝕜) • ⇑(hA.eigenvectorBasis k)
      else 0 := by
  set μ : 𝕜 := (hA.eigenvalues i : 𝕜)
  have hcol : A *ᵥ hA.eigenvectorBasis k = (hA.eigenvalues k : 𝕜) • ⇑(hA.eigenvectorBasis k) := by
    simpa using hA.mulVec_eigenvectorBasis k
  split_ifs with hk
  · rw [eval_derivative_charpoly_eigenvalues]
    exact hA.adjugate_scalar_sub_mulVec_eq_prod_smul (by rw [hcol, hk])
  by_cases hki : hA.eigenvalues k = hA.eigenvalues i
  · rw [hA.adjugate_scalar_sub_mulVec_eq_prod_smul (k₀ := i) (by rw [hcol, hki]),
      Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩) (by simp [hki]), zero_smul]
  · have hdet : (scalar ι μ - A).det = 0 := by
      simpa only [hA.eigenvalues₀_equivOfCardEq_symm] using hA.det_scalar_eigenvalues₀_sub_eq_zero
        ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm i)
    have h := congrArg ((scalar ι μ - A).adjugate *ᵥ ·) (show (scalar ι μ - A) *ᵥ
      hA.eigenvectorBasis k = (μ - (hA.eigenvalues k : 𝕜)) • ⇑(hA.eigenvectorBasis k) by
        rw [sub_mulVec, hcol, sub_smul, scalar_apply, ← smul_one_eq_diagonal, smul_mulVec,
          one_mulVec])
    simp only [mulVec_mulVec, adjugate_mul, hdet, zero_smul, zero_mulVec, mulVec_smul] at h
    exact (smul_eq_zero.1 h.symm).resolve_left
      (sub_ne_zero.2 fun h' ↦ hki (RCLike.ofReal_injective h'.symm))

end Matrix.IsHermitian

namespace selfAdjoint

/-- The characteristic polynomial of a self-adjoint matrix is the nodal polynomial of its ordered
eigenvalues. -/
theorem charpoly_eq_nodal_orderedEigenvalues {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) 𝕜)) :
    (A : Matrix (Fin n) (Fin n) 𝕜).charpoly =
      Lagrange.nodal Finset.univ fun i ↦ (orderedEigenvalues A i : 𝕜) := by
  rw [(isHermitian_coe A).charpoly_eq_prod_eigenvalues₀, Lagrange.nodal_eq]
  exact (Fintype.prod_equiv (finCongr (Fintype.card_fin n).symm) _ _ fun i ↦ by simp).symm

end selfAdjoint
