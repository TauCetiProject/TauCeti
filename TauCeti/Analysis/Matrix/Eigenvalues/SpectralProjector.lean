/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.StarProjection.Basic
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# Spectral projectors of Hermitian matrices as sums of rank-one projections

For a Hermitian matrix `A` and a set `Ω ⊆ ℝ`, the spectral projector `cfc (Ω.indicator 1) A` is
the orthogonal projection onto the sum of the eigenspaces of `A` at eigenvalues in `Ω`
(`Matrix.IsHermitian.toEuclideanLin_cfc_indicator`). Its rank is the number `d` of eigenvalues
of `A` in `Ω`, counted with multiplicity. This file shows that it is `∑ₖ vₖ vₖᴴ` for *every*
orthonormal family `v₁, …, v_d` of vectors in that sum of eigenspaces, not only for the vectors of
a particular eigenbasis. In particular, when exactly one eigenvalue lies in `Ω` and `θ` is a unit
eigenvector for it, the spectral projector is the rank-one matrix `θ θᴴ`.

Taking `Ω = [c, ∞)`, this describes the projection onto the principal subspace of a
second-moment matrix `X Xᴴ`: the span of the eigenvectors of its eigenvalues at least `c`, the
projection with which principal component analysis reconstructs the data.

The proof is matrix algebra. With `V` the matrix whose columns are the `vₖ`, `V Vᴴ` is a star
projection of rank `d` absorbed by the spectral projector `P` on both sides, and `P` has rank `d`
(its trace is the number of eigenvalues in `Ω`); so `P - V Vᴴ` is an idempotent of rank zero
(`Matrix.IsIdempotentElem.eq_of_mul_eq_of_rank_le`).

## Main statements

* `Matrix.IsHermitian.cfc_indicator_eq_sum_vecMulVec`: the spectral projector is `∑ₖ vₖ vₖᴴ` for
  every orthonormal family `v` in the point-spectral subspace with at least as many members as
  there are eigenvalues in `Ω`.
* `Matrix.IsHermitian.cfc_indicator_eq_sum_vecMulVec_eigenvectorBasis`: the case of the vectors
  of Mathlib's eigenbasis `hA.eigenvectorBasis` with eigenvalues in `Ω`.
* `Matrix.IsHermitian.cfc_indicator_eq_vecMulVec`: if at most one eigenvalue, counted with
  multiplicity, lies in `Ω`, the spectral projector is `θ θᴴ` for a unit eigenvector `θ` with
  eigenvalue in `Ω`.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press (2013),
  §2.5 (the spectral theorem for normal matrices).
-/

public section

open Finset Module.End

namespace Matrix.IsHermitian

variable {𝕜 n κ : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Fintype κ] {A : Matrix n n 𝕜}

/-- **The spectral projector as a sum of rank-one projections.** Let `v` be an orthonormal
family in the sum of the eigenspaces of a Hermitian matrix `A` at eigenvalues in `Ω`, with at
least as many members as there are eigenvalues of `A` in `Ω`, counted with multiplicity. Then the
spectral projector `cfc (Ω.indicator 1) A` is `∑ₖ vₖ vₖᴴ`. -/
theorem cfc_indicator_eq_sum_vecMulVec (hA : A.IsHermitian) {Ω : Set ℝ} [DecidablePred (· ∈ Ω)]
    {v : κ → EuclideanSpace 𝕜 n} (hv : Orthonormal 𝕜 v)
    (hvΩ : ∀ k, v k ∈ pointSpectralSubspace (toEuclideanLin A) Ω)
    (hcard : #{i | hA.eigenvalues i ∈ Ω} ≤ Fintype.card κ) :
    cfc (Ω.indicator 1) A = ∑ k, vecMulVec ⇑(v k) (star ⇑(v k)) := by
  classical
  set P := cfc (Ω.indicator 1) A with hPdef
  -- `V` is the matrix whose columns are the vectors `v k`; it is an isometry.
  set V : Matrix n κ 𝕜 := Matrix.of fun i k ↦ v k i
  have hV : Vᴴ * V = 1 := by
    ext k l
    rw [Matrix.mul_apply, Matrix.one_apply, ← orthonormal_iff_ite.mp hv k l,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp [V, mul_comm]
  have hQ := isStarProjection_mul_conjTranspose_of_conjTranspose_mul_self_eq_one V hV
  have hP : IsStarProjection P := TauCeti.isStarProjection_cfc_indicator A Ω
  -- The spectral projector fixes each `v k`, hence the columns of `V`.
  have hPV : P * V = V := by
    ext i k
    have h : toEuclideanLin P (v k) = v k := by
      rw [hPdef, hA.toEuclideanLin_cfc_indicator Ω, ContinuousLinearMap.coe_coe]
      exact Submodule.starProjection_eq_self_iff.mpr (hvΩ k)
    simpa [V, toLpLin_apply, mulVec, dotProduct, Matrix.mul_apply] using
      congrArg (fun x : EuclideanSpace 𝕜 n ↦ x i) h
  have hPQ : P * (V * Vᴴ) = V * Vᴴ := by rw [← Matrix.mul_assoc, hPV]
  have hQP : V * Vᴴ * P = V * Vᴴ := by
    simpa [hP.isSelfAdjoint.star_eq, hQ.isSelfAdjoint.star_eq] using congr(star $hPQ)
  -- `P` has rank the number of eigenvalues in `Ω`, and `V * Vᴴ` has rank `card κ`.
  have hrankP : P.rank = #{i | hA.eigenvalues i ∈ Ω} :=
    IsIdempotentElem.rank_eq_of_trace_eq hP.isIdempotentElem <| by
      rw [hA.trace_cfc]
      simp [Set.indicator_apply, apply_ite, Finset.sum_boole]
  have hrankQ : (V * Vᴴ).rank = Fintype.card κ :=
    IsIdempotentElem.rank_eq_of_trace_eq hQ.isIdempotentElem <| by
      rw [trace_mul_comm, hV, trace_one]
  rw [IsIdempotentElem.eq_of_mul_eq_of_rank_le hP.isIdempotentElem hQ.isIdempotentElem hPQ hQP
    (by omega)]
  ext i j
  simp [V, Matrix.mul_apply, vecMulVec_apply, Matrix.sum_apply]

/-- The spectral projector `cfc (Ω.indicator 1) A` of a Hermitian matrix is `∑ vᵢ vᵢᴴ` over the
vectors `vᵢ` of the orthonormal eigenvector basis `hA.eigenvectorBasis` with eigenvalue in `Ω`. -/
theorem cfc_indicator_eq_sum_vecMulVec_eigenvectorBasis (hA : A.IsHermitian) (Ω : Set ℝ)
    [DecidablePred (· ∈ Ω)] :
    cfc (Ω.indicator 1) A = ∑ i with hA.eigenvalues i ∈ Ω,
      vecMulVec ⇑(hA.eigenvectorBasis i) (star ⇑(hA.eigenvectorBasis i)) := by
  rw [Finset.sum_subtype _ fun i ↦ Finset.mem_filter_univ i]
  exact hA.cfc_indicator_eq_sum_vecMulVec
    (v := fun i : {i // hA.eigenvalues i ∈ Ω} ↦ hA.eigenvectorBasis i)
    (hA.eigenvectorBasis.orthonormal.comp _ Subtype.val_injective)
    (fun i ↦ eigenspace_le_pointSpectralSubspace i.property
      (mem_eigenspace_iff.mpr (hA.toEuclideanLin_eigenvectorBasis i)))
    (by rw [Fintype.card_subtype])

/-- **The spectral projector onto a simple eigenvalue.** If at most one eigenvalue of a Hermitian
matrix `A`, counted with multiplicity, lies in `Ω`, and `θ` is a unit eigenvector of `A` whose
eigenvalue lies in `Ω`, then the spectral projector `cfc (Ω.indicator 1) A` is `θ θᴴ`. -/
theorem cfc_indicator_eq_vecMulVec (hA : A.IsHermitian) {Ω : Set ℝ} [DecidablePred (· ∈ Ω)]
    {θ : EuclideanSpace 𝕜 n}
    (hθ : ‖θ‖ = 1) {μ : ℝ} (hθμ : toEuclideanLin A θ = (μ : 𝕜) • θ) (hμ : μ ∈ Ω)
    (hcard : #{i | hA.eigenvalues i ∈ Ω} ≤ 1) :
    cfc (Ω.indicator 1) A = vecMulVec ⇑θ (star ⇑θ) := by
  simpa using hA.cfc_indicator_eq_sum_vecMulVec (κ := Unit) (v := fun _ ↦ θ)
    ⟨fun _ ↦ hθ, fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
    (fun _ ↦ eigenspace_le_pointSpectralSubspace hμ (mem_eigenspace_iff.mpr hθμ))
    (by simpa using hcard)

end Matrix.IsHermitian
