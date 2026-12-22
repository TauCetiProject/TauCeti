/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum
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

The proof compares dimensions. The spectral projector has trace, hence rank, the number `d` of
eigenvalues in `Ω`, so its range, the sum of eigenspaces, has dimension `d`; an orthonormal family
of `d` vectors in it therefore spans it, and the orthogonal projection onto the span of an
orthonormal family is its frame operator `x ↦ ∑ₖ ⟪vₖ, x⟫ vₖ`
(`Orthonormal.toLinearMap_starProjection_eq_frameOperator`), whose matrix is `∑ₖ vₖ vₖᴴ`.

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
  set U := pointSpectralSubspace (toEuclideanLin A) Ω
  -- The spectral projector has rank the number of eigenvalues in `Ω`, which is therefore the
  -- dimension of its range `U`.
  have hrankP : (cfc (Ω.indicator 1) A).rank = #{i | hA.eigenvalues i ∈ Ω} :=
    IsIdempotentElem.rank_eq_of_trace_eq
      (TauCeti.isStarProjection_cfc_indicator A Ω).isIdempotentElem <| by
        rw [hA.trace_cfc]
        simp [Set.indicator_apply, apply_ite, Finset.sum_boole]
  have hU : Module.finrank 𝕜 U = #{i | hA.eigenvalues i ∈ Ω} := by
    rw [← hrankP, rank_eq_finrank_range_toEuclideanLin, hA.toEuclideanLin_cfc_indicator,
      Submodule.range_starProjection]
  -- So the orthonormal family `v` spans `U`.
  have hspan : Submodule.span 𝕜 (Set.range v) = U :=
    Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr (Set.range_subset_iff.mpr hvΩ))
      (by rw [hU, finrank_span_eq_card hv.linearIndependent]; exact hcard)
  -- The matrix `V` whose columns are the vectors `v k` represents the frame operator of `v`.
  set V : Matrix n κ 𝕜 := Matrix.of fun i k ↦ v k i
  have hP : cfc (Ω.indicator 1) A = V * Vᴴ := by
    apply toEuclideanLin.injective
    rw [hA.toEuclideanLin_cfc_indicator, hv.toLinearMap_starProjection_eq_frameOperator hspan,
      toEuclideanLin_mul_conjTranspose_eq_frameOperator]
    rfl
  rw [hP]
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
    (orthonormal_subsingleton_iff.mpr fun _ ↦ hθ)
    (fun _ ↦ eigenspace_le_pointSpectralSubspace hμ (mem_eigenspace_iff.mpr hθμ))
    (by simpa using hcard)

end Matrix.IsHermitian
