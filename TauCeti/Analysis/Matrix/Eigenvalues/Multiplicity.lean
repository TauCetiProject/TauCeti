/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.InnerProductSpace.PointSpectrum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Multiplicities of the eigenvalues of a Hermitian matrix

For a Hermitian matrix `A`, the number of indices `i` at which the sorted eigenvalue list
`hA.eigenvalues₀` takes the value `μ` is the dimension of the eigenspace of `A` at `μ`: the
algebraic and geometric multiplicities agree.
Summing over the values in a set `Ω`, the number of eigenvalues in `Ω` is the dimension of the
sum of the eigenspaces at the eigenvalues in `Ω`, the point-spectral subspace selected by `Ω`.
Spectral facts proved for symmetric operators in the language of point-spectral subspaces thus
become counts of matrix eigenvalues.

## Main results

* `Matrix.IsHermitian.card_filter_eigenvalues₀_eq`: the multiplicity of `μ` in the sorted
  eigenvalue list is the dimension of the eigenspace of `A.mulVecLin` at `μ`.
* `Matrix.IsHermitian.finrank_pointSpectralSubspace_toEuclideanLin`: more generally, the number of
  eigenvalues in a set `Ω`, counted with multiplicity, is the dimension of the point-spectral
  subspace of `A.toEuclideanLin` selected by `Ω`.

The proof of `Matrix.IsHermitian.card_filter_eigenvalues₀_eq` is adapted from `count_adjSpectrum`
in `ASGT/GraphSpectra/SpectralTheory.lean` of the project `lean-ASGT`
(https://github.com/bjbraams/lean-ASGT), stated there for adjacency matrices.
-/

public section

open Module

namespace Matrix.IsHermitian

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}

/-- The multiplicity of `μ` in the sorted eigenvalue list of a Hermitian matrix `A` is the
dimension of the eigenspace of `A` at `μ`. -/
theorem card_filter_eigenvalues₀_eq (hA : A.IsHermitian) (μ : ℝ) :
    Finset.card {i | hA.eigenvalues₀ i = μ} =
      finrank 𝕜 (End.eigenspace A.mulVecLin (μ : 𝕜)) := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hA
  have h1 := hT.card_filter_eigenvalues_eq finrank_euclideanSpace (μ : 𝕜)
  have h3 : (End.eigenspace (toEuclideanLin A) (μ : 𝕜)).map
      (WithLp.linearEquiv 2 𝕜 (n → 𝕜)).toLinearMap = End.eigenspace A.mulVecLin (μ : 𝕜) := by
    ext v
    simp only [Submodule.mem_map, End.mem_eigenspace_iff, LinearEquiv.coe_toLinearMap,
      WithLp.coe_linearEquiv, mulVecLin_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa [toLpLin_apply] using congrArg WithLp.ofLp hx
    · intro hv
      exact ⟨WithLp.toLp 2 v, by simp [toLpLin_apply, hv], rfl⟩
  rw [← (LinearEquiv.finrank_eq ((WithLp.linearEquiv 2 𝕜 (n → 𝕜)).ofSubmodules _ _ h3)), ← h1]
  simp only [RCLike.ofReal_inj]
  -- `eigenvalues₀` is `hT.eigenvalues` for another proof of `IsSymmetric`
  rfl

/-- The number of eigenvalues of a Hermitian matrix `A` that lie in a set `Ω`, counted with
multiplicity, is the dimension of the point-spectral subspace of the Euclidean operator
`A.toEuclideanLin` selected by `Ω`, the sum of its eigenspaces at the eigenvalues in `Ω`. -/
theorem finrank_pointSpectralSubspace_toEuclideanLin (hA : A.IsHermitian) (Ω : Set ℝ)
    [DecidablePred (· ∈ Ω)] :
    finrank 𝕜 (End.pointSpectralSubspace (toEuclideanLin A) Ω) =
      Finset.card {i | hA.eigenvalues i ∈ Ω} := by
  rw [(isSymmetric_toEuclideanLin_iff.mpr hA).finrank_pointSpectralSubspace finrank_euclideanSpace,
    Set.ncard_eq_toFinset_card', ← Fintype.card_subtype,
    hA.card_eigenvalues_eq_card_eigenvalues₀ (· ∈ Ω), Set.toFinset_ofPred,
    -- `eigenvalues₀` is defined as the `eigenvalues` of the symmetric operator `toEuclideanLin A`
    eigenvalues₀]

end Matrix.IsHermitian
