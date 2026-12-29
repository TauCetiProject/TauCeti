/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Idempotents
public import TauCeti.Algebra.Algebra.Spectrum.Idempotents
import TauCeti.Analysis.Matrix.Eigenvalues.Multiplicity
import TauCeti.LinearAlgebra.Eigenspace.Idempotents
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.RingTheory.Idempotents.Matrix

/-!
# Eigenvalues of combinations of complete orthogonal idempotents

Let `E` be a finite complete orthogonal family of idempotent matrices: `E i * E j = 0` for
`i ≠ j` and `∑ i, E i = 1`. The matrix `∑ i, c i • E i` acts on the range of each `E i` as the
scalar `c i`, so its eigenspace at `μ` has dimension `∑ i with c i = μ, rank (E i)`
(`Matrix.finrank_eigenspace_mulVecLin_sum_smul`), and its characteristic polynomial is
`∏ i, (X - c i) ^ rank (E i)` (`Matrix.charpoly_sum_smul`). For a Hermitian matrix
`M = ∑ i, θ i • E i` with real `θ i`, this computes the sorted eigenvalue list `hM.eigenvalues₀`
as a multiset: each `θ i` occurs `rank (E i)` times, and these counts add up when several `θ i`
coincide (`Matrix.IsHermitian.map_eigenvalues₀_eq_sum_replicate_rank`). Neither symmetry of the
`E i` nor distinctness of the `θ i` is needed. When the `θ i` are distinct, the multiplicity of
`θ i` is exactly `rank (E i)` (`Matrix.IsHermitian.card_filter_eigenvalues₀_eq_rank`). The rank of
an idempotent matrix is its trace (`Matrix.IsIdempotentElem.trace_eq_rank`), which is often the
easier quantity to compute.

This is how a spectrum is read off from a spectral decomposition built from explicit eigenvectors,
or from the primitive idempotents of an association scheme.

## Main results

* `CompleteOrthogonalIdempotents.mulVecLin`: a complete orthogonal family of idempotent matrices
  acts on column vectors as one of idempotent endomorphisms.
* `Matrix.charpoly_sum_smul`: over a field, the characteristic polynomial of `∑ i, c i • E i` is
  `∏ i, (X - c i) ^ rank (E i)`.
* `Matrix.finrank_eigenspace_mulVecLin_sum_smul`: over a field, the eigenspace of
  `∑ i, c i • E i` at `μ` has dimension `∑ i with c i = μ, rank (E i)`.
* `Matrix.IsHermitian.card_filter_eigenvalues₀_eq_sum_rank`: for `M = ∑ i, θ i • E i` Hermitian,
  the multiplicity of `μ` in `hM.eigenvalues₀` is `∑ i with θ i = μ, rank (E i)`.
* `Matrix.IsHermitian.map_eigenvalues₀_eq_sum_replicate_rank`: the multiset of the eigenvalues of
  `M` is `∑ i, replicate (rank (E i)) (θ i)`.
* `Matrix.IsHermitian.card_filter_eigenvalues₀_eq_rank`: for distinct `θ i`, the multiplicity of
  `θ i` is `rank (E i)`.
* `Matrix.IsHermitian.mem_span_setOf_isIdempotentElem`: conversely, every Hermitian matrix is a
  linear combination of idempotents of the subalgebra it generates.

## References

* N. Biggs, *Algebraic Graph Theory*, 2nd ed., Cambridge University Press (1993), Additional
  result 2j, p. 13.
-/

public section

open Module

namespace Matrix

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]

/-- A complete orthogonal family of idempotent matrices acts on column vectors as a complete
orthogonal family of idempotent endomorphisms. -/
theorem _root_.CompleteOrthogonalIdempotents.mulVecLin {R : Type*} [CommSemiring R]
    {E : ι → Matrix n n R} (hE : CompleteOrthogonalIdempotents E) :
    CompleteOrthogonalIdempotents fun i ↦ (E i).mulVecLin := by
  -- Transport the family to endomorphisms along the algebra isomorphism `toLinAlgEquiv'`.
  have hφ (A : Matrix n n R) : toLinAlgEquiv' A = A.mulVecLin :=
    LinearMap.ext fun v ↦ (toLinAlgEquiv'_apply A v).trans (mulVecLin_apply A v).symm
  simpa [Function.comp_def, hφ] using
    hE.map ((toLinAlgEquiv' : Matrix n n R ≃ₐ[R] End R (n → R)) : Matrix n n R →+* End R (n → R))

section Field

variable {K : Type*} [Field K] {E : ι → Matrix n n K}

/-- **Eigenspaces of an idempotent decomposition.** For a complete orthogonal family of
idempotent matrices `E`, the eigenspace of `∑ i, c i • E i` at `μ` has dimension
`∑ i with c i = μ, rank (E i)`. -/
theorem finrank_eigenspace_mulVecLin_sum_smul [DecidableEq K]
    (hE : CompleteOrthogonalIdempotents E) (c : ι → K) (μ : K) :
    finrank K (End.eigenspace (∑ i, c i • E i).mulVecLin μ) = ∑ i with c i = μ, (E i).rank := by
  let φ := (toLinAlgEquiv' : Matrix n n K ≃ₐ[K] End K (n → K))
  have hφ (A : Matrix n n K) : φ A = A.mulVecLin :=
    LinearMap.ext fun v ↦ (toLinAlgEquiv'_apply A v).trans (mulVecLin_apply A v).symm
  have h := hE.mulVecLin.eigenspace_sum_smul c μ
  simp only [← hφ, ← map_smul, ← map_sum] at h
  rw [← hφ, h, hφ, finrank_range_mulVecLin,
    OrthogonalIdempotents.rank_sum hE.toOrthogonalIdempotents]

open Polynomial in
/-- **The characteristic polynomial of an idempotent decomposition.** For a complete orthogonal
family of idempotent matrices `E`, the characteristic polynomial of `∑ i, c i • E i` is
`∏ i, (X - c i) ^ rank (E i)`. The scalars `c i` need not be distinct. -/
theorem charpoly_sum_smul (hE : CompleteOrthogonalIdempotents E) (c : ι → K) :
    (∑ i, c i • E i).charpoly = ∏ i, (X - C (c i)) ^ (E i).rank := by
  have hlin : (∑ i, c i • E i).mulVecLin = ∑ i, c i • (E i).mulVecLin := by
    simp only [mulVecLin, map_sum, map_smul]
  rw [← charpoly_mulVecLin, hlin, hE.mulVecLin.charpoly_sum_smul]
  simp only [finrank_range_mulVecLin]

end Field

variable {𝕜 : Type*} [RCLike 𝕜] {M : Matrix n n 𝕜} {E : ι → Matrix n n 𝕜} {θ : ι → ℝ}

/-- For a Hermitian matrix `M = ∑ i, θ i • E i` with real `θ i` and a complete orthogonal family
of idempotent matrices `E`, the multiplicity of `μ` in the sorted eigenvalue list of `M` is
`∑ i with θ i = μ, rank (E i)`. -/
theorem IsHermitian.card_filter_eigenvalues₀_eq_sum_rank (hM : M.IsHermitian)
    (hE : CompleteOrthogonalIdempotents E) (hME : M = ∑ i, (θ i : 𝕜) • E i) (μ : ℝ) :
    Finset.card {k | hM.eigenvalues₀ k = μ} = ∑ i with θ i = μ, (E i).rank := by
  classical
  rw [hM.card_filter_eigenvalues₀_eq, hME, finrank_eigenspace_mulVecLin_sum_smul hE]
  simp_rw [RCLike.ofReal_inj]

/-- **The spectrum of an idempotent decomposition.** For a Hermitian matrix `M = ∑ i, θ i • E i`
with real `θ i` and a complete orthogonal family of idempotent matrices `E`, the multiset of the
eigenvalues of `M` is `∑ i, replicate (rank (E i)) (θ i)`. -/
theorem IsHermitian.map_eigenvalues₀_eq_sum_replicate_rank (hM : M.IsHermitian)
    (hE : CompleteOrthogonalIdempotents E) (hME : M = ∑ i, (θ i : 𝕜) • E i) :
    Multiset.map hM.eigenvalues₀ Finset.univ.val =
      ∑ i, Multiset.replicate (E i).rank (θ i) := by
  classical
  ext μ
  rw [Multiset.count_map, ← Finset.filter_val, Finset.card_val, Multiset.count_sum']
  simp_rw [Multiset.count_replicate, eq_comm (a := μ)]
  rw [hM.card_filter_eigenvalues₀_eq_sum_rank hE hME, Finset.sum_filter]

/-- For a Hermitian matrix `M = ∑ i, θ i • E i` with distinct real `θ i` and a complete
orthogonal family of idempotent matrices `E`, the multiplicity of `θ i` in the sorted eigenvalue
list of `M` is `rank (E i)`. -/
theorem IsHermitian.card_filter_eigenvalues₀_eq_rank (hM : M.IsHermitian)
    (hE : CompleteOrthogonalIdempotents E) (hME : M = ∑ i, (θ i : 𝕜) • E i)
    (hθ : Function.Injective θ) (i : ι) :
    Finset.card {k | hM.eigenvalues₀ k = θ i} = (E i).rank := by
  classical
  rw [hM.card_filter_eigenvalues₀_eq_sum_rank hE hME, Finset.sum_eq_single_of_mem i (by simp)]
  exact fun j hj hji ↦ absurd (hθ (Finset.mem_filter.1 hj).2) hji

/-- **A Hermitian matrix is a combination of idempotents of the algebra it generates.** The
spectral theorem writes `M` as `∑ i, λ i • P i` with the rank-one eigenprojections `P i`, which
form a complete orthogonal family; grouping them by eigenvalue gives the spectral projections of
`M`, which are polynomials in `M`. -/
theorem IsHermitian.mem_span_setOf_isIdempotentElem (hM : M.IsHermitian) :
    M ∈ Submodule.span 𝕜 {Q | Q ∈ Algebra.adjoin 𝕜 {M} ∧ IsIdempotentElem Q} := by
  let φ := Unitary.conjStarAlgAut 𝕜 (Matrix n n 𝕜) hM.eigenvectorUnitary
  have hP : CompleteOrthogonalIdempotents fun i ↦ φ (single i i 1) :=
    completeOrthogonalIdempotents_single_one.map (φ : Matrix n n 𝕜 →+* Matrix n n 𝕜)
  have hM' : M = ∑ i, (hM.eigenvalues i : 𝕜) • φ (single i i 1) := by
    conv_lhs => rw [hM.spectral_theorem, ← sum_single_eq_diagonal, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← map_smul, smul_single, smul_eq_mul, mul_one, Function.comp_apply]
  have h := hP.sum_smul_mem_span_setOf_isIdempotentElem fun i ↦ (hM.eigenvalues i : 𝕜)
  rwa [← hM'] at h

end Matrix
