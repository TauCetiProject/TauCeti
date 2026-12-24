/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Trace
public import TauCeti.Analysis.InnerProductSpace.PointSpectrum

/-!
# Traces over point-spectral subspaces

Let `A` be a symmetric operator on a finite-dimensional inner product space and `W` its
point-spectral subspace selected by a set `Ω ⊆ ℝ`, the span of the eigenvectors whose eigenvalues
lie in `Ω`. For every projection `P` onto `W`, orthogonal or not, the trace of `A ∘ P` is the sum
of the eigenvalues of `A` in `Ω`, counted with multiplicity. Computing the same trace in another
basis, adapted to a complement of `W` chosen for the problem at hand rather than to the eigenbasis,
evaluates sums of eigenvalues, such as the sum of the `k` largest ones, from coordinates.

## Main results

* `LinearMap.IsSymmetric.trace_comp_eq_sum_eigenvalues`: `tr (A ∘ P)` is the sum of the
  eigenvalues of `A` in `Ω`.
-/

public section

open scoped InnerProductSpace

namespace LinearMap.IsSymmetric

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {A : Module.End 𝕜 E}

/-- **The trace over a point-spectral subspace.** Let `P` be a projection, not necessarily
orthogonal, onto the point-spectral subspace of a symmetric operator `A` selected by `Ω`: it takes
values in that subspace and fixes it. Then `tr (A ∘ P)` is the sum of the eigenvalues of `A` in
`Ω`, counted with multiplicity. -/
theorem trace_comp_eq_sum_eigenvalues (hA : A.IsSymmetric) {n : ℕ}
    (hn : Module.finrank 𝕜 E = n) {Ω : Set ℝ} [DecidablePred (· ∈ Ω)] {P : Module.End 𝕜 E}
    (hPmem : ∀ x, P x ∈ A.pointSpectralSubspace Ω)
    (hP : ∀ x ∈ A.pointSpectralSubspace Ω, P x = x) :
    LinearMap.trace 𝕜 E (A ∘ₗ P) =
      ∑ i with hA.eigenvalues hn i ∈ Ω, (hA.eigenvalues hn i : 𝕜) := by
  classical
  set b := hA.eigenvectorBasis hn
  rw [LinearMap.trace_eq_sum_inner _ b, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  -- In the eigenbasis, the diagonal entry at `i` is `μᵢ ⟪bᵢ, P bᵢ⟫`.
  have hbi : b i ∈ A.eigenspace (hA.eigenvalues hn i : 𝕜) :=
    Module.End.mem_eigenspace_iff.mpr (hA.apply_eigenvectorBasis hn i)
  rw [LinearMap.comp_apply, ← hA, hA.apply_eigenvectorBasis, inner_smul_left, RCLike.conj_ofReal]
  split_ifs with hi
  · rw [hP _ (Module.End.eigenspace_le_pointSpectralSubspace hi hbi), inner_self_eq_norm_sq_to_K,
      b.orthonormal.1 i]
    simp
  · rw [(hA.isOrtho_pointSpectralSubspace disjoint_compl_left).inner_eq
      (Module.End.eigenspace_le_pointSpectralSubspace (Ω := Ωᶜ) hi hbi) (hPmem _), mul_zero]

end LinearMap.IsSymmetric
