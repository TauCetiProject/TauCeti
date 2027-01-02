/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.InnerProductSpace.Projection.Diagonal

/-!
# Peaked vectors in subspaces of Euclidean space

A nonzero subspace `M` of `ℓ₂^N`, over `ℝ` or `ℂ`, contains a nonzero vector `x` with a coordinate
of modulus at least `√(dim M / N) ‖x‖`
(`Submodule.exists_mem_ne_zero_finrank_mul_norm_sq_le`). The constant is the best possible one: for
the line spanned by `(1, …, 1)` it is attained.

This bounds from below the norm of the identity from `ℓ₂^N` to `ℓ∞^N` on subspaces, and so the
Gelfand numbers of this identity.

By `Submodule.sum_projectorDiagonal`, the diagonal entries of the orthogonal projector onto
`M` sum to `dim M`, so some entry `M.projectorDiagonal k` is at least `dim M / N`. Projecting
the `k`-th unit vector onto `M` gives a vector `x` with `x k = ‖x‖² = M.projectorDiagonal k`.

## References

* M. Ullrich, Lean-SNumbers (Apache-2.0), <https://github.com/mario-ullrich/Lean-SNumbers>,
  `Examples/IdentityL2Linfty.lean` and its blueprint (proof of Theorem 3.4). The projection
  argument comes from the Bernstein estimate for the identity `ℓ∞^N → ℓ₂^N`.
-/

public section

open Finset Module

namespace Submodule

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]

/-- **Peaked vectors.** A nonzero subspace `M` of `ℓ₂^N` contains a nonzero vector `x` with
`dim M * ‖x‖² ≤ N * ‖x k‖²` for some coordinate `k`. -/
theorem exists_mem_ne_zero_finrank_mul_norm_sq_le {M : Submodule 𝕜 (EuclideanSpace 𝕜 ι)}
    (hM : M ≠ ⊥) :
    ∃ x ∈ M, x ≠ 0 ∧ ∃ k, (finrank 𝕜 M : ℝ) * ‖x‖ ^ 2 ≤ Fintype.card ι * ‖x k‖ ^ 2 := by
  classical
  have hpos : 0 < finrank 𝕜 M := Nat.pos_of_ne_zero fun h ↦ hM (finrank_eq_zero.mp h)
  have hne : (univ : Finset ι).Nonempty := by
    by_contra h
    have hsum := M.sum_projectorDiagonal
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at hsum
    exact hpos.ne (by exact_mod_cast hsum)
  obtain ⟨k, -, hk⟩ : ∃ k ∈ univ, (finrank 𝕜 M : ℝ) ≤ Fintype.card ι * M.projectorDiagonal k :=
    exists_le_of_sum_le hne (by rw [← mul_sum, M.sum_projectorDiagonal]; simp)
  refine ⟨_, M.starProjection_apply_mem (EuclideanSpace.single k 1), fun h ↦ ?_, k, ?_⟩
  · rw [M.projectorDiagonal_eq_norm_sq, h, norm_zero, zero_pow two_ne_zero, mul_zero] at hk
    exact hpos.not_ge (by exact_mod_cast hk)
  · have hs := M.projectorDiagonal_nonneg k
    rw [← M.projectorDiagonal_eq_norm_sq, ← M.ofReal_projectorDiagonal, RCLike.norm_ofReal,
      abs_of_nonneg hs, sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hk hs

end Submodule
