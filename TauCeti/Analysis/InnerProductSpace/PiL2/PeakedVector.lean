/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Peaked vectors in subspaces of Euclidean space

A nonzero subspace `M` of `ℓ₂^N`, over `ℝ` or `ℂ`, contains a nonzero vector `x` with a coordinate
of modulus at least `√(dim M / N) ‖x‖`
(`Submodule.exists_mem_ne_zero_finrank_mul_norm_sq_le`). The constant is the best possible one: for
the line spanned by `(1, …, 1)` it is attained.

This bounds from below the norm of the identity from `ℓ₂^N` to `ℓ∞^N` on subspaces, and so the
Gelfand numbers of this identity.

For the proof, let `b` be an orthonormal basis of `M`. The numbers `s k = ∑ᵢ ‖bᵢ k‖²` add up to
`dim M`, so `s k ≥ dim M / N` for some `k`. The vector `x = ∑ᵢ conj (bᵢ k) • bᵢ`, the orthogonal
projection of the `k`-th unit vector to `M`, has `x k = ‖x‖² = s k`.
-/

public section

open Finset Module
open scoped ComplexConjugate

namespace Submodule

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]

/-- **Peaked vectors.** A nonzero subspace `M` of `ℓ₂^N` contains a nonzero vector `x` with
`dim M * ‖x‖² ≤ N * ‖x k‖²` for some coordinate `k`. -/
theorem exists_mem_ne_zero_finrank_mul_norm_sq_le {M : Submodule 𝕜 (EuclideanSpace 𝕜 ι)}
    (hM : M ≠ ⊥) :
    ∃ x ∈ M, x ≠ 0 ∧ ∃ k, (finrank 𝕜 M : ℝ) * ‖x‖ ^ 2 ≤ Fintype.card ι * ‖x k‖ ^ 2 := by
  have hpos : 0 < finrank 𝕜 M := Nat.pos_of_ne_zero fun h ↦ hM (finrank_eq_zero.mp h)
  let b := stdOrthonormalBasis 𝕜 M
  let s : ι → ℝ := fun k ↦ ∑ i, ‖(b i : EuclideanSpace 𝕜 ι) k‖ ^ 2
  have hsum : ∑ k, s k = finrank 𝕜 M := by
    rw [sum_comm]
    simp_rw [← EuclideanSpace.norm_sq_eq, Submodule.norm_coe, b.norm_eq_one]
    simp
  have hne : (univ : Finset ι).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at hsum
    exact hpos.ne (by exact_mod_cast hsum)
  -- Some `s k` is at least the average `dim M / N`.
  obtain ⟨k, -, hk⟩ : ∃ k ∈ univ, (finrank 𝕜 M : ℝ) ≤ Fintype.card ι * s k :=
    exists_le_of_sum_le hne (by rw [← mul_sum, hsum]; simp)
  let w : M := b.repr.symm (WithLp.toLp 2 fun i ↦ conj ((b i : EuclideanSpace 𝕜 ι) k))
  have hw : ‖(w : EuclideanSpace 𝕜 ι)‖ ^ 2 = s k := by
    rw [Submodule.norm_coe]
    simp [w, s, EuclideanSpace.norm_sq_eq]
  have hwk : (w : EuclideanSpace 𝕜 ι) k = ((s k : ℝ) : 𝕜) := by
    simp only [w, ← b.sum_repr_symm]
    simp [s, RCLike.conj_mul]
  have hs : 0 ≤ s k := sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ⟨w, w.property, fun h ↦ ?_, k, ?_⟩
  · rw [h, norm_zero, zero_pow two_ne_zero] at hw
    rw [← hw, mul_zero] at hk
    exact hpos.not_ge (by exact_mod_cast hk)
  · rw [hw, hwk, RCLike.norm_ofReal, abs_of_nonneg hs, sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hk hs

end Submodule
