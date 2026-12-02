/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates

/-!
# Projections onto eigenspaces in an orthonormal eigenbasis

For an orthonormal eigenbasis `b` of `T`, with `T (b i) = d i • b i`, the orthogonal projection
onto the eigenspace of `λ` keeps the coordinates of index `i` with `d i = λ` and kills the
others, so it commutes with `T`.

## Main results

* `OrthonormalBasis.repr_starProjection_eigenspace_apply_of_eigenbasis`: in an orthonormal
  eigenbasis, the projection onto the eigenspace of `λ` keeps the coordinates of index `i` with
  `d i = λ` and kills the others.
* `OrthonormalBasis.starProjection_eigenspace_apply_apply_of_eigenbasis`: with an orthonormal
  eigenbasis, `P (T y) = λ • P y`.
-/

public section

namespace OrthonormalBasis

open Module.End
open scoped InnerProductSpace

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [Fintype ι]

/-- In an orthonormal eigenbasis `b` of `T`, with `T (b i) = d i • b i`, the orthogonal projection
onto the eigenspace of `λ` keeps the coordinates of index `i` with `d i = λ` and kills the
others. -/
theorem repr_starProjection_eigenspace_apply_of_eigenbasis (b : OrthonormalBasis ι 𝕜 E)
    {T : E →ₗ[𝕜] E} {d : ι → 𝕜} (hbd : ∀ i, T (b i) = d i • b i) (lam : 𝕜)
    [(eigenspace T lam).HasOrthogonalProjection] (x : E) (i : ι) :
    b.repr ((eigenspace T lam).starProjection x) i = if d i = lam then b.repr x i else 0 := by
  split_ifs with h
  · -- `b i` lies in the eigenspace, to which `x - P x` is orthogonal.
    have hi : b i ∈ eigenspace T lam := by rw [mem_eigenspace_iff, hbd, h]
    have h0 := (eigenspace T lam).starProjection_inner_eq_zero x (b i) hi
    rw [inner_sub_left, sub_eq_zero] at h0
    rw [b.repr_apply_apply, b.repr_apply_apply, ← inner_conj_symm, ← h0, inner_conj_symm]
  · -- `P x` is an eigenvector of `λ`, so its coordinate of index `i` satisfies
    -- `λ * c = d i * c`.
    have hc := b.repr_apply_of_eigenbasis T hbd ((eigenspace T lam).starProjection x) i
    rw [mem_eigenspace_iff.1 ((eigenspace T lam).starProjection_apply_mem x), map_smul,
      PiLp.smul_apply, smul_eq_mul] at hc
    exact (mul_eq_mul_right_iff.1 hc).resolve_left (Ne.symm h)

/-- With an orthonormal eigenbasis, the orthogonal projection `P` onto the eigenspace of `λ`
satisfies `P (T y) = λ • P y`; in particular it commutes with `T`. -/
theorem starProjection_eigenspace_apply_apply_of_eigenbasis (b : OrthonormalBasis ι 𝕜 E)
    {T : E →ₗ[𝕜] E} {d : ι → 𝕜} (hbd : ∀ i, T (b i) = d i • b i) (lam : 𝕜)
    [(eigenspace T lam).HasOrthogonalProjection] (y : E) :
    (eigenspace T lam).starProjection (T y) = lam • (eigenspace T lam).starProjection y := by
  refine b.repr.injective (PiLp.ext fun i ↦ ?_)
  rw [map_smul, PiLp.smul_apply, smul_eq_mul, b.repr_starProjection_eigenspace_apply_of_eigenbasis
    hbd, b.repr_starProjection_eigenspace_apply_of_eigenbasis hbd, b.repr_apply_of_eigenbasis T hbd]
  split_ifs with h
  · rw [h]
  · rw [mul_zero]

end OrthonormalBasis
