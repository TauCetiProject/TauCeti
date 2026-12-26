/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.InnerProductSpace.RangeProjection

/-!
# Finite-dimensional projections factor through Euclidean spaces

An orthonormal basis of a finite-dimensional subspace `U` of a Hilbert space `E` is an isometry `W`
from a Euclidean space onto `U`, and `W W†` is the orthogonal projection onto `U`
(`Submodule.exists_linearIsometry_comp_adjoint_eq_starProjection`). For subspaces `U` of `E` and
`U'` of `F` with isometries `W` and `V`, the corner `P_{U'} X P_U` of an operator `X : E → F` is
therefore `V (V† X W) W†`, the image of the matrix `V† X W`.
-/

public section

open scoped InnerProduct

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- The orthogonal projection onto a finite-dimensional subspace is `W W†` for an isometry `W` from
a Euclidean space. -/
theorem Submodule.exists_linearIsometry_comp_adjoint_eq_starProjection (U : Submodule 𝕜 E)
    [FiniteDimensional 𝕜 U] :
    ∃ (n : ℕ) (W : EuclideanSpace 𝕜 (Fin n) →ₗᵢ[𝕜] E),
      W.toContinuousLinearMap ∘L W.toContinuousLinearMap† = U.starProjection := by
  let W := U.subtypeₗᵢ.comp (stdOrthonormalBasis 𝕜 U).repr.symm.toLinearIsometry
  refine ⟨_, W, ?_⟩
  have hrange : W.toContinuousLinearMap.range = U := by
    ext x
    refine ⟨?_, fun hx ↦ ⟨(stdOrthonormalBasis 𝕜 U).repr ⟨x, hx⟩, by simp [W]⟩⟩
    rintro ⟨y, rfl⟩
    exact ((stdOrthonormalBasis 𝕜 U).repr.symm y).property
  have h := ContinuousLinearMap.comp_adjoint_eq_starProjection_range
    (B := W.toContinuousLinearMap) W.isometry
  simpa only [hrange] using h
