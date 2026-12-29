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
# Finite-dimensional projections through Euclidean spaces

The orthogonal projection onto a finite-dimensional subspace `U` of a Hilbert space is `W W†` for
an isometry `W` from a Euclidean space, whose columns form an orthonormal basis of `U`
(`Submodule.exists_linearIsometry_comp_adjoint_eq_starProjection`). Compressing an operator to
finite-dimensional subspaces therefore amounts to replacing it by a matrix.
-/

public section

open ContinuousLinearMap

/-- The orthogonal projection onto a finite-dimensional subspace is `W W†` for an isometry `W` from
a Euclidean space. -/
theorem Submodule.exists_linearIsometry_comp_adjoint_eq_starProjection {𝕜 V : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V] (U : Submodule 𝕜 V)
    [FiniteDimensional 𝕜 U] :
    ∃ (n : ℕ) (W : EuclideanSpace 𝕜 (Fin n) →ₗᵢ[𝕜] V),
      W.toContinuousLinearMap ∘L adjoint W.toContinuousLinearMap = U.starProjection := by
  let W := U.subtypeₗᵢ.comp (stdOrthonormalBasis 𝕜 U).repr.symm.toLinearIsometry
  refine ⟨_, W, ?_⟩
  have hrange : W.toContinuousLinearMap.range = U := by
    -- Forget the isometry structure to apply the range formula for linear equivalences.
    change LinearMap.range
      (U.subtype.comp (stdOrthonormalBasis 𝕜 U).repr.symm.toLinearEquiv.toLinearMap) = U
    rw [LinearEquiv.range_comp, Submodule.range_subtype]
  have h := ContinuousLinearMap.comp_adjoint_eq_starProjection_range
    (B := W.toContinuousLinearMap) W.isometry
  simpa only [hrange] using h
