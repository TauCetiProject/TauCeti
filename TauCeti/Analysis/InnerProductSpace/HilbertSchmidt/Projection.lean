/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Isometry
import TauCeti.Analysis.Normed.Operator.Compact.Basic

/-!
# The Hilbert–Schmidt energy of an orthogonal projection

The orthogonal projection `P` onto a subspace `U` of a Hilbert space has finite Hilbert–Schmidt
energy exactly when `U` is finite-dimensional. One direction holds because `P` factors through `U`;
for the other, an operator of finite energy is compact, and `P` is the identity on `U`, so the
closed unit ball of `U` is compact.

So a nonzero multiple of the projection onto an infinite-dimensional subspace is never
Hilbert–Schmidt. This is what makes a centred Gaussian measure on a Hilbert space with an
infinite-dimensional Cameron–Martin space singular to its image under `x ↦ c x` for every
nonzero `c ≠ ±1`.

## Main results

* `Submodule.hilbertSchmidtEnergy_starProjection_ne_top_iff`: the energy of `U.starProjection` is
  finite exactly when `U` is finite-dimensional.
-/

public section

open ContinuousLinearMap
open scoped ENNReal

namespace Submodule

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The orthogonal projection onto a subspace `U` has finite Hilbert–Schmidt energy exactly when
`U` is finite-dimensional. -/
theorem hilbertSchmidtEnergy_starProjection_ne_top_iff (U : Submodule 𝕜 E)
    [U.HasOrthogonalProjection] (b : HilbertBasis ι 𝕜 E) :
    U.starProjection.hilbertSchmidtEnergy b ≠ ∞ ↔ FiniteDimensional 𝕜 U := by
  have := b.completeSpace
  refine ⟨fun h ↦ ?_, fun hU ↦ ?_⟩
  · -- The projection is compact, and it is the identity on `U`.
    have hc : IsCompactOperator (U.starProjection ∘L U.subtypeL) :=
      (isCompactOperator_of_hilbertSchmidtEnergy_ne_top h).comp_clm U.subtypeL
    refine hc.finiteDimensional_of_norm_le_mul_norm (C := 1) fun x ↦ ?_
    simp [starProjection_eq_self_iff.2 x.property]
  · -- The projection factors through the finite-dimensional space `U` by a coisometry.
    obtain ⟨_, d, -⟩ := exists_hilbertBasis 𝕜 U
    rw [starProjection, hilbertSchmidtEnergy_comp_coisometry _ _ (fun x ↦ by
      simp [adjoint_orthogonalProjectionOnto]) b d]
    exact hilbertSchmidtEnergy_ne_top _ d

end Submodule
