/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Subspaces as kernels of surjections onto Euclidean spaces

Every subspace `S` of a finite-dimensional normed space `E` over `ℝ` or `ℂ` is the kernel of a
continuous linear surjection onto a Euclidean space
(`Submodule.exists_continuousLinearMap_surjective_ker_eq`): the quotient map `E → E ⧸ S`
followed by a linear equivalence `E ⧸ S ≃ 𝕜ᵏ`. A submanifold cut out as the preimage of `S` under
a map with surjective differential is thus also cut out as the preimage of `0`.
-/

public section

open Module

namespace Submodule

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]

/-- A subspace `S` of a finite-dimensional space `E` is the kernel of a continuous linear
surjection `L` onto a Euclidean space, `E → E ⧸ S ≃ 𝕜ᵏ`. -/
theorem exists_continuousLinearMap_surjective_ker_eq (S : Submodule 𝕜 E) :
    ∃ (k : ℕ) (L : E →L[𝕜] EuclideanSpace 𝕜 (Fin k)), Function.Surjective L ∧
      LinearMap.ker (L : E →ₗ[𝕜] EuclideanSpace 𝕜 (Fin k)) = S := by
  let e := LinearEquiv.ofFinrankEq (E ⧸ S) (EuclideanSpace 𝕜 (Fin (finrank 𝕜 (E ⧸ S))))
    finrank_euclideanSpace_fin.symm
  refine ⟨_, LinearMap.toContinuousLinearMap (e.toLinearMap ∘ₗ S.mkQ),
    e.surjective.comp S.mkQ_surjective, ?_⟩
  rw [LinearMap.coe_toContinuousLinearMap, LinearMap.ker_comp, LinearEquiv.ker, comap_bot,
    ker_mkQ]

end Submodule
