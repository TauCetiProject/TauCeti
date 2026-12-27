/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Linear isometries sending a subspace to a subspace of the same dimension

Between finite-dimensional inner product spaces of the same dimension there is a linear isometry
equivalence which carries a given subspace onto any given subspace of the same dimension
(`Submodule.exists_linearIsometryEquiv_map_eq`), and hence its orthogonal complement onto the
orthogonal complement.
-/

public section

open Module

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- Let `E` and `F` be finite-dimensional inner product spaces of the same dimension, and let `P`
and `Q` be subspaces of `E` and `F` of the same dimension. Some linear isometry equivalence from
`E` to `F` carries `P` onto `Q`. -/
theorem Submodule.exists_linearIsometryEquiv_map_eq (h : finrank 𝕜 E = finrank 𝕜 F)
    {P : Submodule 𝕜 E} {Q : Submodule 𝕜 F} (hPQ : finrank 𝕜 P = finrank 𝕜 Q) :
    ∃ L : E ≃ₗᵢ[𝕜] F, P.map (L.toLinearEquiv : E →ₗ[𝕜] F) = Q := by
  let l : E ≃ₗᵢ[𝕜] F := (stdOrthonormalBasis 𝕜 E).equiv (stdOrthonormalBasis 𝕜 F) (finCongr h)
  let m : P ≃ₗᵢ[𝕜] Q := (stdOrthonormalBasis 𝕜 P).equiv (stdOrthonormalBasis 𝕜 Q) (finCongr hPQ)
  -- extend the isometry `P ≃ Q ⊆ F ≃ E` to `E`
  let k : E →ₗᵢ[𝕜] E := (l.symm.toLinearIsometry.comp (Q.subtypeₗᵢ.comp m.toLinearIsometry)).extend
  have hk (p : P) : k p = l.symm (m p) := LinearIsometry.extend_apply _ p
  let k' : E ≃ₗᵢ[𝕜] E := LinearIsometryEquiv.ofSurjective k
    (LinearMap.surjective_of_injective (f := k.toLinearMap) k.injective)
  refine ⟨k'.trans l, le_antisymm ?_ fun q hq ↦ ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    have : l (k p) = m ⟨p, hp⟩ := by rw [hk ⟨p, hp⟩, l.apply_symm_apply]
    exact this ▸ (m ⟨p, hp⟩).property
  · refine ⟨m.symm ⟨q, hq⟩, (m.symm ⟨q, hq⟩).property, ?_⟩
    have : l (k (m.symm ⟨q, hq⟩)) = q := by rw [hk, l.apply_symm_apply, m.apply_symm_apply]
    exact this
