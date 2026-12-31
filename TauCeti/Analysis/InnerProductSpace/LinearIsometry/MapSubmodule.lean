/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.InnerProductSpace.LinearIsometry.OfFinrankEq

/-!
# Isometries carrying a given subspace onto a given subspace

A linear isometry between two finite-dimensional inner product spaces of the same dimension can be
chosen to carry a given subspace onto any given subspace of the same dimension, and hence its
orthogonal complement onto the orthogonal complement
(`Submodule.exists_linearIsometryEquiv_map_eq`). It extends an isometry between the two subspaces,
which exists because they have the same dimension (`LinearIsometryEquiv.ofFinrankEq`).
-/

public section

open Module

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- Let `E` and `F` be finite-dimensional inner product spaces of the same dimension, and let `P`
and `Q` be subspaces of `E` and `F` of the same dimension. Some linear isometry equivalence from
`E` to `F` carries `P` onto `Q` and the orthogonal complement of `P` onto that of `Q`. -/
theorem Submodule.exists_linearIsometryEquiv_map_eq (P : Submodule 𝕜 E)
    (h : finrank 𝕜 E = finrank 𝕜 F) {Q : Submodule 𝕜 F} (hPQ : finrank 𝕜 P = finrank 𝕜 Q) :
    ∃ L : E ≃ₗᵢ[𝕜] F, P.map (L.toLinearEquiv : E →ₗ[𝕜] F) = Q ∧
      Pᗮ.map (L.toLinearEquiv : E →ₗ[𝕜] F) = Qᗮ := by
  let l : E ≃ₗᵢ[𝕜] F := .ofFinrankEq h
  let m : P ≃ₗᵢ[𝕜] Q := .ofFinrankEq hPQ
  -- extend the isometry `P ≃ Q ⊆ F ≃ E` to `E`
  let k : E →ₗᵢ[𝕜] E := (l.symm.toLinearIsometry.comp (Q.subtypeₗᵢ.comp m.toLinearIsometry)).extend
  have hk (p : P) : k p = l.symm (m p) := LinearIsometry.extend_apply _ p
  let L : E ≃ₗᵢ[𝕜] F := (k.toLinearIsometryEquiv rfl).trans l
  have hL (p : P) : L p = m p := by
    rw [LinearIsometryEquiv.trans_apply, LinearIsometry.toLinearIsometryEquiv_apply, hk,
      l.apply_symm_apply]
  have hmap : P.map (L.toLinearEquiv : E →ₗ[𝕜] F) = Q := by
    ext q
    simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap,
      LinearIsometryEquiv.coe_toLinearEquiv]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [hL ⟨p, hp⟩]
      exact (m ⟨p, hp⟩).property
    · intro hq
      exact ⟨m.symm ⟨q, hq⟩, (m.symm ⟨q, hq⟩).property, by rw [hL, m.apply_symm_apply]⟩
  exact ⟨L, hmap, by rw [Submodule.map_orthogonal_equiv, hmap]⟩
