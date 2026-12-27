/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Finite
import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# Isometries out of finite-dimensional inner product spaces, by dimension

Two finite-dimensional inner product spaces over `𝕜` of the same dimension are linearly isometric
(`LinearIsometryEquiv.ofFinrankEq`): match their standard orthonormal bases. This is the isometric
counterpart of Mathlib's `ContinuousLinearEquiv.ofFinrankEq`. For instance, an inner product space
of dimension one over `ℝ` is linearly isometric to the line `ℝ`.

The isometry can be chosen to carry a given subspace onto any given subspace of the same dimension,
and hence its orthogonal complement onto the orthogonal complement
(`Submodule.exists_linearIsometryEquiv_map_eq`).

Consequently a finite-dimensional inner product space `E` embeds isometrically into every inner
product space `F` with `dim E ≤ dim F`, complete or not
(`TauCeti.nonempty_linearIsometry_of_finrank_le_rank`), and in particular into every
infinite-dimensional one (`TauCeti.nonempty_linearIsometry_of_not_finiteDimensional`).
-/

public section

open Module

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

namespace LinearIsometryEquiv

/-- A linear isometry equivalence between two finite-dimensional inner product spaces of the same
dimension, matching their standard orthonormal bases. -/
noncomputable def ofFinrankEq (h : finrank 𝕜 E = finrank 𝕜 F) : E ≃ₗᵢ[𝕜] F :=
  (stdOrthonormalBasis 𝕜 E).equiv (stdOrthonormalBasis 𝕜 F) (finCongr h)

end LinearIsometryEquiv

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
  let L : E ≃ₗᵢ[𝕜] F := (LinearIsometryEquiv.ofSurjective k
    (LinearMap.surjective_of_injective (f := k.toLinearMap) k.injective)).trans l
  have hL (p : P) : L p = m p := by
    rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.coe_ofSurjective, hk,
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

namespace TauCeti

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- A finite-dimensional inner product space embeds linearly and isometrically into every inner
product space over the same field of at least the same dimension, which may be an infinite
cardinal. No completeness is needed. -/
theorem nonempty_linearIsometry_of_finrank_le_rank
    (h : (finrank 𝕜 E : Cardinal) ≤ Module.rank 𝕜 F) : Nonempty (E →ₗᵢ[𝕜] F) := by
  obtain ⟨N, -, hN⟩ := Submodule.exists_le_rank_eq (M := (⊤ : Submodule 𝕜 F))
    (k := finrank 𝕜 E) (by rwa [rank_top])
  have : FiniteDimensional 𝕜 N := Module.finite_of_rank_eq_nat hN
  exact ⟨N.subtypeₗᵢ.comp
    (LinearIsometryEquiv.ofFinrankEq (finrank_eq_of_rank_eq hN).symm).toLinearIsometry⟩

/-- A finite-dimensional inner product space embeds linearly and isometrically into every
infinite-dimensional inner product space over the same field. No completeness is needed. -/
theorem nonempty_linearIsometry_of_not_finiteDimensional (hF : ¬FiniteDimensional 𝕜 F) :
    Nonempty (E →ₗᵢ[𝕜] F) :=
  nonempty_linearIsometry_of_finrank_le_rank
    (Cardinal.natCast_lt_aleph0.le.trans (not_lt.1 (mt rank_lt_aleph0_iff.1 hF)))

end TauCeti
