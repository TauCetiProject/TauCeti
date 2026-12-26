/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Isometries out of finite-dimensional inner product spaces, by dimension

Two finite-dimensional inner product spaces over `𝕜` of the same dimension are linearly isometric
(`LinearIsometryEquiv.ofFinrankEq`): match their standard orthonormal bases. This is the isometric
counterpart of Mathlib's `ContinuousLinearEquiv.ofFinrankEq`. For instance, an inner product space
of dimension one over `ℝ` is linearly isometric to the line `ℝ`.

Consequently every finite-dimensional inner product space embeds isometrically into every
infinite-dimensional one, complete or not
(`TauCeti.nonempty_linearIsometry_of_not_finiteDimensional`).
-/

public section

open Module

namespace LinearIsometryEquiv

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- A linear isometry equivalence between two finite-dimensional inner product spaces of the same
dimension, matching their standard orthonormal bases. -/
noncomputable def ofFinrankEq (h : finrank 𝕜 E = finrank 𝕜 F) : E ≃ₗᵢ[𝕜] F :=
  (stdOrthonormalBasis 𝕜 E).equiv (stdOrthonormalBasis 𝕜 F) (finCongr h)

end LinearIsometryEquiv

namespace TauCeti

/-- A finite-dimensional inner product space embeds linearly and isometrically into every
infinite-dimensional inner product space over the same field. No completeness is needed. -/
theorem nonempty_linearIsometry_of_not_finiteDimensional {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] (hF : ¬FiniteDimensional 𝕜 F) :
    Nonempty (E →ₗᵢ[𝕜] F) := by
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_rank (R := 𝕜) (M := F) (n := finrank 𝕜 E)
    (Cardinal.natCast_lt_aleph0.le.trans (not_lt.1 (mt rank_lt_aleph0_iff.1 hF)))
  have := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range v)
  have h : finrank 𝕜 E = finrank 𝕜 (Submodule.span 𝕜 (Set.range v)) := by
    rw [finrank_span_eq_card hv, Fintype.card_fin]
  exact ⟨(Submodule.span 𝕜 (Set.range v)).subtypeₗᵢ.comp
    (LinearIsometryEquiv.ofFinrankEq h).toLinearIsometry⟩

end TauCeti
