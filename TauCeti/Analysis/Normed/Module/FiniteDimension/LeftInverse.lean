/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.LocallyConvex.HahnBanach

/-!
# Coordinates on a finite-dimensional subspace

A finite-dimensional subspace `L` of a normed space `E` over `ℝ` or `ℂ` is the range of a continuous
linear embedding of any normed space of the same dimension, and by the Hahn-Banach theorem the
embedding has a continuous linear left inverse defined on all of `E`
(`Submodule.exists_leftInverse_range_eq_of_finrank_eq`). The left inverse gives coordinates on `L`
that extend to `E`.
-/

public section

open Function Module

/-- A finite-dimensional subspace `L` of a normed space `E` is the range of a continuous linear map
`i : F → E` with a continuous linear left inverse `p : E → F`, for every normed space `F` with
`dim F = dim L`. -/
theorem Submodule.exists_leftInverse_range_eq_of_finrank_eq {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [FiniteDimensional 𝕜 F] (L : Submodule 𝕜 E) [FiniteDimensional 𝕜 L]
    (h : finrank 𝕜 F = finrank 𝕜 L) :
    ∃ (i : F →L[𝕜] E) (p : E →L[𝕜] F), LeftInverse p i ∧ i.range = L := by
  let e : F ≃L[𝕜] L := ContinuousLinearEquiv.ofFinrankEq h
  obtain ⟨π, hπ⟩ := Submodule.ClosedComplemented.of_finiteDimensional L
  refine ⟨L.subtypeL ∘L (e : F →L[𝕜] L), (e.symm : L →L[𝕜] F) ∘L π, fun t ↦ by simp [hπ], ?_⟩
  ext z
  exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ (e t).property, fun hz ↦ ⟨e.symm ⟨z, hz⟩, by simp⟩⟩
