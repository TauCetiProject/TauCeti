/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

/-!
# The inverse function theorem into the range of a finite-rank operator

Let `T : E →L[𝕜] F` be a continuous linear map of finite rank, and let `σ : G → E` have strict
derivative `σ'` at `y` such that `T ∘ σ'` is injective and the rank of `T` is at most `dim G`.
Then `T ∘ σ` maps every neighbourhood of `y` onto a neighbourhood of `T (σ y)` in the range of `T`
(`HasStrictFDerivAt.eventually_apply_mem_image_comp`). Indeed, `T ∘ σ'` maps `G` injectively into
the range of `T`, whose dimension is at most `dim G`, so it is onto the range, and the inverse
function theorem applies to `T ∘ σ` read in the range of `T`.
-/

public section

open Function Filter Module
open scoped Topology

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **A map of injective derivative into the range of a finite-rank operator is locally onto it.**
Let `σ : G → E` have strict derivative `σ'` at `y`, and let `T : E →L[𝕜] F` have finite rank at
most `dim G` with `T ∘ σ'` injective. Then `T ∘ σ` maps every neighbourhood `W` of `y` onto a
neighbourhood of `T (σ y)` in the range of `T`: for all `v` near `σ y`, `T v` is a value of
`T ∘ σ` on `W`. -/
theorem HasStrictFDerivAt.eventually_apply_mem_image_comp {σ : G → E} {σ' : G →L[𝕜] E} {y : G}
    (hσ : HasStrictFDerivAt σ σ' y) {T : E →L[𝕜] F}
    [FiniteDimensional 𝕜 (LinearMap.range (T : E →ₗ[𝕜] F))]
    (hT : finrank 𝕜 (LinearMap.range (T : E →ₗ[𝕜] F)) ≤ finrank 𝕜 G)
    (hinj : Injective (T.comp σ')) {W : Set G} (hW : W ∈ 𝓝 y) :
    ∀ᶠ v in 𝓝 (σ y), T v ∈ (T ∘ σ) '' W := by
  -- `T ∘ σ'` read in the range of `T` is still injective, so `G` is finite-dimensional.
  have hinj' : Injective (T.rangeRestrict.comp σ') := fun z₁ z₂ h ↦ hinj (by
    simpa using congrArg Subtype.val h)
  have : FiniteDimensional 𝕜 G := .of_injective (T.rangeRestrict.comp σ').toLinearMap hinj'
  have : CompleteSpace G := FiniteDimensional.completeSpace 𝕜 G
  have : CompleteSpace (LinearMap.range (T : E →ₗ[𝕜] F)) := FiniteDimensional.completeSpace 𝕜 _
  -- It is onto the range of `T`, which has dimension at most `dim G`.
  have hsurj : LinearMap.range (T.rangeRestrict.comp σ') = ⊤ :=
    LinearMap.range_eq_top.2 ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (le_antisymm (LinearMap.finrank_le_finrank_of_injective hinj') hT)).1 hinj')
  have hW' : (fun z ↦ T.rangeRestrict (σ z)) '' W ∈ 𝓝 (T.rangeRestrict (σ y)) := by
    have h := image_mem_map (m := fun z ↦ T.rangeRestrict (σ z)) hW
    rwa [(HasStrictFDerivAt.comp y T.rangeRestrict.hasStrictFDerivAt hσ).map_nhds_eq_of_surj
      hsurj] at h
  filter_upwards [T.rangeRestrict.continuous.tendsto (σ y) hW'] with v ⟨z, hzW, hz⟩
  exact ⟨z, hzW, by simpa using congrArg Subtype.val hz⟩
