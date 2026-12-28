/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import TauCeti.Analysis.LocallyConvex.Separation

/-!
# Polynormable spaces are the locally convex spaces

Mathlib has two notions of local convexity for a topological vector space `E` over `𝕜 = ℝ` or
`ℂ`: `PolynormableSpace 𝕜 E`, saying that the topology of `E` is given by the family of all its
continuous seminorms, and `LocallyConvexSpace 𝕜 E`, saying that every point has a basis of
neighbourhoods that are convex over `𝕜` for the order `ComplexOrder` (whose nonnegative elements
are the nonnegative reals). This file shows that they agree
(`TauCeti.polynormableSpace_iff_locallyConvexSpace`), so that results stated for either class
apply to the other.

A polynormable space is locally convex without any further hypothesis
(`PolynormableSpace.toLocallyConvexSpace`), since its topology has a basis of seminorm balls at
zero. This extends to `ℂ` the low-priority instance Mathlib provides over `ℝ`. Conversely
Mathlib's `LocallyConvexSpace.toPolynormableSpace` presents a locally convex topological vector
space by the gauges of its absolutely convex open neighbourhoods of zero; it is stated for a space
with a compatible real structure, which a `𝕜`-module always carries by restriction of scalars.

A polynormable space over `ℂ`, say, has enough continuous complex seminorms to bound the norm of
every continuous real-linear map into a seminormed space
(`ContinuousLinearMap.exists_seminorm_forall_norm_le`).

The comparison of local convexity over `𝕜` and over `ℝ` is `TauCeti.locallyConvexSpace_RCLike_iff`.
-/

public section

open scoped ComplexOrder

section RCLike

variable (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- A polynormable space over `ℝ` or `ℂ` is locally convex over the same scalars, for the order
`ComplexOrder` on `𝕜`. This is not an instance: Mathlib's `LocallyConvexSpace.toPolynormableSpace`
is an instance in the opposite direction. -/
theorem PolynormableSpace.toLocallyConvexSpace [PolynormableSpace 𝕜 E] :
    LocallyConvexSpace 𝕜 E := by
  let : Module ℝ E := Module.restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 E := IsScalarTower.restrictScalars ℝ 𝕜 E
  have : LocallyConvexSpace ℝ E := (PolynormableSpace.withSeminorms 𝕜 E).toLocallyConvexSpace
  exact TauCeti.locallyConvexSpace_RCLike_iff.mpr inferInstance

namespace TauCeti

/-- A real or complex topological vector space is polynormable, that is, its topology is given by
its continuous seminorms, if and only if it is locally convex over the same scalars. -/
theorem polynormableSpace_iff_locallyConvexSpace [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] :
    PolynormableSpace 𝕜 E ↔ LocallyConvexSpace 𝕜 E := by
  refine ⟨fun _ ↦ PolynormableSpace.toLocallyConvexSpace 𝕜 E, fun _ ↦ ?_⟩
  let : Module ℝ E := Module.restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 E := IsScalarTower.restrictScalars ℝ 𝕜 E
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  exact LocallyConvexSpace.toPolynormableSpace

end TauCeti

end RCLike

open Topology in
/-- **Real-linear maps into normed spaces are bounded by a continuous seminorm.** Let `E` be a
polynormable space over `𝕜`, for instance over `ℂ`, and let `Λ` be a continuous real-linear map from
`E` to a seminormed space. There is a continuous seminorm `ρ` on `E` over `𝕜`, not only over `ℝ`,
with `‖Λ x‖ ≤ ρ x` for all `x`. -/
theorem ContinuousLinearMap.exists_seminorm_forall_norm_le (𝕜 : Type*) {E G : Type*}
    [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
    [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [PolynormableSpace 𝕜 E]
    [SeminormedAddCommGroup G] [NormedSpace ℝ G] (Λ : E →L[ℝ] G) :
    ∃ ρ : Seminorm 𝕜 E, Continuous ρ ∧ ∀ x, ‖Λ x‖ ≤ ρ x := by
  have h : {x | ‖Λ x‖ < 1} ∈ 𝓝 (0 : E) :=
    (isOpen_lt Λ.continuous.norm continuous_const).mem_nhds (by simp)
  obtain ⟨ρ, hρ, hball⟩ := (PolynormableSpace.hasBasis_zero_ball 𝕜 E).mem_iff.1 h
  refine ⟨ρ, hρ, fun x ↦ le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_⟩
  have hr0 : 0 < r := (apply_nonneg ρ x).trans_lt hr
  -- The multiple `r⁻¹ x` lies in the unit ball of `ρ`, on which `‖Λ ·‖ < 1`.
  have hx : r⁻¹ • x ∈ ρ.ball 0 1 := by
    rw [Seminorm.mem_ball_zero, ← algebraMap_smul 𝕜 r⁻¹ x, map_smul_eq_mul, norm_algebraMap',
      Real.norm_of_nonneg (inv_nonneg.2 hr0.le), inv_mul_lt_one₀ hr0]
    exact hr
  have := hball hx
  rw [Set.mem_ofPred_eq, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr0.le),
    inv_mul_lt_one₀ hr0] at this
  exact this.le
