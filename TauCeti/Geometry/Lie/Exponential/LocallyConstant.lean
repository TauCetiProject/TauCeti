/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Exponential.Classification

/-!
# Local constancy through exponential lines

A function `f` from a locally connected space into the Lie algebra of a finite-dimensional Lie
group is locally constant exactly when all the functions `x ↦ exp (t f(x))`, for `t : ℝ`, are
(`forall_isLocallyConstant_mulInvariantExp_smul_iff`). On a connected component each of these
functions is constant, so the one-parameter subgroups `t ↦ exp (t f(x))` of the points `x` of the
component coincide, and a one-parameter subgroup determines its generator
(`mulInvariantOneParameterSubgroup_injective`). This is how one-parameter subgroups `exp (t ξ)` of a
group of maps into a Lie group, such as a gauge group, detect the local constancy of their
generator `ξ`.
-/

public section

open Manifold
open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G] [BoundarylessManifold I G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- **Local constancy through exponentials.** A function `f` from a locally connected space into
the Lie algebra is locally constant exactly when, for every `t`, the function `x ↦ exp (t f(x))` is
locally constant. -/
theorem forall_isLocallyConstant_mulInvariantExp_smul_iff {X : Type*} [TopologicalSpace X]
    [LocallyConnectedSpace X] {f : X → GroupLieAlgebra I G} :
    (∀ t : ℝ, IsLocallyConstant fun x ↦ mulInvariantExp (I := I) (G := G) (t • f x)) ↔
      IsLocallyConstant f := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  refine ⟨fun h ↦ IsLocallyConstant.of_constant_on_connected_components fun x y hy ↦
      mulInvariantOneParameterSubgroup_injective (I := I) (G := G) <|
        ContinuousMonoidHom.ext fun t ↦ ?_,
    fun h t ↦ h.comp fun Y ↦ mulInvariantExp (I := I) (G := G) (t • Y)⟩
  rw [← ofAdd_toAdd t, mulInvariantOneParameterSubgroup_eq_mulInvariantExp_smul,
    mulInvariantOneParameterSubgroup_eq_mulInvariantExp_smul]
  exact (h _).apply_eq_of_isPreconnected isPreconnected_connectedComponent hy
    mem_connectedComponent
