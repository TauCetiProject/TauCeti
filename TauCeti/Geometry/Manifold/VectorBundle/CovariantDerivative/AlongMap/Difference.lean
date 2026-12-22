/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Basic

/-!
# Changing the connection in a covariant derivative along a map

Two covariant derivatives `∇` and `∇'` on a vector bundle `B → M` differ by a tensor, their
difference `Δ = CovariantDerivative.difference ∇ ∇'`, with `Δ_y(σ y, w) = ∇_w σ - ∇'_w σ`. For a
map `f : N → M` and a section `V` of `B` along `f`, the covariant derivatives of `V` along `f`
differ by the pullback of the same tensor:

`∇_v V - ∇'_v V = Δ_(f x)(V x, df v)`   for `v ∈ T_x N`

(`CovariantDerivative.alongMap_sub_alongMap`). Read in the preferred trivialization at `f x`, the
two derivatives have the same coordinate term, and the difference of their Christoffel forms is `Δ`
(`TauCeti.Manifold.christoffelForm_sub_christoffelForm`). This is the version for maps of
`CovariantDerivative.alongCurve_sub_alongCurve`.
-/

public section

open Bundle
open scoped Manifold

noncomputable section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace M] [ChartedSpace H M]
  {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace 𝕜 F₀] [FiniteDimensional 𝕜 F₀]
  {B : M → Type*} [TopologicalSpace (TotalSpace F₀ B)]
  [∀ x, AddCommGroup (B x)] [∀ x, Module 𝕜 (B x)] [∀ x, TopologicalSpace (B x)]
  [∀ x, IsTopologicalAddGroup (B x)] [∀ x, ContinuousSMul 𝕜 (B x)]
  [FiberBundle F₀ B] [VectorBundle 𝕜 F₀ B] [ContMDiffVectorBundle 1 F₀ B I]
  (cov cov' : CovariantDerivative I F₀ B)

namespace TauCeti.Manifold

/-- The Christoffel forms of two connections in the same frame differ by their difference
tensor. -/
theorem christoffelForm_sub_christoffelForm {ι : Type*} [Fintype ι] (b : Module.Basis ι 𝕜 F₀)
    {e : Trivialization F₀ (TotalSpace.proj : TotalSpace F₀ B → M)} [MemTrivializationAtlas e]
    {y : M} (hy : y ∈ e.baseSet) (v : B y) :
    christoffelForm b (cov.isCovariantDerivativeOn (s := e.baseSet)) y v -
        christoffelForm b (cov'.isCovariantDerivativeOn (s := e.baseSet)) y v =
      cov.difference cov' y v := by
  have hσ := FiberBundle.mdifferentiableAt_extend I F₀ v
  have h := covariantDerivative_eq_add_christoffelForm b
    (cov.isCovariantDerivativeOn (s := e.baseSet)) hy hσ
  have h' := covariantDerivative_eq_add_christoffelForm b
    (cov'.isCovariantDerivativeOn (s := e.baseSet)) hy hσ
  have hΔ := cov.difference_apply cov' hσ
  rw [h, h', FiberBundle.extend_apply_self, add_sub_add_left_eq_sub] at hΔ
  exact hΔ.symm

end TauCeti.Manifold

namespace CovariantDerivative

variable {F G N : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace G]
  {J : ModelWithCorners 𝕜 F G} [TopologicalSpace N] [ChartedSpace G N]
  (f : N → M) (V : ∀ x, B (f x))

/-- **Changing the connection along a map.** The covariant derivatives of a section `V` along a map
`f` for two connections differ by their difference tensor applied to `V` and the differential of
`f`. No differentiability is needed: the coordinate terms agree and `mfderiv` is `0` where `f` is
not differentiable. -/
theorem alongMap_sub_alongMap (x : N) :
    cov.alongMap J f V x - cov'.alongMap J f V x =
      (cov.difference cov' (f x) (V x)).comp (mfderiv J I f x) := by
  ext v
  rw [sub_apply, alongMap_apply, alongMap_apply, add_sub_add_left_eq_sub,
    ContinuousLinearMap.comp_apply, ← TauCeti.Manifold.christoffelForm_sub_christoffelForm cov cov'
      (Module.finBasis 𝕜 F₀) (FiberBundle.mem_baseSet_trivializationAt F₀ B (f x)), sub_apply]

end CovariantDerivative
