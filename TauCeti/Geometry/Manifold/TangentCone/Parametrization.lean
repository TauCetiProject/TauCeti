/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Geometry.Manifold.TangentCone.Basic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The tangent space of a parametrized subset

Let `s` be a subset of a manifold `M` and `y` a point of `s`. A differentiable map `M → M` that
fixes the points of `s` near `y` has a differential at `y` that fixes the tangent vectors of `s`,
the span of its tangent cone (`HasMFDerivAt.apply_eq_self_of_mem_span_mtangentConeAt`).

Suppose that `J : P × V → M` is differentiable at `0` and that the slice `v ↦ J (0, v)` parametrizes
`s` near `y`: every point `z` of `s` near `y` is `J (0, ρ z)`, for a map `ρ : M → V` differentiable
at `y` with `ρ y = 0`. Then `z ↦ J (0, ρ z)` fixes the points of `s`, so the tangent space of `s` at
`y` lies in the range of the partial derivative of `J` in the variable of `V`
(`TauCeti.span_mtangentConeAt_le_range_mfderiv_comp_inr`). This applies to families of subsets with
parameters in `P`, such as the strata of a space with corners in the directions of its depth
coordinates.

## Main results

* `HasMFDerivAt.apply_eq_self_of_mem_span_mtangentConeAt`: the differential of a map that fixes a
  set fixes its tangent vectors.
* `TauCeti.span_mtangentConeAt_le_range_mfderiv_comp_inr`: the tangent space of a set parametrized
  by a slice of a map lies in the range of the partial derivative.
-/

public section

open Set Topology
open scoped Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M]

/-- **The differential of a map that fixes a set fixes its tangent vectors.** If `f : M → M` has
derivative `f'` at a point `y` of `s`, and `f z = z` for the points `z` of `s` near `y`, then `f'`
fixes every vector in the span of the tangent cone of `s` at `y`. -/
theorem HasMFDerivAt.apply_eq_self_of_mem_span_mtangentConeAt {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] {I : ModelWithCorners 𝕜 E H} {f : M → M}
    {s : Set M} {y : M} {f' : TangentSpace I y →L[𝕜] TangentSpace I (f y)}
    (h : HasMFDerivAt I I f y f') (hy : y ∈ s) (hfix : ∀ᶠ z in 𝓝[s] y, f z = z) {v : E}
    (hv : v ∈ Submodule.span 𝕜 (TauCeti.mtangentConeAt I s y)) :
    (f' (v : TangentSpace I y) : E) = v := by
  have hid := ((hasMFDerivAt_id (I := I) y).hasMFDerivWithinAt (s := s)).congr_of_eventuallyEq
    hfix (hfix.self_of_nhdsWithin hy)
  have hle : Submodule.span 𝕜 (TauCeti.mtangentConeAt I s y) ≤
      LinearMap.eqLocus (f'.toLinearMap : E →ₗ[𝕜] E) LinearMap.id :=
    Submodule.span_le.2 fun w hw ↦ h.hasMFDerivWithinAt.2.unique_on hid.2
      (TauCeti.mtangentConeAt_def I s y ▸ hw)
  exact hle hv

namespace TauCeti

/-- **The tangent space of a parametrized set.** Let `J : P × V → M` be differentiable at `0`, and
let the points `z` of `s` near `y` be the points `J (0, ρ z)`, for a map `ρ : M → V` differentiable
at `y ∈ s` with `ρ y = 0`. Then the tangent space of `s` at `y` lies in the range of the derivative
of `J` at `0` in the direction of `V`. -/
theorem span_mtangentConeAt_le_range_mfderiv_comp_inr {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 E] {I : ModelWithCorners 𝕜 E H} {P V : Type*} [NormedAddCommGroup P]
    [NormedSpace 𝕜 P] [NormedAddCommGroup V] [NormedSpace 𝕜 V] {J : P × V → M}
    (hJ : MDifferentiableAt 𝓘(𝕜, P × V) I J 0) {s : Set M} {y : M} (hy : y ∈ s) {ρ : M → V}
    (hρ : MDifferentiableAt I 𝓘(𝕜, V) ρ y) (hρy : ρ y = 0)
    (hJρ : ∀ᶠ z in 𝓝[s] y, J (0, ρ z) = z) :
    Submodule.span 𝕜 (mtangentConeAt I s y) ≤
      LinearMap.range (((mfderiv 𝓘(𝕜, P × V) I J 0).toLinearMap : P × V →ₗ[𝕜] E).comp
        (.inr 𝕜 P V)) := by
  intro v hv
  let ρ' : TangentSpace I y →L[𝕜] V := mfderiv I 𝓘(𝕜, V) ρ y
  have hinr : HasMFDerivAt 𝓘(𝕜, V) 𝓘(𝕜, P × V) (fun v : V ↦ ((0 : P), v)) (ρ y)
      (ContinuousLinearMap.inr 𝕜 P V) := (hasFDerivAt_prodMk_right (0 : P) (ρ y)).hasMFDerivAt
  have hJ' : HasMFDerivAt 𝓘(𝕜, P × V) I J ((0 : P), ρ y) (mfderiv 𝓘(𝕜, P × V) I J (0, ρ y)) := by
    rw [hρy]
    exact hJ.hasMFDerivAt
  have h := (hJ'.comp y (hinr.comp y hρ.hasMFDerivAt)).apply_eq_self_of_mem_span_mtangentConeAt hy
    hJρ hv
  refine ⟨ρ' v, Eq.trans ?_ h⟩
  rw [hρy]
  rfl

end TauCeti
