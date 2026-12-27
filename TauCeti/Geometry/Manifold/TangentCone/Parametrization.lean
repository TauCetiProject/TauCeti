/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Geometry.Manifold.LocallyFlat.Basic
public import TauCeti.Geometry.Manifold.TangentCone.Basic
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The tangent space of a parametrized subset

Let `s` be a subset of a manifold `M` and `y` a point of `s`. A differentiable map `M → M` that
fixes the points of `s` near `y` has a differential at `y` that fixes the tangent vectors of `s`,
the span of its tangent cone (`HasMFDerivAt.apply_eq_self_of_mem_span_mtangentConeAt`).

Suppose that `J : V → M` is differentiable at `0` and parametrizes `s` near `y`: every point `z` of
`s` near `y` is `J (ρ z)`, for a map `ρ : M → V` differentiable at `y` with `ρ y = 0`. Then
`z ↦ J (ρ z)` fixes the points of `s`, so the tangent space of `s` at `y` lies in the range of the
derivative of `J` (`MDifferentiableAt.span_mtangentConeAt_le_range_mfderiv`). When `J` is defined on
a product `P × V` and its slice `v ↦ J (0, v)` parametrizes `s`, the tangent space lies in the range
of the partial derivative of `J` in the variable of `V`
(`MDifferentiableAt.span_mtangentConeAt_le_range_mfderiv_comp_inr`). This applies to families of
subsets with parameters in `P`, such as the strata of a space with corners in the directions of its
depth coordinates.

A subset flattened by a `C^n` chart onto a finite-dimensional linear subspace has such a
parametrization (`TauCeti.IsSliceChart.exists_parametrization`).

## Main results

* `HasMFDerivAt.apply_eq_self_of_mem_span_mtangentConeAt`: the differential of a map that fixes a
  set fixes its tangent vectors.
* `MDifferentiableAt.span_mtangentConeAt_le_range_mfderiv`: the tangent space of a parametrized
  set lies in the range of the derivative of the parametrization.
* `MDifferentiableAt.span_mtangentConeAt_le_range_mfderiv_comp_inr`: the tangent space of a
  set parametrized by a slice of a map lies in the range of the partial derivative.
* `TauCeti.IsSliceChart.exists_parametrization`: a subset flattened by a `C^n` chart onto a linear
  subspace is parametrized by a map of class `C^n`, whose derivative reaches the tangent space.
-/

public section

open Function Module Set Topology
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

/-- **The tangent space of a parametrized set.** Let `J : V → M` be differentiable at `0`, and let
the points `z` of `s` near `y` be the points `J (ρ z)`, for a map `ρ : M → V` differentiable at
`y ∈ s` with `ρ y = 0`. Then the tangent space of `s` at `y` lies in the range of the derivative of
`J` at `0`. -/
theorem MDifferentiableAt.span_mtangentConeAt_le_range_mfderiv {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] {I : ModelWithCorners 𝕜 E H} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] {J : V → M} (hJ : MDifferentiableAt 𝓘(𝕜, V) I J 0)
    {s : Set M} {y : M} (hy : y ∈ s) {ρ : M → V} (hρ : MDifferentiableAt I 𝓘(𝕜, V) ρ y)
    (hρy : ρ y = 0) (hJρ : ∀ᶠ z in 𝓝[s] y, J (ρ z) = z) :
    Submodule.span 𝕜 (TauCeti.mtangentConeAt I s y) ≤
      LinearMap.range ((mfderiv 𝓘(𝕜, V) I J 0).toLinearMap : V →ₗ[𝕜] E) := by
  intro v hv
  let ρ' : TangentSpace I y →L[𝕜] V := mfderiv I 𝓘(𝕜, V) ρ y
  have hJ' : HasMFDerivAt 𝓘(𝕜, V) I J (ρ y) (mfderiv 𝓘(𝕜, V) I J (ρ y)) := by
    rw [hρy]
    exact hJ.hasMFDerivAt
  have h := (hJ'.comp y hρ.hasMFDerivAt).apply_eq_self_of_mem_span_mtangentConeAt hy hJρ hv
  refine ⟨ρ' v, Eq.trans ?_ h⟩
  rw [hρy]
  rfl

/-- **The tangent space of a set parametrized by a slice.** Let `J : P × V → M` be differentiable
at `0`, and let the points `z` of `s` near `y` be the points `J (0, ρ z)`, for a map `ρ : M → V`
differentiable at `y ∈ s` with `ρ y = 0`. Then the tangent space of `s` at `y` lies in the range of
the derivative of `J` at `0` in the direction of `V`. -/
theorem MDifferentiableAt.span_mtangentConeAt_le_range_mfderiv_comp_inr {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] {I : ModelWithCorners 𝕜 E H} {P V : Type*}
    [NormedAddCommGroup P] [NormedSpace 𝕜 P] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    {J : P × V → M} (hJ : MDifferentiableAt 𝓘(𝕜, P × V) I J 0) {s : Set M} {y : M} (hy : y ∈ s)
    {ρ : M → V} (hρ : MDifferentiableAt I 𝓘(𝕜, V) ρ y) (hρy : ρ y = 0)
    (hJρ : ∀ᶠ z in 𝓝[s] y, J (0, ρ z) = z) :
    Submodule.span 𝕜 (TauCeti.mtangentConeAt I s y) ≤
      LinearMap.range (((mfderiv 𝓘(𝕜, P × V) I J 0).toLinearMap : P × V →ₗ[𝕜] E).comp
        (.inr 𝕜 P V)) := by
  have hinr : HasMFDerivAt 𝓘(𝕜, V) 𝓘(𝕜, P × V) (fun v : V ↦ ((0 : P), v)) 0
      (ContinuousLinearMap.inr 𝕜 P V) := (hasFDerivAt_prodMk_right (0 : P) 0).hasMFDerivAt
  have hcomp := hJ.hasMFDerivAt.comp (0 : V) hinr
  have h := (hcomp.mdifferentiableAt.span_mtangentConeAt_le_range_mfderiv hy hρ hρy hJρ)
  rwa [hcomp.mfderiv] at h

/-- **Parametrizing a submanifold.** Let the `C^n` chart `q` flatten the set `A` onto a subspace `L`
of dimension `dim F`. Near a point `y` of `A` there are coordinates `ρ` on `A` with values in `F`,
inverted by a map `G` of class `C^n` at `0`, whose derivative at `0` reaches the tangent space of
`A` at `y`. -/
theorem TauCeti.IsSliceChart.exists_parametrization {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {n : WithTop ℕ∞}
    {q : OpenPartialHomeomorph M E} {L : Submodule 𝕜 E} [FiniteDimensional 𝕜 L] {A : Set M}
    (hs : TauCeti.IsSliceChart q (L : Set E) A) (hq : q ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M)
    (hn : n ≠ 0) {y : M} (hyq : y ∈ q.source) (hy : y ∈ A) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F] (hF : finrank 𝕜 F = finrank 𝕜 L) :
    ∃ (ρ : M → F) (G : F → M), ContinuousOn ρ q.source ∧ ρ y = 0 ∧
      ContMDiffAt 𝓘(𝕜, F) 𝓘(𝕜, E) n G 0 ∧ (∀ᶠ v in 𝓝 0, G v ∈ A ∧ ρ (G v) = v) ∧
      (∀ z ∈ q.source ∩ A, G (ρ z) = z) ∧
      Submodule.span 𝕜 (TauCeti.mtangentConeAt 𝓘(𝕜, E) A y) ≤
        LinearMap.range ((mfderiv 𝓘(𝕜, F) 𝓘(𝕜, E) G 0).toLinearMap : F →ₗ[𝕜] E) := by
  obtain ⟨pr, hpr⟩ := Submodule.ClosedComplemented.of_finiteDimensional L
  let e : L ≃L[𝕜] F := .ofFinrankEq hF.symm
  have hyL : q y ∈ L := (hs.mem_iff hyq).1 hy
  let j : F → E := fun v ↦ q y + e.symm v
  have hj : ContDiff 𝕜 n j := contDiff_const.add (L.subtypeL.contDiff.comp e.symm.contDiff)
  have hj0 : j 0 = q y := by simp [j]
  have hjt : ∀ᶠ s in 𝓝 0, j s ∈ q.target := hj.continuous.continuousAt.eventually_mem
    (q.open_target.mem_nhds (hj0 ▸ q.map_source hyq))
  have hG : ContMDiffAt 𝓘(𝕜, F) 𝓘(𝕜, E) n (q.symm ∘ j) 0 :=
    (contMDiffAt_symm_of_mem_maximalAtlas hq (hj0 ▸ q.map_source hyq)).comp 0
      hj.contMDiff.contMDiffAt
  have hρ : ContDiff 𝕜 n fun v : E ↦ e (pr (v - q y)) := by fun_prop
  have hGρ : ∀ z ∈ q.source ∩ A, q.symm (j (e (pr (q z - q y)))) = z := fun z hz ↦ by
    have := hpr ⟨_, L.sub_mem ((hs.mem_iff hz.1).1 hz.2) hyL⟩
    simp only [j, e.symm_apply_apply, this, add_sub_cancel, q.left_inv hz.1]
  refine ⟨fun z ↦ e (pr (q z - q y)), q.symm ∘ j, hρ.continuous.comp_continuousOn q.continuousOn,
    by simp, hG, hjt.mono fun s hsq ↦ ?_, hGρ, ?_⟩
  · refine ⟨(hs.mem_iff (q.map_target hsq)).2 ?_, ?_⟩
    · rw [q.right_inv hsq]
      exact L.add_mem hyL (e.symm s).property
    · simp only [comp_apply, q.right_inv hsq, j, add_sub_cancel_left, hpr, e.apply_symm_apply]
  · refine (hG.mdifferentiableAt hn).span_mtangentConeAt_le_range_mfderiv hy
      ((hρ.contMDiff.contMDiffAt.comp y (contMDiffAt_of_mem_maximalAtlas hq hyq)).mdifferentiableAt
        hn) (by simp) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (q.open_source.mem_nhds hyq)]
      with z hz hzq
    exact hGρ z ⟨hzq, hz⟩
