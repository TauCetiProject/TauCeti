/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.LocalMultiplicity

/-!
# The factor of a point in the local equation of the basepoint divisor

Let `α` be a complex curve, `V` an open coordinate patch of `α` with chart `φ`, and `z` a point of
`V`. In an elementary-symmetric chart of `Sym α n`, the divisor `V_z` of the tuples containing `z`
is the vanishing of a product over the points `a` of the tuple
(`TauCeti.exists_basepointIntersectionOrder_eq_analyticOrderAt_prod`). The factor of `a` is
`φ z - φ a` if `a` lies in the patch `V`, and `1` otherwise. This is
`TauCeti.basepointDivisorFactor V φ z a`.

This file studies the factor `x ↦ basepointDivisorFactor V φ z (u x)` of a point `u x` moving
holomorphically with a parameter `x` of a Riemann surface. It vanishes exactly where `u` passes
through `z`, and, where `u` is not constant, does so to the local multiplicity of `u`.

## Main declarations

* `TauCeti.basepointDivisorFactor`: the factor.
* `TauCeti.prod_map_basepointDivisorFactor`: the product of the factors over a tuple involves only
  the points in the patch.
* `TauCeti.basepointDivisorFactor_eq_zero_iff`: it vanishes exactly at `z`.
* `TauCeti.eventually_mdifferentiableAt_basepointDivisorFactor_comp`: the factor of a
  holomorphically moving point is holomorphic.
* `TauCeti.localMultiplicity_basepointDivisorFactor_comp`: where the moving point `u` passes
  through `z`, its factor has the local multiplicity of `u`.
-/

public section

open Filter IsManifold Set
open scoped Manifold Topology

namespace TauCeti

variable {X α : Type*} [TopologicalSpace α] {V : Set α} {φ : OpenPartialHomeomorph α ℂ} {z a : α}

open Classical in
/-- The factor of the point `a` in the local equation of the divisor `V_z` of tuples containing `z`,
for a coordinate patch `V` of `z` with chart `φ`: it is `φ z - φ a` for `a ∈ V`, and `1`
otherwise. -/
noncomputable def basepointDivisorFactor (V : Set α) (φ : OpenPartialHomeomorph α ℂ)
    (z a : α) : ℂ :=
  if a ∈ V then φ z - φ a else 1

/-- The factor of a point of the patch is the difference of the coordinates. -/
theorem basepointDivisorFactor_of_mem (ha : a ∈ V) :
    basepointDivisorFactor V φ z a = φ z - φ a :=
  ite_eq_left ha

/-- The factor of a point off the patch is `1`. -/
theorem basepointDivisorFactor_of_notMem (ha : a ∉ V) : basepointDivisorFactor V φ z a = 1 :=
  ite_eq_right ha

/-- The product of the factors of the points of a tuple is the product of the differences of
coordinates over the points in the patch. -/
theorem prod_map_basepointDivisorFactor [DecidablePred (· ∈ V)] (s : Multiset α) :
    (s.map (basepointDivisorFactor V φ z)).prod =
      ((s.filter (· ∈ V)).map fun a ↦ φ z - φ a).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases ha : a ∈ V
    · simp [basepointDivisorFactor_of_mem ha, ha, ih]
    · simp [basepointDivisorFactor_of_notMem ha, ha, ih]

/-- The factor of a point vanishes exactly when the point is `z`. -/
theorem basepointDivisorFactor_eq_zero_iff (hzV : z ∈ V) (hVφ : V ⊆ φ.source) :
    basepointDivisorFactor V φ z a = 0 ↔ a = z := by
  by_cases hV : a ∈ V
  · rw [basepointDivisorFactor_of_mem hV, sub_eq_zero]
    exact ⟨fun h ↦ φ.injOn (hVφ hV) (hVφ hzV) h.symm, fun h ↦ by rw [h]⟩
  · rw [basepointDivisorFactor_of_notMem hV]
    exact iff_of_false one_ne_zero fun h ↦ hV (h ▸ hzV)

variable [TopologicalSpace X] {u : X → α} {x : X}

/-- Near a parameter sent into `V`, the factor of a moving point `u` is `φ z - φ ∘ u`. -/
theorem basepointDivisorFactor_comp_eventuallyEq (hVo : IsOpen V) (hu : ContinuousAt u x)
    (hx : u x ∈ V) :
    (fun y ↦ basepointDivisorFactor V φ z (u y)) =ᶠ[𝓝 x] fun y ↦ φ z - φ (u y) := by
  filter_upwards [hu.preimage_mem_nhds (hVo.mem_nhds hx)] with y hy
  exact basepointDivisorFactor_of_mem hy

variable [ChartedSpace ℂ α] [IsManifold 𝓘(ℂ) 1 α] [ChartedSpace ℂ X]

/-- Near a parameter sent into `V`, the coordinate `φ ∘ u` of a holomorphically moving point is
holomorphic. -/
private theorem eventually_mdifferentiableAt_chart_comp (hVo : IsOpen V) (hVφ : V ⊆ φ.source)
    (hφ : φ ∈ atlas ℂ α) (hu : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) u y) (hx : u x ∈ V) :
    ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y ↦ φ (u y)) y := by
  filter_upwards [hu, hu.self_of_nhds.continuousAt.preimage_mem_nhds (hVo.mem_nhds hx)]
    with y hy hyV
  exact (mdifferentiableAt_atlas hφ (hVφ hyV)).comp y hy

/-- The factor of a holomorphically moving point is holomorphic near a parameter sent into an open
set `W` that is `V` or disjoint from `V`. -/
theorem eventually_mdifferentiableAt_basepointDivisorFactor_comp (hVo : IsOpen V)
    (hVφ : V ⊆ φ.source) (hφ : φ ∈ atlas ℂ α)
    (hu : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) u y)
    (hW : ∃ W, IsOpen W ∧ u x ∈ W ∧ (W = V ∨ Disjoint W V)) :
    ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y ↦ basepointDivisorFactor V φ z (u y)) y := by
  obtain ⟨W, hWo, hxW, rfl | hWV⟩ := hW
  · filter_upwards [eventually_mdifferentiableAt_chart_comp hVo hVφ hφ hu hxW,
      (basepointDivisorFactor_comp_eventuallyEq (φ := φ) (z := z) hVo
        hu.self_of_nhds.continuousAt hxW).eventuallyEq_nhds] with y hy hyV
    exact (mdifferentiableAt_const.sub hy).congr_of_eventuallyEq hyV
  · filter_upwards [(hu.self_of_nhds.continuousAt.eventually
      (hWo.mem_nhds hxW)).eventually_nhds] with y hy
    refine (mdifferentiableAt_const (c := (1 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [hy] with y' hy'
    exact basepointDivisorFactor_of_notMem (Set.disjoint_left.1 hWV hy')

/-- Where a holomorphically moving point `u` passes through `z`, its factor has the local
multiplicity of `u`. -/
theorem localMultiplicity_basepointDivisorFactor_comp [IsManifold 𝓘(ℂ) 1 X] (hVo : IsOpen V)
    (hzV : z ∈ V) (hVφ : V ⊆ φ.source) (hφ : φ ∈ atlas ℂ α)
    (hu : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) u y) (hux : u x = z) :
    RiemannSurface.localMultiplicity (fun y ↦ basepointDivisorFactor V φ z (u y)) x =
      RiemannSurface.localMultiplicity u x := by
  have hxV : u x ∈ V := hux ▸ hzV
  rw [RiemannSurface.localMultiplicity_congr
      (basepointDivisorFactor_comp_eventuallyEq hVo hu.self_of_nhds.continuousAt hxV),
    RiemannSurface.localMultiplicity_const_sub _
      (eventually_mdifferentiableAt_chart_comp hVo hVφ hφ hu hxV),
    ← Function.comp_def, RiemannSurface.localMultiplicity_comp_of_eventually_mdifferentiableAt
      ((φ.open_source.eventually_mem (hVφ hxV)).mono fun _ hy ↦ mdifferentiableAt_atlas hφ hy) hu,
    RiemannSurface.localMultiplicity_eq_one_of_mem_maximalAtlas (subset_maximalAtlas hφ) (hVφ hxV),
    one_mul]

end TauCeti
