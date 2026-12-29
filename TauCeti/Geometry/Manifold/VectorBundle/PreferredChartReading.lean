/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.VectorBundle.Submersion

/-!
# A section read in base charts and bundle trivializations

For a section `s`, a base chart `φ` and a bundle trivialization `e`, the function
`y ↦ (e (s (φ⁻¹ y))).2` gives its fibre coordinate. On a chart overlap the base transition
changes the argument and the fibre transition changes the value. The preferred reading at
a point `c` takes `φ = chartAt E c` and `e = trivializationAt F V c`.

## Main definitions and results

* `OpenPartialHomeomorph.vectorSectionChartReading`: the fibre coordinate in a base chart and
  bundle trivialization.
* `OpenPartialHomeomorph.vectorSectionChartReading_eventuallyEq_coordChangeL_apply`: on an
  overlap, the readings are related by the base chart transition and the fibre coordinate change
  `coordChangeL`.
* `TauCeti.preferredChartReading`: the reading of a section in the preferred charts at a point.
* `TauCeti.preferredChartReading_chartAt`: at the chart coordinate of a point `z` of the chart
  source, the reading is `s z` read in the preferred trivialization.
* `TauCeti.contMDiffAt_section_iff_contDiffAt_preferredChartReading`: over a normed model space,
  local regularity of a section is equivalent to regularity of its chart reading.
* `TauCeti.differentiableAt_preferredChartReading`: the chart reading of a section of a `C^1` vector
  bundle is differentiable at the chart coordinates of the points at which the section is
  differentiable, over the base set of the trivialization at `c`.
* `TauCeti.extChartAt_zeroSection_mk` and
  `TauCeti.extChartAt_zeroSection_symm_preferredChartReading`: the chart of the total space at the
  zero vector over `c` sends `s x` to the chart coordinate of `x` and the reading of `s` there, and
  its inverse recovers `s` from the reading.
* `TauCeti.preferredChartReading_chartAt_self`: for a vector bundle, the reading of a section
  vanishing at `c` vanishes at the chart coordinate of `c`.
-/

@[expose] public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

section ChartReading

variable {X K F : Type*} [TopologicalSpace X] [TopologicalSpace K] [TopologicalSpace F]
  {E : X → Type*} [TopologicalSpace (TotalSpace F E)]

namespace OpenPartialHomeomorph

/-- The fibre coordinate of a section in a base chart and a bundle trivialization. -/
def vectorSectionChartReading (c : OpenPartialHomeomorph X K) (t : Trivialization F (π F E))
    (σ : ∀ x, E x) (z : K) : F :=
  (t (TotalSpace.mk' F (c.symm z) (σ (c.symm z)))).2

/-- The chart reading is the fibre coordinate at the inverse chart point. -/
theorem vectorSectionChartReading_apply (c : OpenPartialHomeomorph X K)
    (t : Trivialization F (π F E)) (σ : ∀ x, E x) (z : K) :
    c.vectorSectionChartReading t σ z = (t (TotalSpace.mk' F (c.symm z) (σ (c.symm z)))).2 :=
  rfl

/-- Evaluating the chart reading at a chart coordinate gives the section in the chosen frame. -/
@[simp]
theorem vectorSectionChartReading_apply_chart (c : OpenPartialHomeomorph X K)
    (t : Trivialization F (π F E)) (σ : ∀ x, E x) {y : X} (hy : y ∈ c.source) :
    c.vectorSectionChartReading t σ (c y) = (t (TotalSpace.mk' F y (σ y))).2 := by
  rw [c.vectorSectionChartReading_apply, c.left_inv hy]

open Filter Topology

/-- On a chart overlap the second reading is obtained by applying the fibre coordinate
change to the first reading in the new base coordinate. -/
theorem vectorSectionChartReading_eventuallyEq_coordChangeL_apply {H : Type*} [TopologicalSpace H]
    (c' : OpenPartialHomeomorph X H) {c : OpenPartialHomeomorph X K} (R : Type*) [Semiring R]
    [AddCommMonoid F] [Module R F] [∀ z, AddCommMonoid (E z)] [∀ z, Module R (E z)]
    {t t' : Trivialization F (π F E)} [t.IsLinear R] [t'.IsLinear R] {x : X} (hx : x ∈ c.source)
    (hx' : x ∈ c'.source) (hxt : x ∈ t.baseSet) (hxt' : x ∈ t'.baseSet) (σ : ∀ x, E x) :
    c'.vectorSectionChartReading t' σ =ᶠ[𝓝 (c' x)] fun z ↦ t.coordChangeL R t' (c'.symm z)
      (c.vectorSectionChartReading t σ (c (c'.symm z))) := by
  filter_upwards [c'.tendsto_symm hx' (((c.open_source.inter t.open_baseSet).inter
    t'.open_baseSet).mem_nhds ⟨⟨hx, hxt⟩, hxt'⟩)] with z hz
  rw [c'.vectorSectionChartReading_apply, c.vectorSectionChartReading_apply_chart t σ hz.1.1,
    t.coordChangeL_apply' t' ⟨hz.1.2, hz.2⟩]
  -- `coordChange` is by definition `t' (t.symm _)`, which is the form `coordChangeL_apply'` gives.
  exact (t.coordChange_apply_snd t' (p := ⟨_, σ (c'.symm z)⟩) hz.1.2).symm

end OpenPartialHomeomorph

end ChartReading

namespace TauCeti

section FiberBundle

variable {E M F : Type*} [TopologicalSpace E] [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace F] {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V]

variable (E F) in
/-- The reading of a section `s` in the preferred manifold chart and the preferred trivialization
at `c`: the function `y ↦ (e_c (s (φ_c⁻¹ y))).2` on the model space, where `φ_c = chartAt E c` and
`e_c = trivializationAt F V c`. -/
def preferredChartReading (s : ∀ x, V x) (c : M) (y : E) : F :=
  (chartAt E c).vectorSectionChartReading (trivializationAt F V c) s y

variable (E F) in
/-- The preferred chart reading uses the preferred base chart and bundle trivialization. -/
theorem preferredChartReading_eq_vectorSectionChartReading (s : ∀ x, V x) (c : M) :
    preferredChartReading E F s c =
      (chartAt E c).vectorSectionChartReading (trivializationAt F V c) s :=
  rfl

variable (E F) in
theorem preferredChartReading_apply (s : ∀ x, V x) (c : M) (y : E) :
    preferredChartReading E F s c y =
      (trivializationAt F V c
        (TotalSpace.mk' F ((chartAt E c).symm y) (s ((chartAt E c).symm y)))).2 :=
  (rfl)

variable (E F) in
/-- The reading of `s` at `c` is the reading of `s` in the preferred trivialization at `c`,
composed with the inverse of the preferred chart at `c`. -/
theorem preferredChartReading_eq_comp (s : ∀ x, V x) (c : M) :
    preferredChartReading E F s c =
      (fun z ↦ (trivializationAt F V c ⟨z, s z⟩).2) ∘ (chartAt E c).symm :=
  funext (preferredChartReading_apply E F s c)

variable (E F) in
/-- At the chart coordinate of a point `z` of the chart source, the reading of `s` at `c` is `s z`
read in the preferred trivialization at `c`. -/
theorem preferredChartReading_chartAt (s : ∀ x, V x) {c z : M} (hz : z ∈ (chartAt E c).source) :
    preferredChartReading E F s c (chartAt E c z) = (trivializationAt F V c ⟨z, s z⟩).2 := by
  rw [preferredChartReading_apply, (chartAt E c).left_inv hz]

end FiberBundle

section Smoothness

variable {𝕜 E F M : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace M] [ChartedSpace E M] {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V]

/-- A section is `C^n` at a point exactly when its preferred chart reading is `C^n` at the
corresponding chart coordinate. -/
theorem contMDiffAt_section_iff_contDiffAt_preferredChartReading {n : ℕ∞ω} {s : ∀ y, V y} {x : M} :
    ContMDiffAt 𝓘(𝕜, E) (𝓘(𝕜, E).prod 𝓘(𝕜, F)) n (fun y ↦ TotalSpace.mk' F y (s y)) x ↔
      ContDiffAt 𝕜 n (preferredChartReading E F s x) (chartAt E x x) :=
  (Bundle.contMDiffAt_section_iff x).trans contMDiffAt_iff_contDiffAt_comp_extChartAt_symm

/-- The preferred chart reading at `c` of a section differentiable at `x` is differentiable at the
chart coordinate `y` of `x`, for every point `x` over which the chart and the trivialization at `c`
are defined. -/
theorem differentiableAt_preferredChartReading [∀ x, AddCommMonoid (V x)] [∀ x, Module 𝕜 (V x)]
    [VectorBundle 𝕜 F V] [IsManifold 𝓘(𝕜, E) 1 M] [ContMDiffVectorBundle 1 F V 𝓘(𝕜, E)]
    {s : ∀ x, V x} {c : M} {y : E} (hy : y ∈ (chartAt E c).target)
    (hyc : (chartAt E c).symm y ∈ (trivializationAt F V c).baseSet)
    (hs : MDifferentiableAt 𝓘(𝕜, E) (𝓘(𝕜, E).prod 𝓘(𝕜, F)) (fun x ↦ TotalSpace.mk' F x (s x))
      ((chartAt E c).symm y)) :
    DifferentiableAt 𝕜 (preferredChartReading E F s c) y := by
  rw [preferredChartReading_eq_comp]
  exact ((((trivializationAt F V c).mdifferentiableAt_section_iff 𝓘(𝕜, E) s hyc).1 hs).comp y
    (mdifferentiableAt_atlas_symm (chart_mem_atlas E c) hy)).differentiableAt

section TotalSpaceChart

variable [∀ x, Zero (V x)]

/-- The chart of the total space at the zero vector over `c` sends the value `s x` of a section to
the chart coordinate of `x` and the reading of `s` at `c` there. -/
theorem extChartAt_zeroSection_mk (s : ∀ x, V x) {c x : M} (hx : x ∈ (chartAt E c).source)
    (hxc : x ∈ (trivializationAt F V c).baseSet) :
    extChartAt (𝓘(𝕜, E).prod 𝓘(𝕜, F)) (zeroSection F V c) (TotalSpace.mk' F x (s x)) =
      (chartAt E c x, preferredChartReading E F s c (chartAt E c x)) := by
  rw [preferredChartReading_chartAt E F s hx]
  exact Bundle.extChartAt_apply_of_mem_baseSet _ hxc

/-- The inverse of the chart of the total space at the zero vector over `c` sends a chart coordinate
and the reading of a section at `c` there to the value of the section. -/
theorem extChartAt_zeroSection_symm_preferredChartReading (s : ∀ x, V x) {c : M} {y : E}
    (hyc : (chartAt E c).symm y ∈ (trivializationAt F V c).baseSet) :
    (extChartAt (𝓘(𝕜, E).prod 𝓘(𝕜, F)) (zeroSection F V c)).symm
        (y, preferredChartReading E F s c y) =
      TotalSpace.mk' F ((chartAt E c).symm y) (s ((chartAt E c).symm y)) := by
  rw [preferredChartReading_apply]
  refine (Bundle.extChartAt_symm_apply_of_mem_baseSet (IB := 𝓘(𝕜, E)) (zeroSection F V c) hyc
    _).trans ?_
  exact congrArg (TotalSpace.mk' F _) (Trivialization.symm_apply_apply_mk _ hyc _)

end TotalSpaceChart

end Smoothness

section VectorBundle

variable {R E M F : Type*} [NontriviallyNormedField R] [TopologicalSpace E] [TopologicalSpace M]
  [ChartedSpace E M] [NormedAddCommGroup F] [NormedSpace R F] {V : M → Type*}
  [∀ x, AddCommMonoid (V x)] [∀ x, Module R (V x)] [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle R F V]

variable (R E F) in
include R in
/-- The reading at `c` of a section vanishing at `c` vanishes at the chart coordinate of `c`. -/
theorem preferredChartReading_chartAt_self {s : ∀ x, V x} {c : M} (hs : s c = 0) :
    preferredChartReading E F s c (chartAt E c c) = 0 := by
  rw [preferredChartReading_chartAt E F s (mem_chart_source E c), hs]
  exact congrArg Prod.snd
    ((trivializationAt F V c).zeroSection R (mem_baseSet_trivializationAt F V c))

end VectorBundle

end TauCeti
