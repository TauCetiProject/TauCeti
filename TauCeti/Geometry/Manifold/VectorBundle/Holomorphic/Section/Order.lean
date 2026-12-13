/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Analytic.Order
public import TauCeti.Geometry.Manifold.Complex.Chart
public import TauCeti.Geometry.Manifold.VectorBundle.PreferredChartReading
public import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.VectorBundle.MaximalAtlas

/-!
# Vanishing order in analytic vector-bundle coordinates

The extended order of a section over an analytic curve is independent of its base chart and
linear frame. The fibre may have any rank. In the special case of a complex line, a
holomorphic coordinate change on the curve has nonzero derivative. A holomorphic change of
line frame multiplies the scalar reading of a section by a nonvanishing analytic function.

## References

* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, §16.
-/

public noncomputable section

open Bundle Filter Set Topology
open scoped ContDiff Manifold

namespace TauCeti

section VectorBundle

variable {X K F : Type*} [TopologicalSpace X] [NontriviallyNormedField K]
  [NormedAddCommGroup F] [NormedSpace K F] {E : X → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ z, AddCommMonoid (E z)] [∀ z, Module K (E z)]
  {c c' : OpenPartialHomeomorph X K} {t t' : Trivialization F (π F E)}
  [t.IsLinear K] [t'.IsLinear K] {x : X}

variable [ChartedSpace K X] [∀ z, TopologicalSpace (E z)] [FiberBundle F E]

private theorem analyticOrderAt_vectorSectionChartReading_le
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(K) ω X)
    (hc' : c' ∈ IsManifold.maximalAtlas 𝓘(K) ω X)
    (ht : t.toOpenPartialHomeomorph ∈ (contMDiffFiberwiseLinear X F 𝓘(K) ω).maximalAtlas _)
    (ht' : t'.toOpenPartialHomeomorph ∈ (contMDiffFiberwiseLinear X F 𝓘(K) ω).maximalAtlas _)
    (hx : x ∈ c.source) (hx' : x ∈ c'.source) (hxt : x ∈ t.baseSet)
    (hxt' : x ∈ t'.baseSet) (σ : ∀ z, E z) :
    analyticOrderAt (c.vectorSectionChartReading t σ) (c x) ≤
      analyticOrderAt (c'.vectorSectionChartReading t' σ) (c' x) := by
  let g := c ∘ c'.symm
  let B := fun z ↦ (t.coordChangeL K t' (c'.symm z) : F →L[K] F)
  have hinv := contMDiffAt_symm_of_mem_maximalAtlas hc' (c'.map_source hx')
  have hg : AnalyticAt K g (c' x) :=
    ((contMDiffAt_of_mem_maximalAtlas hc (by rwa [c'.left_inv hx'])).comp (c' x)
      hinv).contDiffAt.analyticAt
  have hB : AnalyticAt K B (c' x) :=
    ((Trivialization.contMDiffAt_coordChangeL_of_mem_maximalAtlas ht ht'
      (by rwa [c'.left_inv hx']) (by rwa [c'.left_inv hx'])).comp (c' x) hinv).contDiffAt.analyticAt
  have heq := vectorSectionChartReading_eventuallyEq_coordChangeL_apply K hx hx' hxt hxt' σ
  rw [analyticOrderAt_congr heq]
  have hgc : g (c' x) = c x := congrArg c (c'.left_inv hx')
  rw [← hgc]
  exact (hg.analyticOrderAt_le_comp (c.vectorSectionChartReading t σ)).trans
    (hB.analyticOrderAt_le_clm_apply (c.vectorSectionChartReading t σ ∘ g))

/-- The extended vanishing order of a section over an analytic curve is independent of the
chosen chart and analytic linear frame at the point. -/
theorem analyticOrderAt_vectorSectionChartReading_eq (hc : c ∈ IsManifold.maximalAtlas 𝓘(K) ω X)
    (hc' : c' ∈ IsManifold.maximalAtlas 𝓘(K) ω X)
    (ht : t.toOpenPartialHomeomorph ∈ (contMDiffFiberwiseLinear X F 𝓘(K) ω).maximalAtlas _)
    (ht' : t'.toOpenPartialHomeomorph ∈ (contMDiffFiberwiseLinear X F 𝓘(K) ω).maximalAtlas _)
    (hx : x ∈ c.source) (hx' : x ∈ c'.source) (hxt : x ∈ t.baseSet)
    (hxt' : x ∈ t'.baseSet) (σ : ∀ z, E z) :
    analyticOrderAt (c'.vectorSectionChartReading t' σ) (c' x) =
      analyticOrderAt (c.vectorSectionChartReading t σ) (c x) :=
  le_antisymm (analyticOrderAt_vectorSectionChartReading_le hc' hc ht' ht hx' hx hxt' hxt σ)
    (analyticOrderAt_vectorSectionChartReading_le hc hc' ht ht' hx hx' hxt hxt' σ)

end VectorBundle

variable {X : Type*} [TopologicalSpace X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {E : X → Type*} [TopologicalSpace (TotalSpace F E)]

/-- The scalar reading of a line-bundle section in a base chart and a bundle trivialization. -/
def scalarSectionChartReading (c : OpenPartialHomeomorph X ℂ) (t : Trivialization F (π F E))
    (q : F ≃L[ℂ] ℂ) (σ : ∀ z, E z) (z : ℂ) : ℂ :=
  q (c.vectorSectionChartReading t σ z)

/-- The scalar reading identifies the vector reading with a point of the model field. -/
theorem _root_.OpenPartialHomeomorph.scalarSectionChartReading_apply_eq
    (c : OpenPartialHomeomorph X ℂ)
    (t : Trivialization F (π F E)) (q : F ≃L[ℂ] ℂ) (σ : ∀ z, E z) (z : ℂ) :
    scalarSectionChartReading c t q σ z = q (c.vectorSectionChartReading t σ z) := (rfl)

/-- The scalar chart reading evaluates the section over the inverse chart point. -/
theorem scalarSectionChartReading_apply (c : OpenPartialHomeomorph X ℂ)
    (t : Trivialization F (π F E)) (q : F ≃L[ℂ] ℂ) (σ : ∀ z, E z) (z : ℂ) :
    scalarSectionChartReading c t q σ z =
      q (t (TotalSpace.mk' F (c.symm z) (σ (c.symm z)))).2 := (rfl)

/-- At the chart coordinate of a point `y` of the chart source, the scalar chart reading is the
section at `y` read in the trivialization. -/
@[simp]
theorem scalarSectionChartReading_apply_chart {c : OpenPartialHomeomorph X ℂ}
    (t : Trivialization F (π F E)) (q : F ≃L[ℂ] ℂ) (σ : ∀ z, E z) {y : X} (hy : y ∈ c.source) :
    scalarSectionChartReading c t q σ (c y) = q (t (TotalSpace.mk' F y (σ y))).2 := by
  rw [scalarSectionChartReading_apply, c.left_inv hy]

variable [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [∀ z, AddCommGroup (E z)] [∀ z, Module ℂ (E z)] [∀ z, TopologicalSpace (E z)] [FiberBundle F E]
  {c c' : OpenPartialHomeomorph X ℂ}
  {t t' : Trivialization F (π F E)}

/-- A holomorphic bundle section has an analytic scalar reading in any compatible chart
and line frame. -/
theorem analyticAt_scalarSectionChartReading [VectorBundle ℂ F E]
    [ContMDiffVectorBundle 1 F E 𝓘(ℂ)] {x : X}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
    (ht : t.toOpenPartialHomeomorph ∈
      (contMDiffFiberwiseLinear X F 𝓘(ℂ) 1).maximalAtlas (TotalSpace F E))
    (hx : x ∈ c.source) (hxt : x ∈ t.baseSet) (q : F ≃L[ℂ] ℂ) {σ : ∀ z, E z}
    (hσ : ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ, F)) 1
      (fun z ↦ TotalSpace.mk' F z (σ z)) x) :
    AnalyticAt ℂ (scalarSectionChartReading c t q σ) (c x) := by
  have h := q.contDiff.contDiffAt.comp_contMDiffAt
    ((t.contMDiffAt_section_iff_of_mem_maximalAtlas ht hxt).1 hσ)
  exact analyticAt_comp_symm hc hx
    ((contMDiffAt_iff_eventually_mdifferentiableAt one_ne_zero).1 h)

variable [t.IsLinear ℂ] [t'.IsLinear ℂ]

omit [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [∀ z, TopologicalSpace (E z)] [FiberBundle F E] in
/-- Changing the base chart composes the reading with its transition. Changing the line
frame multiplies the scalar reading by the actual scalar frame change on the overlap. -/
theorem scalarSectionChartReading_eventuallyEq_scalarCoordChange_mul {x : X}
    (hx : x ∈ c.source) (hx' : x ∈ c'.source) (hxt : x ∈ t.baseSet) (hxt' : x ∈ t'.baseSet)
    (q q' : F ≃L[ℂ] ℂ) (σ : ∀ z, E z) :
    scalarSectionChartReading c' t' q' σ =ᶠ[𝓝 (c' x)] fun z ↦
      t.scalarCoordChange t' q q' (c'.symm z) *
        scalarSectionChartReading c t q σ (c (c'.symm z)) := by
  filter_upwards [vectorSectionChartReading_eventuallyEq_coordChangeL_apply ℂ hx hx' hxt hxt' σ]
    with z hz
  rw [c'.scalarSectionChartReading_apply_eq, c.scalarSectionChartReading_apply_eq, hz,
    t.apply_coordChangeL_eq_scalarCoordChange_mul t' q q']

/-- Changing the holomorphic base chart and the holomorphic line frame preserves the extended
analytic order of a section. The model identifications with `ℂ` may also be chosen separately. -/
theorem analyticOrderAt_scalarSectionChartReading_eq {x : X}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
    (hc' : c' ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
    (ht : t.toOpenPartialHomeomorph ∈
      (contMDiffFiberwiseLinear X F 𝓘(ℂ) 1).maximalAtlas (TotalSpace F E))
    (ht' : t'.toOpenPartialHomeomorph ∈
      (contMDiffFiberwiseLinear X F 𝓘(ℂ) 1).maximalAtlas (TotalSpace F E))
    (hx : x ∈ c.source) (hx' : x ∈ c'.source) (hxt : x ∈ t.baseSet) (hxt' : x ∈ t'.baseSet)
    (q q' : F ≃L[ℂ] ℂ) (σ : ∀ z, E z) :
    analyticOrderAt (scalarSectionChartReading c' t' q' σ) (c' x) =
      analyticOrderAt (scalarSectionChartReading c t q σ) (c x) := by
  let g := c ∘ c'.symm
  let a := t.scalarCoordChange t' q q' ∘ c'.symm
  let f := scalarSectionChartReading c t q σ ∘ g
  have hg : AnalyticAt ℂ g (c' x) := analyticAt_symm_trans hc' hc hx' hx
  have hg' : deriv g (c' x) ≠ 0 := deriv_symm_trans_ne_zero hc' hc hx' hx
  have hgx : g (c' x) = c x := congrArg c (c'.left_inv hx')
  have hscalar := (t.contMDiffOn_scalarCoordChange t' q q' ht ht').contMDiffAt
    ((t.open_baseSet.inter t'.open_baseSet).mem_nhds ⟨hxt, hxt'⟩)
  have ha : AnalyticAt ℂ a (c' x) := analyticAt_comp_symm hc' hx'
    ((contMDiffAt_iff_eventually_mdifferentiableAt one_ne_zero).1 hscalar)
  have ha₀ : a (c' x) ≠ 0 := by
    simpa only [a, Function.comp_apply, c'.left_inv hx'] using
      t.scalarCoordChange_ne_zero t' q q' x
  have heq : scalarSectionChartReading c' t' q' σ =ᶠ[𝓝 (c' x)] fun z ↦ a z * f z :=
    scalarSectionChartReading_eventuallyEq_scalarCoordChange_mul hx hx' hxt hxt' q q' σ
  rw [analyticOrderAt_congr heq, ha.analyticOrderAt_fun_mul_of_ne_zero ha₀ f,
    analyticOrderAt_comp_of_deriv_ne_zero hg hg', hgx]

end TauCeti
