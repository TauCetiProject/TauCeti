/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible

/-!
# Injectivity of derivatives read in arbitrary charts

Let `f : M → M'` be differentiable at `y`, where `M` has no boundary. Read in extended charts at
any points `c` and `d` whose sources contain `y` and `f y`, `f` becomes a map between the model
vector spaces, which is differentiable at the chart image of `y`
(`MDifferentiableAt.differentiableAt_extChartAt_comp_extChartAt_symm`). Its derivative there is the
manifold derivative of `f` composed with the invertible derivatives of the two charts
(`HasMFDerivAt.hasFDerivWithinAt_of_mem_source`), so it is injective exactly when the manifold
derivative of `f` is (`MDifferentiableAt.injective_fderiv_extChartAt_comp_extChartAt_symm_iff`).
-/

public section

open Function Set
open scoped Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  {f : M → M'} {c y : M} {d : M'}

namespace MDifferentiableAt

/-- On a manifold without boundary, a map differentiable at `y` and read in the extended charts at
`c` and `d`, whose sources contain `y` and `f y`, is differentiable at the chart image of `y`. -/
theorem differentiableAt_extChartAt_comp_extChartAt_symm (hf : MDifferentiableAt I I' f y)
    (hc : y ∈ (chartAt H c).source) (hd : f y ∈ (chartAt H' d).source) :
    DifferentiableAt 𝕜 (extChartAt I' d ∘ f ∘ (extChartAt I c).symm) (extChartAt I c y) := by
  have h := hf.hasMFDerivAt.hasFDerivWithinAt_of_mem_source hc hd
  rw [I.range_eq_univ, hasFDerivWithinAt_univ] at h
  exact h.differentiableAt

/-- On a manifold without boundary, the derivative of a map read in the extended charts at `c` and
`d`, whose sources contain `y` and `f y`, is injective at the chart image of `y` exactly when the
manifold derivative of the map at `y` is injective. -/
theorem injective_fderiv_extChartAt_comp_extChartAt_symm_iff (hf : MDifferentiableAt I I' f y)
    (hc : y ∈ (chartAt H c).source) (hd : f y ∈ (chartAt H' d).source) :
    Injective (fderiv 𝕜 (extChartAt I' d ∘ f ∘ (extChartAt I c).symm) (extChartAt I c y)) ↔
      Injective (mfderiv I I' f y) := by
  have h := hf.hasMFDerivAt.hasFDerivWithinAt_of_mem_source hc hd
  rw [I.range_eq_univ, hasFDerivWithinAt_univ, mfderivWithin_univ] at h
  have hy : y ∈ (extChartAt I c).source := by rwa [extChartAt_source]
  have hd' : f y ∈ (extChartAt I' d).source := by rwa [extChartAt_source]
  -- The derivative is `d(chart at d) ∘ df ∘ d(chart at c)⁻¹`, and both chart derivatives are
  -- invertible. The three maps act between tangent spaces at syntactically different points, all
  -- equal to `E` or `E'`, so the coercion of the composite is unfolded by `exact`, not by `rw`.
  rw [h.fderiv]
  exact ((isInvertible_mfderiv_extChartAt hd').injective.of_comp_iff
    (mfderiv I I' f y ∘ mfderiv 𝓘(𝕜, E) I (extChartAt I c).symm (extChartAt I c y))).trans <|
      Injective.of_comp_iff' (mfderiv I I' f y)
        (TauCeti.isInvertible_mfderiv_extChartAt_symm ((extChartAt I c).map_source hy)).bijective

end MDifferentiableAt
