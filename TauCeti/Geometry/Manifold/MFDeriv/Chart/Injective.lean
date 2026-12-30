/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Injectivity of derivatives read in arbitrary charts

Let `f : M → M'` be differentiable at `y`. Read in extended charts at any points `c` and `d` whose
sources contain `y` and `f y`, `f` becomes a map between the model vector spaces, which is
differentiable within the range of the model with corners at the chart image of `y`
(`mdifferentiableAt_iff_of_mem_source`). Its derivative there is the manifold derivative of `f`
composed with the invertible derivatives of the two charts
(`HasMFDerivAt.hasFDerivWithinAt_of_mem_source`), so it is injective exactly when the manifold
derivative of `f` is
(`MDifferentiableAt.injective_fderivWithin_extChartAt_comp_extChartAt_symm_iff`).
-/

public section

open Function Set
open scoped Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  {f : M → M'} {c y : M} {d : M'}

namespace MDifferentiableAt

/-- The derivative, within the range of the model, of a map read in the extended charts at `c` and
`d`, whose sources contain `y` and `f y`, is injective at the chart image of `y` exactly when the
manifold derivative of the map at `y` is injective. -/
theorem injective_fderivWithin_extChartAt_comp_extChartAt_symm_iff
    (hf : MDifferentiableAt I I' f y) (hc : y ∈ (chartAt H c).source)
    (hd : f y ∈ (chartAt H' d).source) :
    Injective (fderivWithin 𝕜 (extChartAt I' d ∘ f ∘ (extChartAt I c).symm) (range I)
      (extChartAt I c y)) ↔ Injective (mfderiv I I' f y) := by
  have h := hf.hasMFDerivAt.hasFDerivWithinAt_of_mem_source hc hd
  have hy : extChartAt I c y ∈ (extChartAt I c).target :=
    (extChartAt I c).map_source (by rwa [extChartAt_source])
  have hd' : f y ∈ (extChartAt I' d).source := by rwa [extChartAt_source]
  -- The derivative is `d(chart at d) ∘ df ∘ d(chart at c)⁻¹`, and both chart derivatives are
  -- invertible. The three maps act between tangent spaces at syntactically different points, all
  -- equal to `E` or `E'`, so the coercion of the composite is unfolded by `exact`, not by `rw`.
  rw [h.fderivWithin (I.uniqueDiffOn _ (extChartAt_target_subset_range c hy))]
  exact ((isInvertible_mfderiv_extChartAt hd').injective.of_comp_iff
    (mfderiv I I' f y ∘
      mfderivWithin 𝓘(𝕜, E) I (extChartAt I c).symm (range I) (extChartAt I c y))).trans <|
      Injective.of_comp_iff' (mfderiv I I' f y)
        (isInvertible_mfderivWithin_extChartAt_symm hy).bijective

end MDifferentiableAt
