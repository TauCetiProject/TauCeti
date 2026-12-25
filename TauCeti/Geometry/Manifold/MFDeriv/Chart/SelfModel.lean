/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred

import TauCeti.Geometry.Manifold.ExtChartAt.SelfModel

/-!
# Differentiability in preferred charts for self models

* `ContMDiffAt.contDiffAt_chartAt_comp_comp_chartAt_symm` and
  `MDifferentiableAt.differentiableAt_chartAt_comp_comp_chartAt_symm` transfer regularity to the
  ordinary preferred charts when both models with corners are identities.
* `MDifferentiableAt.fderiv_chartAt_comp_comp_chartAt_symm` identifies the Fréchet derivative
  in those charts with the manifold derivative.
-/

public section

open scoped Manifold

variable {𝕜 E E' M M' : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace M'] [ChartedSpace E' M']

/-- For identity models, a map that is `C^n` at `x` is `C^n` in the preferred charts at
`x` and `f x`. -/
theorem ContMDiffAt.contDiffAt_chartAt_comp_comp_chartAt_symm
    {n : WithTop ℕ∞} {f : M → M'} {x : M}
    (hf : ContMDiffAt 𝓘(𝕜, E) 𝓘(𝕜, E') n f x) :
    ContDiffAt 𝕜 n (chartAt E' (f x) ∘ f ∘ (chartAt E x).symm) (chartAt E x x) := by
  simpa only [TauCeti.writtenInExtChartAt_eq_chartAt_comp_comp_chartAt_symm,
    TauCeti.extChartAt_model_apply_eq_chartAt_apply] using hf.contDiffAt_writtenInExtChartAt

/-- For identity models, a map that is differentiable at `x` is differentiable in the
preferred charts at `x` and `f x`. -/
theorem MDifferentiableAt.differentiableAt_chartAt_comp_comp_chartAt_symm
    {f : M → M'} {x : M} (hf : MDifferentiableAt 𝓘(𝕜, E) 𝓘(𝕜, E') f x) :
    DifferentiableAt 𝕜 (chartAt E' (f x) ∘ f ∘ (chartAt E x).symm) (chartAt E x x) := by
  simpa only [TauCeti.writtenInExtChartAt_eq_chartAt_comp_comp_chartAt_symm,
    TauCeti.extChartAt_model_apply_eq_chartAt_apply] using hf.differentiableAt_writtenInExtChartAt

/-- For identity models, the Fréchet derivative of a differentiable map in the preferred charts
at `x` and `f x` equals its manifold derivative at `x`. -/
theorem MDifferentiableAt.fderiv_chartAt_comp_comp_chartAt_symm {f : M → M'} {x : M}
    (hf : MDifferentiableAt 𝓘(𝕜, E) 𝓘(𝕜, E') f x) :
    fderiv 𝕜 (chartAt E' (f x) ∘ f ∘ (chartAt E x).symm) (chartAt E x x) =
      mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E') f x := by
  simpa only [TauCeti.writtenInExtChartAt_eq_chartAt_comp_comp_chartAt_symm,
    TauCeti.extChartAt_model_apply_eq_chartAt_apply] using hf.fderiv_writtenInExtChartAt
