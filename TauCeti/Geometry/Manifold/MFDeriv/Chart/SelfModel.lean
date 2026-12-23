/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred

/-!
# Differentiability in preferred charts for self models

When both models with corners are identities, the preferred extended chart expression is the
composition with the ordinary preferred charts. The lemmas below express its regularity and
Fréchet derivative directly in those charts.
-/

public section

open scoped Manifold

variable {𝕜 E E' M M' : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace M'] [ChartedSpace E' M']

namespace TauCeti

/-- For identity models, the preferred extended chart expression uses the preferred charts
at `x` and `f x`. -/
theorem writtenInExtChartAt_eq_chartAt_comp (x : M) (f : M → M') :
    writtenInExtChartAt 𝓘(𝕜, E) 𝓘(𝕜, E') x f =
      chartAt E' (f x) ∘ f ∘ (chartAt E x).symm := by
  funext z
  simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_apply_eq_chartAt_apply,
    extChartAt_model_symm_eq_chartAt_symm]

end TauCeti

/-- For identity models, a map that is `C^n` at `x` is `C^n` in the preferred charts at
`x` and `f x`. -/
theorem ContMDiffAt.contDiffAt_preferredChart {n : WithTop ℕ∞} {f : M → M'} {x : M}
    (hf : ContMDiffAt 𝓘(𝕜, E) 𝓘(𝕜, E') n f x) :
    ContDiffAt 𝕜 n (chartAt E' (f x) ∘ f ∘ (chartAt E x).symm) (chartAt E x x) := by
  simpa only [TauCeti.writtenInExtChartAt_eq_chartAt_comp,
    TauCeti.extChartAt_model_apply_eq_chartAt_apply] using hf.contDiffAt_writtenInExtChartAt

/-- For identity models, the Fréchet derivative of a differentiable map in the preferred charts
at `x` and `f x` equals its manifold derivative at `x`. -/
theorem MDifferentiableAt.fderiv_preferredChart {f : M → M'} {x : M}
    (hf : MDifferentiableAt 𝓘(𝕜, E) 𝓘(𝕜, E') f x) :
    fderiv 𝕜 (chartAt E' (f x) ∘ f ∘ (chartAt E x).symm) (chartAt E x x) =
      mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E') f x := by
  simpa only [TauCeti.writtenInExtChartAt_eq_chartAt_comp,
    TauCeti.extChartAt_model_apply_eq_chartAt_apply] using hf.fderiv_writtenInExtChartAt
