/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# Jensen's inequality for densities of image measures

Let `μ ≪ ν` be finite measures on `X`, let `g : X → Y` be measurable, and let `f` be convex on
`[0, ∞)` and continuous at `0` within `[0, ∞)`. If `f (dμ/dν)` is `ν`-integrable, then the
integral of `f` of the density of `μ.map g` with respect to `ν.map g` is at most the integral of
`f (dμ/dν)`. This is the data processing inequality for the `f`-divergence of absolutely
continuous finite measures under a measurable map. The density of the image measures is a
conditional expectation of `dμ/dν` (`MeasureTheory.toReal_rnDeriv_map`), so the inequality is
Jensen's inequality for conditional expectations, through `ConvexOn.comp_rnDeriv_map_le`.

## Main statements

* `ConvexOn.integral_comp_rnDeriv_map_le`: the inequality above.
-/

public section

open MeasureTheory Set

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ ν : Measure X}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : ℝ → ℝ} {g : X → Y}

/-- **Data processing inequality** for the integral of a convex function of a density: for finite
measures `μ ≪ ν`, a measurable map `g` and a function `f` that is convex on `[0, ∞)` and continuous
at `0` within `[0, ∞)`, with `f (dμ/dν)` integrable,
`∫ f (d(μ.map g)/d(ν.map g)) d(ν.map g) ≤ ∫ f (dμ/dν) dν`. -/
theorem ConvexOn.integral_comp_rnDeriv_map_le (hf_cvx : ConvexOn ℝ (Ici 0) f) (hμν : μ ≪ ν)
    (hg : Measurable g) (hf : StronglyMeasurable f) (hf_cont_at : ContinuousWithinAt f (Ici 0) 0)
    (h_int : Integrable (fun x ↦ f (μ.rnDeriv ν x).toReal) ν) :
    ∫ y, f ((μ.map g).rnDeriv (ν.map g) y).toReal ∂(ν.map g) ≤
      ∫ x, f (μ.rnDeriv ν x).toReal ∂ν := by
  have hmeas : AEStronglyMeasurable (fun y ↦ f ((μ.map g).rnDeriv (ν.map g) y).toReal)
      (ν.map g) :=
    StronglyMeasurable.aestronglyMeasurable (by fun_prop)
  rw [integral_map hg.aemeasurable hmeas]
  conv_rhs => rw [← integral_condExp hg.comap_le]
  exact integral_mono_ae ((integrable_map_measure hmeas hg.aemeasurable).mp
      (hf_cvx.integrable_comp_rnDeriv_map hμν hg hf hf_cont_at h_int)) integrable_condExp
    (hf_cvx.comp_rnDeriv_map_le hμν hg hf hf_cont_at h_int)
