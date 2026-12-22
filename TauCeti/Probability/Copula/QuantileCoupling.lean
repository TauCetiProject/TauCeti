/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Basic
public import TauCeti.Probability.Copula.Basic

/-!
# The comonotone law of two laws is the monotone quantile coupling

In two coordinates the comonotone law `TauCeti.comonotoneLaw ![μ, ν]` on `Fin 2 → ℝ`
and the monotone coupling `MeasureTheory.Measure.quantileCoupling μ ν` on `ℝ × ℝ` are the same
law, read through the identification of `Fin 2 → ℝ` with `ℝ × ℝ`.

## Main statements

* `MeasureTheory.Measure.map_comonotoneLaw_fin_two`: the image of `comonotoneLaw ![μ, ν]` under
  `y ↦ (y 0, y 1)` is `μ.quantileCoupling ν`.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti

/-- The image of the comonotone law of `μ` and `ν` under `y ↦ (y 0, y 1)` is the monotone
quantile coupling of `μ` and `ν`. -/
theorem _root_.MeasureTheory.Measure.map_comonotoneLaw_fin_two (μ ν : Measure ℝ) :
    (comonotoneLaw ![μ, ν]).map (fun y ↦ (y 0, y 1)) = μ.quantileCoupling ν := by
  rw [comonotoneLaw_def, Measure.map_map (by fun_prop)
    (Measurable.of_eval fun i ↦ (![μ, ν] i).measurable_quantile), Measure.quantileCoupling_def]
  simp only [Function.comp_def, Matrix.cons_val_zero, Matrix.cons_val_one]

end TauCeti
