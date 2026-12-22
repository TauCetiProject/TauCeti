/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Probability.Martingale.SquareIntegrable.Space

/-!
# The inner product of square-integrable martingales

For values in a real Hilbert space `E`, the norm `‖X‖ = sup_t ‖X_t‖_{L²}` of the space `ℳ²(E)` of
square-integrable martingales comes from the inner product

`⟪X, Y⟫ = lim_{t → ∞} E⟪X_t, Y_t⟫`.

Indeed `‖X‖` is the limit of `‖X_t‖_{L²}` as `t → ∞`, so the parallelogram identity of `L²(P; E)`
passes to the limit. In terms of the terminal values `X_∞` and `Y_∞`, which are constructed in
`TauCeti.Probability.Martingale.SquareIntegrable.TerminalValue`, it is `⟪X, Y⟫ = E⟪X_∞, Y_∞⟫`.

The inner product is the starting point for the orthogonal decomposition of a square-integrable
martingale into its continuous and purely discontinuous parts.

## Main declarations

* `TauCeti.SquareIntegrable.instInnerProductSpace`: the inner product on `ℳ²(E)`.
* `TauCeti.SquareIntegrable.tendsto_integral_inner`: `E⟪X_t, Y_t⟫` tends to `⟪X, Y⟫` as `t → ∞`.
* `TauCeti.SquareIntegrable.inner_eq_integral_inner_top`: when the index has a last time, `⟪X, Y⟫`
  is the expectation of the inner product of the last values.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, §17.
-/

public section

open Filter MeasureTheory Topology
open scoped InnerProductSpace

namespace TauCeti.SquareIntegrable

variable {ι Ω E : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [IsFiniteMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem parallelogram_identity (X Y : SquareIntegrable E P 𝓕) :
    ‖X + Y‖ * ‖X + Y‖ + ‖X - Y‖ * ‖X - Y‖ = 2 * (‖X‖ * ‖X‖ + ‖Y‖ * ‖Y‖) := by
  cases isEmpty_or_nonempty ι
  · simp [norm_def]
  have h (Z : SquareIntegrable E P 𝓕) :
      Tendsto (fun t ↦ ‖evalL2 E P 𝓕 t Z‖ * ‖evalL2 E P 𝓕 t Z‖) atTop (𝓝 (‖Z‖ * ‖Z‖)) :=
    Z.tendsto_norm_evalL2.mul Z.tendsto_norm_evalL2
  refine tendsto_nhds_unique ((h (X + Y)).add (h (X - Y)))
    ((((h X).add (h Y)).const_mul 2).congr fun t ↦ ?_)
  rw [map_add, map_sub, parallelogram_law_with_norm_mul ℝ]

/-- For values in a real Hilbert space, `ℳ²(E)` is an inner product space. The inner product of `X`
and `Y` is the limit of `E⟪X_t, Y_t⟫` as `t → ∞`: see `tendsto_integral_inner`. -/
noncomputable instance instInnerProductSpace : InnerProductSpace ℝ (SquareIntegrable E P 𝓕) :=
  InnerProductSpace.ofNorm ℝ fun X Y ↦ by exact parallelogram_identity X Y

/-- The inner product in `L²(P; E)` of the values at time `t` tends to the inner product in `ℳ²(E)`
as `t → ∞`. -/
theorem tendsto_inner_evalL2 (X Y : SquareIntegrable E P 𝓕) :
    Tendsto (fun t ↦ ⟪evalL2 E P 𝓕 t X, evalL2 E P 𝓕 t Y⟫_ℝ) atTop (𝓝 ⟪X, Y⟫_ℝ) := by
  simp_rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two, ← map_add]
  have h (Z : SquareIntegrable E P 𝓕) := Z.tendsto_norm_evalL2.mul Z.tendsto_norm_evalL2
  exact (((h (X + Y)).sub (h X)).sub (h Y)).div_const 2

/-- The inner product in `L²(P; E)` of the values at time `t` is `E⟪X_t, Y_t⟫`. -/
theorem inner_evalL2 (t : ι) (X Y : SquareIntegrable E P 𝓕) :
    ⟪evalL2 E P 𝓕 t X, evalL2 E P 𝓕 t Y⟫_ℝ = ∫ ω, ⟪X t ω, Y t ω⟫_ℝ ∂P := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_evalL2 t X, coeFn_evalL2 t Y] with ω hX hY
  rw [hX, hY]

/-- The inner product of `ℳ²(E)` is `⟪X, Y⟫ = lim_{t → ∞} E⟪X_t, Y_t⟫`. -/
theorem tendsto_integral_inner (X Y : SquareIntegrable E P 𝓕) :
    Tendsto (fun t ↦ ∫ ω, ⟪X t ω, Y t ω⟫_ℝ ∂P) atTop (𝓝 ⟪X, Y⟫_ℝ) := by
  simpa only [inner_evalL2] using X.tendsto_inner_evalL2 Y

/-- When the index has a last time, the inner product in `ℳ²(E)` is the expectation of the inner
product of the last values. -/
theorem inner_eq_integral_inner_top [OrderTop ι] (X Y : SquareIntegrable E P 𝓕) :
    ⟪X, Y⟫_ℝ = ∫ ω, ⟪X ⊤ ω, Y ⊤ ω⟫_ℝ ∂P :=
  tendsto_nhds_unique (X.tendsto_integral_inner Y) <| by
    rw [OrderTop.atTop_eq]
    exact tendsto_pure_nhds (fun t ↦ ∫ ω, ⟪X t ω, Y t ω⟫_ℝ ∂P) ⊤

end TauCeti.SquareIntegrable
