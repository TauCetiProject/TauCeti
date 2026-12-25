/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Probability.Martingale.SquareIntegrable.Space
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Analysis.InnerProductSpace.LinearMap
import TauCeti.Probability.Martingale.SecondMoment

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
* `TauCeti.SquareIntegrable.inner_mk_const`: the inner product of `X` with a martingale constant in
  time, equal to `ξ`, is `E⟪X_⊥, ξ⟫`.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, §17.
-/

public section

open Filter MeasureTheory Topology
open scoped InnerProductSpace

namespace TauCeti.SquareIntegrable

variable {ι Ω E : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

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
  tendsto_nhds_unique (X.tendsto_integral_inner Y)
    (OrderTop.tendsto_atTop_nhds fun t ↦ ∫ ω, ⟪X t ω, Y t ω⟫_ℝ ∂P)

/-- The inner product in `ℳ²(E)` of `X` with a martingale constant in time, equal to a random
variable `ξ`, is the expectation of the inner product of the initial value of `X` with `ξ`. -/
theorem inner_mk_const [OrderBot ι] (X : SquareIntegrable E P 𝓕) {ξ : Ω → E}
    (hξ : IsAESquareIntegrable (fun _ : ι ↦ ξ) 𝓕 P) :
    ⟪X, mk (fun _ ↦ ξ) hξ⟫_ℝ = ∫ ω, ⟪X ⊥ ω, ξ ω⟫_ℝ ∂P := by
  have hY (t : ι) : mk (fun _ ↦ ξ) hξ t =ᵐ[P] ξ := (coeFn_mk _ hξ).ae_eq_eval t
  refine tendsto_nhds_unique (X.tendsto_integral_inner _) (tendsto_const_nhds.congr fun t ↦ ?_)
  have hX2 := X.isSquareIntegrable.memLp_two
  have hξ2 : MemLp ξ 2 P := hξ.memLp_two ⊥
  -- The increments of the constant martingale vanish, so `E⟪X_t, ξ⟫` does not depend on `t`.
  have h := X.isSquareIntegrable.martingale.integral_smul_bilin_sub_sub
    (mk _ hξ).isSquareIntegrable.martingale (innerSL ℝ) (bot_le : ⊥ ≤ t) (hX2 t)
    ((mk _ hξ).isSquareIntegrable.memLp_two t) (g := fun _ ↦ 1) aestronglyMeasurable_const
    (C := 1) (by simp)
  have hint (s : ι) : Integrable (fun ω ↦ ⟪X s ω, ξ ω⟫_ℝ) P := by
    simpa only [innerSL_real_apply_apply] using
      memLp_one_iff_integrable.1 ((innerSL ℝ).memLp_of_bilin 1 (hX2 s) hξ2)
  have h0 : ∫ ω, (⟪X t ω, ξ ω⟫_ℝ - ⟪X ⊥ ω, ξ ω⟫_ℝ) ∂P = 0 := by
    refine Eq.trans (integral_congr_ae ?_) (h.symm.trans (integral_eq_zero_of_ae ?_))
    all_goals filter_upwards [hY t, hY ⊥] with ω h1 h2; simp [h1, h2, innerSL_real_apply_apply]
  rw [integral_sub (hint t) (hint ⊥), sub_eq_zero] at h0
  exact h0.symm.trans (integral_congr_ae ((hY t).mono fun ω h1 ↦ by simp only [h1]))

end TauCeti.SquareIntegrable
