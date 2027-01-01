/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Probability.Martingale.SquareIntegrable.Space
import TauCeti.Analysis.InnerProductSpace.LinearMap
import TauCeti.MeasureTheory.Function.L2Space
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
* `TauCeti.SquareIntegrable.inner_eq_integral_inner_of_forall_ae_eq`: if `Y` is almost surely
  constant from time `s` on, then `⟪X, Y⟫ = E⟪X_s, Y_s⟫`.
* `TauCeti.SquareIntegrable.inner_mk_const`: the inner product of `X` with a martingale constant in
  time, equal to `ξ`, is `E⟪X_s, ξ⟫` for every time `s`.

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

/-- If `Y` is almost surely constant from time `s` on, that is `Y_t = Y_s` almost surely for every
`t ≥ s`, then the inner product of `X` and `Y` in `ℳ²(E)` is `E⟪X_s, Y_s⟫`. -/
theorem inner_eq_integral_inner_of_forall_ae_eq (X Y : SquareIntegrable E P 𝓕) {s : ι}
    (hY : ∀ t, s ≤ t → Y t =ᵐ[P] Y s) : ⟪X, Y⟫_ℝ = ∫ ω, ⟪X s ω, Y s ω⟫_ℝ ∂P := by
  have : Nonempty ι := ⟨s⟩
  refine tendsto_nhds_unique (X.tendsto_integral_inner Y) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop s] with t hst
  have hX2 := X.isSquareIntegrable.memLp_two
  have hY2 := Y.isSquareIntegrable.memLp_two
  -- The increment `Y_t - Y_s` vanishes, so `E⟪X_t, Y_t⟫ = E⟪X_s, Y_s⟫`.
  have h := X.isSquareIntegrable.martingale.integral_smul_bilin_sub_sub
    Y.isSquareIntegrable.martingale (innerSL ℝ) hst (hX2 t) (hY2 t) (g := fun _ ↦ 1)
    aestronglyMeasurable_const (C := 1) (by simp)
  have h0 : ∫ ω, (1 : ℝ) • innerSL ℝ (X t ω - X s ω) (Y t ω - Y s ω) ∂P = 0 :=
    integral_eq_zero_of_ae ((hY t hst).mono fun ω hω ↦ by simp [hω])
  rw [h0] at h
  simp only [one_smul, innerSL_real_apply_apply] at h
  rw [integral_sub ((hX2 t).integrable_inner (hY2 t)) ((hX2 s).integrable_inner (hY2 s))] at h
  exact (sub_eq_zero.1 h.symm).symm

/-- The inner product in `ℳ²(E)` of `X` with a martingale constant in time, equal to a random
variable `ξ`, is the expectation of the inner product of `X_s` with `ξ`, for every time `s`. -/
theorem inner_mk_const (X : SquareIntegrable E P 𝓕) {ξ : Ω → E}
    (hξ : IsAESquareIntegrable (fun _ : ι ↦ ξ) 𝓕 P) (s : ι) :
    ⟪X, mk (fun _ ↦ ξ) hξ⟫_ℝ = ∫ ω, ⟪X s ω, ξ ω⟫_ℝ ∂P := by
  have hY (t : ι) : mk (fun _ ↦ ξ) hξ t =ᵐ[P] ξ := (coeFn_mk _ hξ).ae_eq_eval t
  rw [X.inner_eq_integral_inner_of_forall_ae_eq _ fun t _ ↦ (hY t).trans (hY s).symm]
  exact integral_congr_ae ((hY s).mono fun ω h ↦ by simp only [h])

end TauCeti.SquareIntegrable
