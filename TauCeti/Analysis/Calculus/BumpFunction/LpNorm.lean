/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# The `Lᵖ` norm of a smooth bump

A smooth bump `f` centred at `c` in a finite-dimensional real normed space is continuous with
compact support and equals `1` at `c`. So it lies in every `Lᵖ` of a measure that is finite on
compact sets, and its `Lᵖ` norm is positive when the measure charges every nonempty open set and
`p ≠ 0` (`ContDiffBump.lpNorm_pos`). Its normalization `f.normed μ` has `L¹` norm `1`
(`ContDiffBump.eLpNorm_one_normed`). Normalized bumps whose outer radii tend to `0` give a
sequence of elements of `Lᵖ` that shrinks to the centre
(`TauCeti.ContDiffBump.exists_seq_tendsto_rOut_zero_ae_eq_normed`); centred at `0` with Lebesgue
measure, this is the usual approximate identity.
-/

public section

open MeasureTheory Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E] {c : E}

namespace ContDiffBump

/-- A smooth bump has positive `Lᵖ` norm, for `p ≠ 0` and a measure that is finite on compact
sets and positive on nonempty open sets. -/
theorem lpNorm_pos (f : ContDiffBump c) {p : ENNReal} (hp : p ≠ 0) (μ : Measure E)
    [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] : 0 < lpNorm f p μ := by
  refine lpNorm_nonneg.lt_of_ne fun h => ?_
  have hf : MemLp f p μ := f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport
  have h0 : (f : E → ℝ) = 0 := (Continuous.ae_eq_iff_eq μ f.continuous continuous_const).1
    ((lpNorm_eq_zero hf hp).1 h.symm)
  have hc : f c = 1 := f.one_of_mem_closedBall (Metric.mem_closedBall_self f.rIn_pos.le)
  exact one_ne_zero (hc.symm.trans (congrFun h0 c))

omit [OpensMeasurableSpace E] in
/-- A normalized smooth bump has `L¹` norm `1`. -/
theorem eLpNorm_one_normed [BorelSpace E] (f : ContDiffBump c) (μ : Measure E)
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] : eLpNorm (f.normed μ) 1 μ = 1 := by
  rw [eLpNorm_one_eq_lintegral_eNorm,
    ← ofReal_integral_norm_eq_lintegral_eNorm f.integrable_normed]
  · simp only [Real.norm_of_nonneg (f.nonneg_normed _), f.integral_normed, ENNReal.ofReal_one]
  · exact f.integrable_normed.aestronglyMeasurable

end ContDiffBump

namespace TauCeti.ContDiffBump

variable (c) in
/-- Normalized smooth bumps centred at `c` whose outer radii tend to `0`, as elements of
`Lᵖ(μ)`, for a measure `μ` that is finite on compact sets. -/
theorem exists_seq_tendsto_rOut_zero_ae_eq_normed (p : ENNReal) (μ : Measure E)
    [IsFiniteMeasureOnCompacts μ] :
    ∃ (phi : ℕ → ContDiffBump c) (ρ : ℕ → Lp ℝ p μ), Tendsto (fun n ↦ (phi n).rOut) atTop (𝓝 0) ∧
      ∀ n, (ρ n : E → ℝ) =ᵐ[μ] (phi n).normed μ := by
  let phi (n : ℕ) : ContDiffBump c :=
    ⟨1 / ((n : ℝ) + 1) / 2, 1 / ((n : ℝ) + 1), by positivity, half_lt_self (by positivity)⟩
  -- `normed` divides by a constant, so its support lies in that of the bump.
  have hsupp (n : ℕ) : HasCompactSupport ((phi n).normed μ) :=
    (phi n).hasCompactSupport.mono fun _ hx ↦ (div_ne_zero_iff.1 hx).1
  exact ⟨phi, fun n ↦ (((phi n).continuous_normed (μ := μ)).memLp_of_hasCompactSupport
    (hsupp n)).toLp _, tendsto_one_div_add_atTop_nhds_zero_nat, fun n ↦ MemLp.coeFn_toLp _⟩

end TauCeti.ContDiffBump
