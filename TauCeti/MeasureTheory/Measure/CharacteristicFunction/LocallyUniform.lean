/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.MeasureTheory.Measure.Portmanteau
import TauCeti.Analysis.Bochner.CharFun.Basic

/-!
# Locally uniform convergence of characteristic functions

Weak convergence of probability measures on a real inner product space implies that their
characteristic functions converge uniformly on a neighbourhood of every point, hence uniformly on
compact sets.

## Main results

* `TauCeti.norm_charFun_sub_charFun_le`: for a measure `μ`, `0 ≤ R` and frequencies `s`, `t`,
  `‖charFun μ s - charFun μ t‖ ≤ R * ‖s - t‖ * μ.real univ + 2 * μ.real {x | R < ‖x‖}`, a
  modulus of continuity of `charFun μ` controlled by the mass of `μ` outside a ball.
* `TauCeti.tendstoLocallyUniformly_charFun`: if `μ i → μ₀` weakly along any filter, then
  `charFun (μ i) → charFun μ₀` locally uniformly.

The proof combines the modulus of continuity with the eventual tail bound
`MeasureTheory.ProbabilityMeasure.exists_measure_nndist_ge_le_of_tendsto` (from the portmanteau
theorem), so no tightness of the whole family is needed and the filter is arbitrary.

## References

* V. V. Petrov, *Sums of Independent Random Variables*, Springer, 1975, Theorem I.9, p. 15.
-/

public section

open MeasureTheory Filter Set Complex
open scoped Topology RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E]

/-- **Modulus of continuity of a characteristic function.** For a measure `μ`, a radius
`R ≥ 0` and frequencies `s`, `t`,
`‖charFun μ s - charFun μ t‖ ≤ R * ‖s - t‖ * μ.real univ + 2 * μ.real {x | R < ‖x‖}`: on the
ball of radius `R` the integrands differ by at most `R * ‖s - t‖`, and outside it by at most `2`.
For a measure that is not finite both characteristic functions are `0`. -/
theorem norm_charFun_sub_charFun_le (μ : Measure E) {R : ℝ} (hR : 0 ≤ R) (s t : E) :
    ‖charFun μ s - charFun μ t‖ ≤
      R * ‖s - t‖ * μ.real univ + 2 * μ.real {x | R < ‖x‖} := by
  by_cases hμ : ¬ IsFiniteMeasure μ
  · rw [charFun_of_not_isFiniteMeasure hμ]
    simp only [Pi.zero_apply, sub_self, norm_zero]
    positivity
  rw [not_not] at hμ
  have hA : MeasurableSet {x : E | R < ‖x‖} :=
    measurableSet_lt measurable_const continuous_norm.measurable
  have hbound : ∀ x : E, ‖cexp (⟪x, s⟫ * I) - cexp (⟪x, t⟫ * I)‖ ≤
      R * ‖s - t‖ + {x : E | R < ‖x‖}.indicator (fun _ ↦ (2 : ℝ)) x := by
    intro x
    by_cases hx : R < ‖x‖
    · rw [indicator_of_mem hx]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_exp_ofReal_mul_I, norm_exp_ofReal_mul_I]
      nlinarith [norm_nonneg (s - t)]
    · rw [indicator_of_notMem hx, add_zero]
      -- `e^{i a} - e^{i b} = e^{i b} (e^{i (a - b)} - 1)` and `|a - b| = |⟪x, s - t⟫|`.
      have hsplit : cexp (⟪x, s⟫ * I) - cexp (⟪x, t⟫ * I) =
          cexp (⟪x, t⟫ * I) * (cexp (I * (⟪x, s - t⟫ : ℝ)) - 1) := by
        rw [mul_sub, mul_one, ← Complex.exp_add, inner_sub_right]
        congr 2
        push_cast
        ring
      rw [hsplit, norm_mul, norm_exp_ofReal_mul_I, one_mul]
      refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm x (s - t)).trans
        (mul_le_mul_of_nonneg_right (not_lt.1 hx) (norm_nonneg _))
  rw [charFun_apply, charFun_apply, ← integral_sub (integrable_exp_inner_mul_I s)
    (integrable_exp_inner_mul_I t)]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
    ((integrable_const _).add ((integrable_const _).indicator hA)) (ae_of_all _ hbound)).trans_eq ?_
  rw [integral_add' (integrable_const _) ((integrable_const _).indicator hA), integral_const,
    integral_indicator_const _ hA, smul_eq_mul, smul_eq_mul]
  ring

/-- **Locally uniform convergence of characteristic functions.** If probability measures `μ i`
on a real inner product space converge weakly to `μ₀` along a filter `l`, their characteristic
functions converge to that of `μ₀` uniformly on a neighbourhood of every frequency, hence
uniformly on compact sets. -/
theorem tendstoLocallyUniformly_charFun {ι : Type*} {l : Filter ι} {μ : ι → ProbabilityMeasure E}
    {μ₀ : ProbabilityMeasure E} (h : Tendsto μ l (𝓝 μ₀)) :
    TendstoLocallyUniformly (fun i t ↦ charFun (μ i : Measure E) t)
      (charFun (μ₀ : Measure E)) l := by
  rw [Metric.tendstoLocallyUniformly_iff]
  intro ε hε t₀
  set η := ε / 5 with hη
  have hη0 : 0 < η := by positivity
  -- Eventually the `μ i` give mass at most `η` to the complement of a ball of radius `R`.
  obtain ⟨R, hR⟩ := ProbabilityMeasure.exists_measure_nndist_ge_le_of_tendsto h 0
    (ENNReal.ofReal_pos.2 hη0)
  have hpt : Tendsto (fun i ↦ charFun (μ i : Measure E) t₀) l
      (𝓝 (charFun (μ₀ : Measure E) t₀)) := by
    simp_rw [charFun_eq_integral_innerProbChar]
    exact (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 h _
  have hμ₀ : ∀ᶠ y in 𝓝 t₀, dist (charFun (μ₀ : Measure E) y) (charFun (μ₀ : Measure E) t₀) < η :=
    ((continuous_charFun_of_opensMeasurableSpace (μ := (μ₀ : Measure E))).tendsto t₀).eventually
      (Metric.ball_mem_nhds _ hη0)
  refine ⟨_, inter_mem hμ₀ (Metric.ball_mem_nhds t₀ (by positivity : 0 < η / (R + 1))), ?_⟩
  filter_upwards [hR, (Metric.tendsto_nhds.1 hpt) η hη0] with i hi hi' y
    ⟨(hy₀ : dist _ _ < η), hy⟩
  -- The tail of `μ i` outside the ball of radius `R`, and the modulus of continuity at `t₀`.
  have htail : (μ i : Measure E).real {x | (R : ℝ) < ‖x‖} ≤ η := by
    refine (measureReal_mono fun x hx ↦ ?_).trans (ENNReal.toReal_le_of_le_ofReal hη0.le hi)
    simp only [mem_ofPred_eq, ← NNReal.coe_le_coe, coe_nndist, dist_zero_left] at hx ⊢
    exact hx.le
  have hRy : (R : ℝ) * ‖y - t₀‖ < η := by
    rw [Metric.mem_ball, dist_eq_norm, lt_div_iff₀ (by positivity)] at hy
    nlinarith [norm_nonneg (y - t₀), R.coe_nonneg]
  have hi_mod := norm_charFun_sub_charFun_le (μ i : Measure E) R.coe_nonneg y t₀
  rw [probReal_univ, mul_one] at hi_mod
  calc dist (charFun (μ₀ : Measure E) y) (charFun (μ i : Measure E) y)
      ≤ dist (charFun (μ₀ : Measure E) y) (charFun (μ₀ : Measure E) t₀) +
          dist (charFun (μ i : Measure E) t₀) (charFun (μ₀ : Measure E) t₀) +
          ‖charFun (μ i : Measure E) y - charFun (μ i : Measure E) t₀‖ := by
        rw [← dist_eq_norm, dist_comm (charFun (μ i : Measure E) t₀),
          dist_comm (charFun (μ i : Measure E) y)]
        exact dist_triangle4 _ _ _ _
    _ < η + η + 3 * η := by linarith
    _ = ε := by rw [hη]; ring

end TauCeti
