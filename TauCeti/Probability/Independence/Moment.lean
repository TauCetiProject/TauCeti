/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.LpSeminorm.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Moment norms of approximations with independent errors

If approximations converge almost surely and their norms are independent of the norms
of their respective errors, their extended moment norms converge at every exponent.
This includes the essential supremum, even though the errors need not converge in
essential supremum. The main application is to partial sums of independent series.

On the event that the error is smaller than a fixed positive number, the norm of the
approximation is bounded by the norm of the limit plus that number. Independence
factors the moment norm on this event, whose indicator tends to one almost surely.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The extended moment norm of an independent scalar multiple is the product of
the two moment norms, including at the essential supremum. -/
theorem IndepFun.eLpNorm_smul {𝕜 E : Type*} [TopologicalSpace 𝕜] [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace 𝕜] [TopologicalSpace.PseudoMetrizableSpace E]
    [MeasurableSpace 𝕜] [MeasurableSpace E]
    [BorelSpace 𝕜] [BorelSpace E] [ContinuousENorm 𝕜] [ContinuousENorm E]
    [SMul 𝕜 E] [ContinuousSMul 𝕜 E] [ENormSMulClass 𝕜 E]
    [IsFiniteMeasure μ] {a : Ω → 𝕜} {X : Ω → E} (hi : IndepFun a X μ)
    (ha : AEStronglyMeasurable a μ) (hX : AEStronglyMeasurable X μ) (p : ℝ≥0∞) :
    eLpNorm (fun ω ↦ a ω • X ω) p μ = eLpNorm a p μ * eLpNorm X p μ := by
  have ha' := ha.aestronglyMeasurable_id_map
  have hX' := hX.aestronglyMeasurable_id_map
  have hm : AEStronglyMeasurable (fun z : 𝕜 × E ↦ id z.1 • id z.2)
      ((μ.map a).prod (μ.map X)) := ha'.comp_fst.smul hX'.comp_snd
  have he := hi.map_prod_eq_prod_map_map ha.aemeasurable hX.aemeasurable
  rw [← he] at hm
  have h := eLpNorm_map_measure (p := p) hm (ha.aemeasurable.prodMk hX.aemeasurable)
  rw [he, TauCeti.eLpNorm_prod_smul ha' hX', eLpNorm_map_measure ha' ha.aemeasurable,
    eLpNorm_map_measure hX' hX.aemeasurable] at h
  exact h.symm

variable [IsProbabilityMeasure μ] {E : Type*} [SeminormedAddCommGroup E]
  {X : ℕ → Ω → E} {S : Ω → E}

/-- If the approximation norm is independent of the error norm at every stage,
almost sure convergence gives convergence of all extended moment norms. Neither the
limit nor the approximations need have finite moments. -/
theorem tendsto_eLpNorm_of_ae_tendsto_of_indepFun
    (hX : ∀ n, AEStronglyMeasurable (X n) μ)
    (hc : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X n ω) atTop (𝓝 (S ω)))
    (hi : ∀ n, IndepFun (fun ω ↦ ‖X n ω‖) (fun ω ↦ ‖S ω - X n ω‖) μ) (p : ℝ≥0∞) :
    Tendsto (fun n ↦ eLpNorm (X n) p μ) atTop (𝓝 (eLpNorm S p μ)) := by
  have hS := aestronglyMeasurable_of_tendsto_ae atTop hX hc
  rcases eq_or_ne p 0 with rfl | hp
  · simp [eLpNorm_exponent_zero hS, eLpNorm_exponent_zero (hX _)]
  refine tendsto_of_le_liminf_of_limsup_le (Lp.eLpNorm_lim_le_liminf_eLpNorm hX S hS hc) ?_
  have hε : Tendsto (fun ε : ℝ ↦ eLpNorm (fun ω ↦ ‖S ω‖ + ε) p μ)
      (𝓝[>] 0) (𝓝 (eLpNorm S p μ)) := by
    have h : Tendsto (fun ε : ℝ ↦ eLpNorm
        ((fun ω ↦ ‖S ω‖) - (fun ω ↦ ‖S ω‖ + ε)) p μ) (𝓝[>] 0) (𝓝 0) := by
      simp only [Pi.sub_def, sub_add_eq_sub_sub, sub_self, zero_sub,
        eLpNorm_const _ hp (NeZero.ne μ),
        measure_univ, ENNReal.one_rpow, mul_one, eNorm_neg]
      exact tendsto_nhdsWithin_of_tendsto_nhds (continuous_eNorm.tendsto' 0 0 (by simp))
    simpa only [sub_zero, eLpNorm_norm_of_seminormedAddGroup S hS] using
      TauCeti.tendsto_eLpNorm_sub_of_tendsto_eLpNorm_sub (Y := 0) h
  apply ge_of_tendsto hε
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  let χ := (Set.Iio ε).indicator (fun _ ↦ (1 : ℝ))
  have hm : Measurable χ := measurable_const.indicator measurableSet_Iio
  let W (n : ℕ) (ω : Ω) := χ ‖S ω - X n ω‖
  have hW (n : ℕ) : AEStronglyMeasurable (W n) μ :=
    (hm.comp_aemeasurable (hS.sub (hX n)).norm.aemeasurable).aestronglyMeasurable
  have hlim : 1 ≤ liminf (fun n ↦ eLpNorm (W n) p μ) atTop := by
    have ht : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ W n ω) atTop (𝓝 1) := by
      filter_upwards [hc] with ω hω
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hω.eventually (Metric.ball_mem_nhds _ hε)] with n hn
      exact (Set.indicator_of_mem (by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
        using hn : ‖S ω - X n ω‖ ∈ Set.Iio ε) (fun _ ↦ (1 : ℝ))).symm
    simpa [eLpNorm_const _ hp (NeZero.ne μ)] using
      Lp.eLpNorm_lim_le_liminf_eLpNorm (p := p) hW (fun _ ↦ 1) aestronglyMeasurable_const ht
  refine (le_mul_of_one_le_right' hlim).trans (ENNReal.le_limsup_mul.trans ?_)
  refine limsup_le_of_le (by isBoundedDefault) (.of_forall fun n ↦ ?_)
  have hind : IndepFun (W n) (fun ω ↦ ‖X n ω‖) μ := (hi n).symm.comp hm measurable_id
  rw [Pi.mul_apply, mul_comm, ← eLpNorm_norm_of_seminormedAddGroup (X n) (hX n),
    ← hind.eLpNorm_smul (hW n) (hX n).norm]
  refine eLpNorm_mono ((hW n).smul (hX n).norm) fun ω ↦ ?_
  simp only [W, χ, Set.indicator, Set.mem_Iio]
  split_ifs with h
  · rw [one_smul, norm_norm, Real.norm_of_nonneg (by positivity)]
    exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add_right h.le _)
  · simp

end ProbabilityTheory
