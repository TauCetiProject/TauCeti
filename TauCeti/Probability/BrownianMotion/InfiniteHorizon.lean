/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.ExponentialMartingale
public import TauCeti.Probability.BrownianMotion.WienerMeasure
import TauCeti.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import TauCeti.MeasureTheory.Measure.MutuallySingular
import TauCeti.Probability.BrownianMotion.TimeInversion

/-!
# Drifted Brownian motion on the infinite time horizon

Let `B` be a Brownian motion. On every finite horizon `[0, T]` the laws of the paths of `B` and of
`B t + θ t` are mutually absolutely continuous, with density `exp (θ B T - θ² T / 2)`
(`ProbabilityTheory.IsPreBrownianReal.map_add_eq_map_withDensity`, for the shift
`TauCeti.Probability.isCameronMartinShift_mul`). On `[0, ∞)` this fails for every `θ ≠ 0`: since
`B t / t` tends to `0`, the path of `B t + θ t` has slope `θ` at infinity, and the two laws are
mutually singular. The density process shows the same: it tends to `0` almost surely, although its
expectation is `1` at every time, so it is not uniformly integrable.

## Main results

* `ProbabilityTheory.IsPreBrownianReal.mutuallySingular_map_add_map_add`: if `(h t - k t) / t` does
  not tend to `0` at infinity, then the laws of `B + h` and `B + k` are mutually singular.
* `ProbabilityTheory.IsPreBrownianReal.mutuallySingular_map_add_mul_map_add_mul`: the laws of
  Brownian motion with two different constant drifts are mutually singular.
* `TauCeti.mutuallySingular_map_add_map_add_wienerMeasure` and
  `TauCeti.mutuallySingular_map_add_smul_map_add_smul_wienerMeasure`: the previous two statements
  for translates of Wiener measure on the space of continuous paths.
* `ProbabilityTheory.IsBrownianReal.tendsto_exponentialMartingale_atTop`: for `θ ≠ 0` the
  exponential martingale tends to `0` almost surely.
* `ProbabilityTheory.IsPreBrownianReal.uniformIntegrable_exponentialMartingale_iff`: the exponential
  martingale is uniformly integrable only for `θ = 0`.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §3.5.C.
* P. Mörters, Y. Peres, *Brownian Motion*, Corollary 1.11.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- **Singular shifts on the infinite horizon.** If `(h t - k t) / t` does not tend to `0` as `t`
tends to infinity, then the laws of the paths of `B + h` and `B + k` on `[0, ∞)` are mutually
singular. The random path is assumed to be almost everywhere measurable, so that it has a law. -/
theorem IsPreBrownianReal.mutuallySingular_map_add_map_add (hB : IsPreBrownianReal B P)
    (hm : AEMeasurable (fun ω t ↦ B t ω) P) {h k : ℝ≥0 → ℝ}
    (hhk : ¬Tendsto (fun t ↦ (h t - k t) / t) atTop (𝓝 0)) :
    P.map (fun ω t ↦ B t ω + h t) ⟂ₘ P.map (fun ω t ↦ B t ω + k t) := by
  -- Along a suitable sequence `s`, the slopes `(x (s n) - k (s n)) / s n` tell the laws apart.
  obtain ⟨s, hs, hs'⟩ : ∃ s : ℕ → ℝ≥0, Tendsto s atTop atTop ∧
      ¬Tendsto (fun n ↦ (h (s n) - k (s n)) / s n) atTop (𝓝 0) := by
    by_contra! hcon
    exact hhk (tendsto_of_seq_tendsto hcon)
  let S : Set (ℝ≥0 → ℝ) := {x | Tendsto (fun n ↦ (x (s n) - k (s n)) / s n) atTop (𝓝 0)}
  have hS : MeasurableSet S := measurableSet_tendsto _ fun n ↦ by fun_prop
  have hmap (g : ℝ≥0 → ℝ) : AEMeasurable (fun ω t ↦ B t ω + g t) P :=
    (measurable_add_const g).comp_aemeasurable hm
  have hlim := hB.tendsto_eval_div_of_tendsto_atTop hs
  refine ⟨S, hS, ?_, ?_⟩
  · rw [Measure.map_apply_of_aemeasurable (hmap h) hS]
    refine measure_eq_zero_iff_ae_notMem.2 (hlim.mono fun ω hω hωS ↦ hs' ?_)
    simpa using (hωS.sub hω).congr fun n ↦ by ring
  · rw [Measure.map_apply_of_aemeasurable (hmap k) hS.compl]
    refine measure_eq_zero_iff_ae_notMem.2 (hlim.mono fun ω hω ↦ ?_)
    simpa [S] using hω

/-- Two lines of different slope do not come close at infinity, relative to the time. -/
private theorem not_tendsto_mul_sub_mul_div {θ η : ℝ} (hθ : θ ≠ η) :
    ¬Tendsto (fun t : ℝ≥0 ↦ (θ * t - η * t) / t) atTop (𝓝 0) := by
  refine fun hlim ↦ sub_ne_zero.2 hθ (tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim)
  filter_upwards [eventually_gt_atTop 0] with t ht
  have : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  field_simp

/-- **Different constant drifts are mutually singular on the infinite horizon.** For `θ ≠ η` the
laws of the paths of `B t + θ t` and `B t + η t` on `[0, ∞)` are mutually singular. -/
theorem IsPreBrownianReal.mutuallySingular_map_add_mul_map_add_mul (hB : IsPreBrownianReal B P)
    (hm : AEMeasurable (fun ω t ↦ B t ω) P) {θ η : ℝ} (hθ : θ ≠ η) :
    P.map (fun ω (t : ℝ≥0) ↦ B t ω + θ * t) ⟂ₘ P.map (fun ω (t : ℝ≥0) ↦ B t ω + η * t) :=
  hB.mutuallySingular_map_add_map_add hm (not_tendsto_mul_sub_mul_div hθ)

/-- If `x / s` tends to `0` while `s` tends to infinity, then `exp (θ x - θ² s / 2)` tends to `0`
for `θ ≠ 0`. -/
private theorem tendsto_exp_mul_sub_of_tendsto_div {ι : Type*} {l : Filter ι} {s : ι → ℝ≥0}
    {x : ι → ℝ} {θ : ℝ} (hθ : θ ≠ 0) (hs : Tendsto s l atTop)
    (hx : Tendsto (fun i ↦ x i / s i) l (𝓝 0)) :
    Tendsto (fun i ↦ Real.exp (θ * x i - θ ^ 2 * s i / 2)) l (𝓝 0) := by
  have hneg : θ * 0 - θ ^ 2 / 2 < 0 := by
    have := sq_pos_of_ne_zero hθ
    linarith
  refine Real.tendsto_exp_atBot.comp (((NNReal.tendsto_coe_atTop.2 hs).atTop_mul_neg hneg
    ((hx.const_mul θ).sub_const _)).congr' ?_)
  filter_upwards [hs.eventually_gt_atTop 0] with i hi
  have : (s i : ℝ) ≠ 0 := by exact_mod_cast hi.ne'
  field_simp

/-- For `θ ≠ 0` the exponential martingale `exp (θ B t - θ² t / 2)` of a Brownian motion tends to
`0` almost surely as `t` tends to infinity, although its expectation is always `1`. -/
theorem IsBrownianReal.tendsto_exponentialMartingale_atTop (hB : IsBrownianReal B P) {θ : ℝ}
    (hθ : θ ≠ 0) :
    ∀ᵐ ω ∂P, Tendsto (fun t ↦ TauCeti.Probability.exponentialMartingale θ B t ω) atTop (𝓝 0) := by
  filter_upwards [hB.tendsto_div_atTop] with ω hω
  simpa only [TauCeti.Probability.exponentialMartingale_def, id_eq] using
    tendsto_exp_mul_sub_of_tendsto_div hθ tendsto_id hω

/-- The exponential martingale `exp (θ B t - θ² t / 2)`, `t ≥ 0`, is uniformly integrable only in
the trivial case `θ = 0`. -/
theorem IsPreBrownianReal.uniformIntegrable_exponentialMartingale_iff (hB : IsPreBrownianReal B P)
    {θ : ℝ} :
    UniformIntegrable (TauCeti.Probability.exponentialMartingale θ B) 1 P ↔ θ = 0 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  refine ⟨fun hui ↦ by_contra fun hθ ↦ ?_, ?_⟩
  swap
  · rintro rfl
    rw [TauCeti.Probability.exponentialMartingale_zero_left]
    exact uniformIntegrable_const le_rfl ENNReal.one_ne_top (memLp_const (1 : ℝ))
  -- Along the integers the martingale would converge to `0` in `L¹`, but its expectation is `1`.
  have hs : Tendsto (fun n : ℕ ↦ (n : ℝ≥0)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlim : ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ TauCeti.Probability.exponentialMartingale θ B n ω) atTop (𝓝 0) := by
    filter_upwards [hB.tendsto_eval_div_of_tendsto_atTop hs] with ω hω
    simpa only [TauCeti.Probability.exponentialMartingale_def] using
      tendsto_exp_mul_sub_of_tendsto_div hθ hs hω
  have hL1 := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
    (fun n : ℕ ↦ hui.aestronglyMeasurable (n : ℝ≥0)) (MemLp.zero (p := 1) (μ := P))
    (hui.unifIntegrable.comp fun n : ℕ ↦ (n : ℝ≥0)) hlim
  have hint := tendsto_integral_of_L1' (0 : Ω → ℝ)
    (.of_forall fun n : ℕ ↦ hB.integrable_exponentialMartingale θ n) hL1
  simp only [hB.integral_exponentialMartingale, Pi.zero_apply, integral_zero] at hint
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hint)

end ProbabilityTheory

namespace TauCeti

/-- **Singular translates of Wiener measure.** If `(h t - k t) / t` does not tend to `0` as `t`
tends to infinity, then the translates of Wiener measure by the continuous paths `h` and `k` are
mutually singular. -/
theorem mutuallySingular_map_add_map_add_wienerMeasure {h k : C(ℝ≥0, ℝ)}
    (hhk : ¬Tendsto (fun t : ℝ≥0 ↦ (h t - k t) / t) atTop (𝓝 0)) :
    wienerMeasure.map (· + h) ⟂ₘ wienerMeasure.map (· + k) := by
  have hc := ContinuousMap.measurable_coeFun (X := ℝ≥0) (Y := ℝ)
  refine .of_map hc.aemeasurable hc.aemeasurable ?_
  rw [Measure.map_map hc (by fun_prop), Measure.map_map hc (by fun_prop)]
  simpa only [Function.comp_def, FunLike.coe_add, Pi.add_def] using
    isPreBrownianReal_eval_wienerMeasure.mutuallySingular_map_add_map_add hc.aemeasurable hhk

/-- **Drifted Wiener measures are mutually singular.** For `θ ≠ η` the translates of Wiener measure
by the lines `t ↦ θ t` and `t ↦ η t` are mutually singular. -/
theorem mutuallySingular_map_add_smul_map_add_smul_wienerMeasure {θ η : ℝ} (hθ : θ ≠ η) :
    wienerMeasure.map (· + θ • ContinuousMap.coeNNRealReal) ⟂ₘ
      wienerMeasure.map (· + η • ContinuousMap.coeNNRealReal) :=
  mutuallySingular_map_add_map_add_wienerMeasure (by simpa using not_tendsto_mul_sub_mul_div hθ)

end TauCeti
