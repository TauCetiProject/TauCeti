/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import TauCeti.Analysis.NeuralNetwork.Shallow.Basic
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Sigmoidal activations and their convergence to steps

An activation `σ : ℝ → ℝ` is *sigmoidal* when it is measurable and bounded, with limit `0` at
`-∞` and limit `1` at `+∞`. Sharpened and shifted copies `s ↦ σ (l * s + √l)` of a sigmoidal
activation converge, as `l → ∞`, to the step `1[s ≥ 0]`: the argument `l * s + √l` tends to `+∞`
when `0 ≤ s` (the shift `√l` takes care of `s = 0`) and to `-∞` when `s < 0`. The convergence
holds at every point and, composed with a measurable real function `g` on a finite measure
space, in `L^p` for every `p ≠ ∞`. For `g x = ⟪w, x⟫ + b` these are the hidden units of a
one-hidden-layer network converging to the indicator of a half-space, so networks with a sigmoidal
activation approximate those with the Heaviside activation in `L^p`.

## Main definitions

* `TauCeti.IsSigmoidal`: the predicate, with `TauCeti.isSigmoidal_iff` and the projections
  `IsSigmoidal.measurable`, `IsSigmoidal.exists_abs_le`, `IsSigmoidal.tendsto_atBot` and
  `IsSigmoidal.tendsto_atTop`.

## Main results

* `TauCeti.isSigmoidal_sigmoid`, `TauCeti.isSigmoidal_indicator_Ici`: the logistic function and
  the Heaviside step are sigmoidal.
* `TauCeti.ShallowNet.memLp_eval`: a one-hidden-layer network with a bounded measurable activation,
  for instance a sigmoidal one, is in `L^p` of a finite measure.
* `TauCeti.IsSigmoidal.tendsto_comp_mul_add_sqrt`: pointwise convergence to the step.
* `TauCeti.IsSigmoidal.tendsto_lintegral_enorm_rpow_sub_indicator`,
  `TauCeti.IsSigmoidal.tendsto_eLpNorm_sub_indicator`: convergence in `L^p` of a finite measure.
* `TauCeti.IsSigmoidal.tendsto_eLpNorm_unit_sub_step`: the hidden units
  `x ↦ σ (l * (⟪w, x⟫ + b) + √l)` converge in `L^p` to the step `x ↦ 1[⟪w, x⟫ + b ≥ 0]`.
* `TauCeti.IsSigmoidal.exists_eLpNorm_eval_sub_eval_step_lt`: networks with the Heaviside activation
  are approximated in `L^p` by networks of the same width with a sigmoidal activation.

## References

* A. Pinkus, *Approximation theory of the MLP model in neural networks*, Acta Numerica 8 (1999),
  143–195: p. 150 for the limits at `±∞`, p. 179 for bounded measurable sigmoidal functions.
* A. R. Barron, *Universal approximation bounds for superpositions of a sigmoidal function*,
  IEEE Trans. Inform. Theory 39 (1993), 930–945, for the approximation of steps by sigmoidal
  units.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal RealInnerProductSpace

namespace TauCeti

variable {σ : ℝ → ℝ}

/-- A sigmoidal activation: measurable, bounded, with limit `0` at `-∞` and limit `1` at `+∞`. -/
def IsSigmoidal (σ : ℝ → ℝ) : Prop :=
  Measurable σ ∧ (∃ M, ∀ t, |σ t| ≤ M) ∧ Tendsto σ atBot (𝓝 0) ∧ Tendsto σ atTop (𝓝 1)

/-- An activation is sigmoidal exactly when it is measurable and bounded and tends to `0` at `-∞`
and to `1` at `+∞`. -/
theorem isSigmoidal_iff : IsSigmoidal σ ↔
    Measurable σ ∧ (∃ M, ∀ t, |σ t| ≤ M) ∧ Tendsto σ atBot (𝓝 0) ∧ Tendsto σ atTop (𝓝 1) :=
  Iff.rfl

/-- The logistic function `t ↦ (1 + exp (-t))⁻¹` is sigmoidal. -/
theorem isSigmoidal_sigmoid : IsSigmoidal Real.sigmoid :=
  isSigmoidal_iff.2 ⟨continuous_sigmoid.measurable,
    ⟨1, fun t => by rw [abs_of_nonneg (Real.sigmoid_nonneg t)]; exact Real.sigmoid_le_one t⟩,
    Real.tendsto_sigmoid_atBot, Real.tendsto_sigmoid_atTop⟩

/-- The Heaviside step `t ↦ 1[t ≥ 0]` is sigmoidal. -/
theorem isSigmoidal_indicator_Ici : IsSigmoidal ((Ici (0 : ℝ)).indicator 1) := by
  refine isSigmoidal_iff.2 ⟨measurable_one.indicator measurableSet_Ici, ⟨1, fun t => ?_⟩,
    (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_, (tendsto_const_nhds (x := (1 : ℝ))).congr' ?_⟩
  · by_cases ht : t ∈ Ici (0 : ℝ)
    · simp only [indicator_of_mem ht, Pi.one_apply, abs_one, le_refl]
    · simp only [indicator_of_notMem ht, abs_zero, zero_le_one]
  · filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
    exact (indicator_of_notMem (notMem_Ici.2 ht) (1 : ℝ → ℝ)).symm
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (indicator_of_mem (mem_Ici.2 ht) (1 : ℝ → ℝ)).symm

/-- A network with a bounded measurable activation realizes a function in `L^p(μ)`, for every finite
measure `μ` and every `p`. -/
theorem ShallowNet.memLp_eval {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ] {m : ℕ}
    {p : ℝ≥0∞} (N : ShallowNet E m) (hσ : Measurable σ) (hb : ∃ M, ∀ t, |σ t| ≤ M) :
    MemLp (N.eval σ) p μ := by
  obtain ⟨M, hM⟩ := hb
  have h : N.eval σ = fun x ↦ (∑ i, N.coeff i * σ (⟪N.weight i, x⟫ + N.bias i)) + N.outBias :=
    funext (N.eval_apply σ)
  rw [h]
  exact (memLp_finsetSum _ fun i _ ↦ (MemLp.of_bound
    (hσ.comp_aemeasurable (by fun_prop)).aestronglyMeasurable M
    (.of_forall fun _ ↦ hM _)).const_mul _).add (memLp_const _)

namespace IsSigmoidal

/-- A sigmoidal activation is measurable. -/
theorem measurable (hσ : IsSigmoidal σ) : Measurable σ := (isSigmoidal_iff.1 hσ).1

/-- A sigmoidal activation is bounded. -/
theorem exists_abs_le (hσ : IsSigmoidal σ) : ∃ M, ∀ t, |σ t| ≤ M := (isSigmoidal_iff.1 hσ).2.1

/-- A sigmoidal activation tends to `0` at `-∞`. -/
theorem tendsto_atBot (hσ : IsSigmoidal σ) : Tendsto σ atBot (𝓝 0) := (isSigmoidal_iff.1 hσ).2.2.1

/-- A sigmoidal activation tends to `1` at `+∞`. -/
theorem tendsto_atTop (hσ : IsSigmoidal σ) : Tendsto σ atTop (𝓝 1) := (isSigmoidal_iff.1 hσ).2.2.2

/-- For a sigmoidal activation `σ` and every real `s`, the values `σ (l * s + √l)` tend, as
`l → ∞`, to the step `1[s ≥ 0]`: to `1` when `0 ≤ s` and to `0` when `s < 0`. -/
theorem tendsto_comp_mul_add_sqrt (hσ : IsSigmoidal σ) (s : ℝ) :
    Tendsto (fun l : ℝ => σ (l * s + √l)) atTop (𝓝 ((Ici (0 : ℝ)).indicator 1 s)) := by
  rcases le_or_gt 0 s with hs | hs
  · rw [indicator_of_mem (mem_Ici.2 hs), Pi.one_apply]
    refine hσ.tendsto_atTop.comp (tendsto_atTop_mono' _ ?_ Real.tendsto_sqrt_atTop)
    filter_upwards [eventually_ge_atTop 0] with l hl
    exact le_add_of_nonneg_left (mul_nonneg hl hs)
  · rw [indicator_of_notMem (notMem_Ici.2 hs)]
    -- For `l ≥ 0` the argument is `√l * (√l * s + 1)`, a product tending to `+∞ * -∞`.
    have h : Tendsto (fun l : ℝ => √l * (√l * s + 1)) atTop atBot :=
      Real.tendsto_sqrt_atTop.atTop_mul_atBot₀
        (tendsto_atBot_add_const_right _ _ (Real.tendsto_sqrt_atTop.atTop_mul_const_of_neg hs))
    refine hσ.tendsto_atBot.comp (h.congr' ?_)
    filter_upwards [eventually_ge_atTop 0] with l hl
    rw [mul_add, ← mul_assoc, Real.mul_self_sqrt hl, mul_one]

variable {α : Type*} {m : MeasurableSpace α}

/-- For a sigmoidal activation `σ`, a finite measure `μ`, a real function `g` and an exponent
`q > 0`, the integrals of `|σ (l * g x + √l) - 1[g x ≥ 0]| ^ q` tend to `0` as `l → ∞`. No
measurability of `g` is assumed; the lower Lebesgue integral is used. -/
theorem tendsto_lintegral_enorm_rpow_sub_indicator (hσ : IsSigmoidal σ) (μ : Measure α)
    [IsFiniteMeasure μ] (g : α → ℝ) {q : ℝ} (hq : 0 < q) :
    Tendsto (fun l : ℝ => ∫⁻ x, ‖σ (l * g x + √l) - (Ici (0 : ℝ)).indicator 1 (g x)‖ₑ ^ q ∂μ)
      atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := hσ.exists_abs_le
  -- Replace each integrand by a measurable minorant with the same integral.
  choose h hmeas hle hint using fun l : ℝ => exists_measurable_le_lintegral_eq (μ := μ)
    fun x => ‖σ (l * g x + √l) - (Ici (0 : ℝ)).indicator 1 (g x)‖ₑ ^ q
  simp_rw [hint]
  have hbound (l : ℝ) (x : α) : h l x ≤ ENNReal.ofReal (M + 1) ^ q := by
    refine (hle l x).trans (ENNReal.rpow_le_rpow ?_ hq.le)
    rw [Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans (add_le_add (hM _) ?_))
    by_cases hx : g x ∈ Ici (0 : ℝ)
    · simp only [indicator_of_mem hx, Pi.one_apply, abs_one, le_refl]
    · simp only [indicator_of_notMem hx, abs_zero, zero_le_one]
  have hlim (x : α) : Tendsto (fun l => h l x) atTop (𝓝 0) := by
    have h0 := ((ENNReal.continuous_rpow_const (y := q)).tendsto' 0 0
      (ENNReal.zero_rpow_of_pos hq)).comp ((continuous_eNorm.tendsto' (0 : ℝ) 0 eNorm_zero).comp
        (tendsto_sub_nhds_zero_iff.2 (hσ.tendsto_comp_mul_add_sqrt (g x))))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le)
      fun l => hle l x
  have hfin : ∫⁻ _, ENNReal.ofReal (M + 1) ^ q ∂μ ≠ ∞ := by
    rw [lintegral_const]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top)
      (measure_ne_top μ univ)
  have key := tendsto_lintegral_filter_of_dominated_convergence (μ := μ) (F := h) (f := 0) _
    (.of_forall hmeas) (.of_forall fun l => .of_forall (hbound l)) hfin (.of_forall hlim)
  rwa [Pi.zero_def, lintegral_zero] at key

/-- For a sigmoidal activation `σ`, a finite measure `μ`, a real function `g` and an exponent
`p ≠ ∞`, the functions `x ↦ σ (l * g x + √l)` converge to the step `x ↦ 1[g x ≥ 0]` in the
`L^p(μ)` seminorm as `l → ∞`, for every almost everywhere measurable real function `g`. -/
theorem tendsto_eLpNorm_sub_indicator (hσ : IsSigmoidal σ) (μ : Measure α) [IsFiniteMeasure μ]
    {g : α → ℝ} (hg : AEMeasurable g μ) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    Tendsto
      (fun l : ℝ => eLpNorm (fun x => σ (l * g x + √l) - (Ici (0 : ℝ)).indicator 1 (g x)) p μ)
      atTop (𝓝 0) := by
  have hmeas (l : ℝ) : AEStronglyMeasurable
      (fun x => σ (l * g x + √l) - (Ici (0 : ℝ)).indicator 1 (g x)) μ :=
    ((hσ.measurable.comp_aemeasurable ((hg.const_mul l).add_const _)).sub
      ((measurable_one.indicator measurableSet_Ici).comp_aemeasurable hg)).aestronglyMeasurable
  rcases eq_or_ne p 0 with rfl | hp0
  · simp only [eLpNorm_exponent_zero (hmeas _), tendsto_const_nhds]
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  simp_rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (hmeas _)]
  have key := ((ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0).comp
    (hσ.tendsto_lintegral_enorm_rpow_sub_indicator μ g hq)
  rwa [ENNReal.zero_rpow_of_pos (one_div_pos.2 hq)] at key

/-- For a sigmoidal activation `σ`, a finite measure `μ` on a real inner product space whose open
sets are measurable, a weight `w`, a bias `b` and an exponent `p ≠ ∞` (for instance `p = 2`), the
hidden units `x ↦ σ (l * (⟪w, x⟫ + b) + √l)` converge to the step `x ↦ 1[⟪w, x⟫ + b ≥ 0]` in the
`L^p(μ)` seminorm as `l → ∞`. -/
theorem tendsto_eLpNorm_unit_sub_step {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E] (hσ : IsSigmoidal σ)
    (μ : Measure E) [IsFiniteMeasure μ] (w : E) (b : ℝ) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    Tendsto
      (fun l : ℝ => eLpNorm
        (fun x => σ (l * (⟪w, x⟫ + b) + √l) - (Ici (0 : ℝ)).indicator 1 (⟪w, x⟫ + b)) p μ)
      atTop (𝓝 0) :=
  hσ.tendsto_eLpNorm_sub_indicator μ
    ((continuous_const.inner continuous_id).add continuous_const).aemeasurable hp

section Network

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ] {m : ℕ} {p : ℝ≥0∞}

/-- For a sigmoidal activation `σ`, a finite measure `μ` and an exponent `p ≠ ∞`, every network
with the Heaviside activation is approximated in the `L^p(μ)` seminorm by networks of the same width
with activation `σ`. -/
theorem exists_eLpNorm_eval_sub_eval_step_lt (hσ : IsSigmoidal σ)
    (N : ShallowNet E m) (hp : p ≠ ∞) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ M : ShallowNet E m,
      eLpNorm (fun x ↦ M.eval σ x - N.eval ((Ici (0 : ℝ)).indicator 1) x) p μ < ε := by
  -- Sharpen and shift every hidden unit of `N`.
  let M (l : ℝ) : ShallowNet E m :=
    { N with weight := fun i ↦ l • N.weight i, bias := fun i ↦ l * N.bias i + √l }
  let D (l : ℝ) (i : Fin m) (x : E) : ℝ :=
    σ (l * (⟪N.weight i, x⟫ + N.bias i) + √l) -
      (Ici (0 : ℝ)).indicator 1 (⟪N.weight i, x⟫ + N.bias i)
  have hM (l : ℝ) : (fun x ↦ (M l).eval σ x - N.eval ((Ici (0 : ℝ)).indicator 1) x) =
      ∑ i, N.coeff i • D l i := by
    funext x
    simp only [ShallowNet.eval_apply, M, D, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub, real_inner_smul_left, mul_add,
      add_assoc]
  rcases eq_or_ne μ 0 with rfl | hμ
  · exact ⟨N, by simpa using hε.bot_lt⟩
  -- The triangle inequality needs an exponent `q ≥ 1`; on a finite measure space the seminorm for
  -- `p ≤ q` is at most a constant times the one for `q`.
  set q := max p 1
  set C := μ univ ^ (1 / p.toReal - 1 / q.toReal)
  have hC : C ≠ ∞ :=
    ENNReal.rpow_ne_top_of_ne_zero (Measure.measure_univ_ne_zero.2 hμ) (measure_ne_top μ univ)
  have hlim : Tendsto (fun l ↦ (∑ i, ‖N.coeff i‖ₑ * eLpNorm (D l i) q μ) * C) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const (tendsto_finsetSum Finset.univ fun i _ ↦
      ENNReal.Tendsto.const_mul (hσ.tendsto_eLpNorm_unit_sub_step μ (N.weight i) (N.bias i)
        (max_ne_top hp ENNReal.one_ne_top)) (.inr eNorm_ne_top)) (.inr hC)
  obtain ⟨l, hl⟩ := (hlim.eventually (gt_mem_nhds hε.bot_lt)).exists
  refine ⟨M l, lt_of_le_of_lt ?_ hl⟩
  have hmeas : AEStronglyMeasurable
      (fun x ↦ (M l).eval σ x - N.eval ((Ici (0 : ℝ)).indicator 1) x) μ :=
    ((M l).memLp_eval (p := p) hσ.measurable hσ.exists_abs_le).aestronglyMeasurable.sub
      (N.memLp_eval (p := p) isSigmoidal_indicator_Ici.measurable
        isSigmoidal_indicator_Ici.exists_abs_le).aestronglyMeasurable
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (le_max_left p 1) hmeas).trans ?_
  rw [hM]
  gcongr
  exact (eLpNorm_sum_le (le_max_right p 1)).trans
    (Finset.sum_le_sum fun i _ ↦ (eLpNorm_const_smul _ _ _ _).le)

end Network

end IsSigmoidal

end TauCeti
