/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.InfinitelyDivisible.Exponent
public import TauCeti.Probability.LevyProcesses.Basic
public import TauCeti.Probability.LevyProcesses.Jump.Measure
import TauCeti.MeasureTheory.Integral.Cadlag
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Probability.LevyProcesses.CadlagLaw
import TauCeti.Probability.LevyProcesses.Jump.Exponential
import TauCeti.Probability.LevyProcesses.Jump.Poisson
import TauCeti.Probability.PointProcess.Poisson.Dichotomy
import TauCeti.Probability.Process.SkorokhodSpace.Modification

/-!
# Lévy processes with summable jumps

Let `X` be a Lévy process whose law at time `1` has the Lévy–Khintchine triplet `(b, σ², ν)`, and
let `N = ∑ δ_{(s, ΔX_s)}` be the random measure of its jumps. Suppose that
`∫ min(1, |x|) dν < ∞`, and let `d = b - ∫ x 1_{|x| ≤ 1} dν`, the drift that remains when the small
jumps are not compensated.

* Almost surely, the jumps up to any time `t` are absolutely summable: `r` is integrable against
  `N` over `(0, t] × ℝ`
  (`TauCeti.IsLevyProcess.ae_forall_integrableOn_levyJumpMeasure`).
* Without its jumps, `X` is Gaussian: `X t - ∫_{(0,t] × ℝ} r N(ds, dr)` has the law `N(t d, t σ²)`
  (`TauCeti.IsLevyProcess.hasLaw_sub_setIntegral_levyJumpMeasure`).
* If `σ² = 0`, then almost surely `X t = d t + ∫_{(0,t] × ℝ} r N(ds, dr)` for all `t`: the process
  is a drift plus the sum of its jumps
  (`TauCeti.IsLevyProcess.ae_forall_eq_drift_add_setIntegral_levyJumpMeasure`).

As a consequence, `X` is almost surely the sum of finitely many jumps on every bounded time interval
if and only if `σ² = 0`, `ν` is finite and `d = 0`, that is, if and only if `X` is a compound
Poisson process (`TauCeti.IsLevyProcess.ae_forall_eq_setIntegral_levyJumpMeasure_iff`).

The law of `X t` without its jumps comes from the joint exponential formula for `X t` and its jumps
(`TauCeti.IsLevyProcess.integral_cexp_add_finsum_mem_jump`), which gives the characteristic function
of `X t` without its jumps of size at least `ε`. Dominated convergence lets `ε` tend to `0`.

## References

* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge Studies in
  Advanced Mathematics 68, Cambridge University Press, 1999, Theorems 19.3 and 21.2.
* R. L. Schilling, *An introduction to Lévy and Feller processes*, arXiv:1603.00251v2, §9.
-/

public section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
  {T : LevyTriplet}

/-! ### Cutting off the small jumps -/

/-- The jump size `x`, replaced by `0` if `|x| < 1 / (n + 1)`. -/
private noncomputable def cutoff (n : ℕ) : ℝ → ℝ :=
  {x : ℝ | 1 / (n + 1 : ℝ) ≤ |x|}.indicator id

private lemma measurable_cutoff (n : ℕ) : Measurable (cutoff n) :=
  measurable_id.indicator (measurableSet_le measurable_const measurable_norm)

private lemma abs_cutoff_le (n : ℕ) (x : ℝ) : |cutoff n x| ≤ |x| :=
  norm_indicator_le_norm_self id x

private lemma cutoff_of_le {n : ℕ} {x : ℝ} (hx : 1 / (n + 1 : ℝ) ≤ |x|) : cutoff n x = x :=
  indicator_of_mem (s := {x : ℝ | 1 / (n + 1 : ℝ) ≤ |x|}) (mem_ofPred.2 hx) id

private lemma cutoff_of_lt {n : ℕ} {x : ℝ} (hx : |x| < 1 / (n + 1 : ℝ)) : cutoff n x = 0 :=
  indicator_of_notMem (s := {x : ℝ | 1 / (n + 1 : ℝ) ≤ |x|})
    (fun h ↦ hx.not_ge (mem_ofPred.1 h)) id

private lemma eventually_le_abs {x : ℝ} (hx : x ≠ 0) : ∀ᶠ n : ℕ in atTop, 1 / (n + 1 : ℝ) ≤ |x| :=
  (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (abs_pos.2 hx)).mono fun _ ↦ le_of_lt

private lemma tendsto_cutoff (x : ℝ) : Tendsto (cutoff · x) atTop (𝓝 x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using squeeze_zero_norm (fun n ↦ abs_cutoff_le n 0) (by simp)
  · exact tendsto_const_nhds.congr' ((eventually_le_abs hx).mono fun _ h ↦ (cutoff_of_le h).symm)

/-- If `ν` integrates `x 1_{|x| ≤ 1}`, removing the jumps of size at least `1 / (n + 1)` from the
exponent of a triplet leaves in the limit the exponent `i d u - σ² u² / 2` of a Gaussian law, with
`d = b - ∫ x 1_{|x| ≤ 1} dν`. -/
private lemma tendsto_exponent_add_integral_cutoff
    (hν : Integrable (Real.truncate 1) T.levyMeasure) (u : ℝ) :
    Tendsto (fun n ↦ T.exponent u +
        ∫ x : ℝ, cexp (u * x * I) * (cexp ((-(u * cutoff n x) : ℝ) * I) - 1) ∂T.levyMeasure) atTop
      (𝓝 ((T.drift - ∫ x, Real.truncate 1 x ∂T.levyMeasure : ℝ) * u * I -
        (T.gaussVar : ℂ) * u ^ 2 / 2)) := by
  let F : ℕ → ℝ → ℂ := fun n x ↦ cexp (u * x * I) * (cexp ((-(u * cutoff n x) : ℝ) * I) - 1)
  have hFm (n : ℕ) : Measurable (F n) := by
    have := measurable_cutoff n
    fun_prop
  have hFi (n : ℕ) : Integrable (F n) T.levyMeasure := by
    refine T.integrable_of_norm_le (C := 2) (hFm n).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_) ?_
    · rw [norm_mul, ← ofReal_mul, norm_exp_ofReal_mul_I, one_mul]
      exact (norm_sub_le _ _).trans (by rw [norm_exp_ofReal_mul_I, norm_one]; norm_num)
    · have hε : (0 : ℝ) < 1 / (n + 1) := by positivity
      filter_upwards [Metric.ball_mem_nhds 0 hε] with x hx
      simp [F, cutoff_of_lt (by simpa using hx : |x| < 1 / (n + 1 : ℝ))]
  -- With the jumps of size at least `1 / (n + 1)` removed, only their compensation remains.
  have hF {n : ℕ} {x : ℝ} (hx : 1 / (n + 1 : ℝ) ≤ |x|) :
      levyIntegrand u x + F n x = -(u * (Real.truncate 1 x : ℂ) * I) := by
    have h : cexp (u * x * I) * cexp ((-(u * x) : ℝ) * I) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_zero]
      push_cast
      ring_nf
    simp only [F, cutoff_of_le hx, mul_sub, h, levyIntegrand_def]
    ring
  have hlim : Tendsto (fun n ↦ ∫ x, (levyIntegrand u x + F n x) ∂T.levyMeasure) atTop
      (𝓝 (∫ x, -(u * (Real.truncate 1 x : ℂ) * I) ∂T.levyMeasure)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ ‖levyIntegrand u x‖ + |u| * |Real.truncate 1 x|)
      (fun n ↦ ((measurable_levyIntegrand u).add (hFm n)).aestronglyMeasurable)
      ((T.integrable_levyIntegrand u).norm.add (hν.abs.const_mul _))
      (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · rcases le_or_gt (1 / (n + 1 : ℝ)) |x| with hx | hx
      · rw [hF hx]
        simp
      · simp only [F, cutoff_of_lt hx, mul_zero, neg_zero, ofReal_zero, zero_mul, Complex.exp_zero,
          sub_self, add_zero]
        exact le_add_of_nonneg_right (by positivity)
    · rcases eq_or_ne x 0 with rfl | hx
      · have h0 (n : ℕ) : cutoff n 0 = 0 := by simpa using abs_cutoff_le n 0
        simp [F, h0]
      · exact tendsto_const_nhds.congr' ((eventually_le_abs hx).mono fun _ h ↦ (hF h).symm)
  have hsum (n : ℕ) : T.exponent u + ∫ x, F n x ∂T.levyMeasure =
      (T.drift * u * I - (T.gaussVar : ℂ) * u ^ 2 / 2) +
        ∫ x, (levyIntegrand u x + F n x) ∂T.levyMeasure := by
    rw [integral_add (T.integrable_levyIntegrand u) (hFi n), LevyTriplet.exponent_def]
    ring
  refine (hlim.const_add _).congr' (.of_forall fun n ↦ (hsum n).symm) |>.trans_eq ?_
  rw [integral_neg, integral_mul_const, integral_const_mul, integral_complex_ofReal]
  push_cast
  ring_nf

namespace IsLevyProcess

/-! ### The process without its jumps -/

/-- **Summability of the jumps.** If the Lévy measure `ν` of a Lévy process satisfies
`∫ min(1, |x|) dν < ∞`, then almost surely the jumps up to every time `t` are absolutely
summable. -/
theorem ae_forall_integrableOn_levyJumpMeasure (hX : IsLevyProcess X P)
    (hT : HasLevyTriplet (P.map (X 1)) T)
    (hν : ∫⁻ x, ENNReal.ofReal (min 1 |x|) ∂T.levyMeasure < ∞) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      IntegrableOn (fun p : ℝ≥0 × ℝ ↦ p.2) (Ioc 0 t ×ˢ univ) (levyJumpMeasure X ω) := by
  obtain ⟨N, hN, hXN⟩ := hX.exists_isPoissonRandomMeasure_ae_eq_levyJumpMeasure hT
  have hν' : ∫⁻ x in univ, min ‖x‖ₑ 1 ∂T.levyMeasure < ∞ := by
    simpa only [ENNReal.ofReal_min, ENNReal.ofReal_one, ← Real.eNorm_eq_ofReal_abs,
      min_comm (1 : ℝ≥0∞), Measure.restrict_univ] using hν
  filter_upwards [hXN, hN.ae_forall_integrableOn_Ioc_prod_of_lintegral_lt_top .univ
    (f := fun x ↦ x) (by fun_prop) hν'] with ω hω h
  rwa [hω]

/-- The characteristic function of a Lévy process without its jumps of size at least `1 / (n + 1)`,
when all paths are càdlàg. -/
private lemma integral_cexp_sub_setIntegral_cutoff (hX : IsLevyProcess X P)
    (hc : ∀ ω, IsCadlag fun t ↦ X t ω) (hT : HasLevyTriplet (P.map (X 1)) T) (t : ℝ≥0) (u : ℝ)
    (n : ℕ) :
    ∫ ω, cexp (u * (X t ω -
        ∫ p in Ioc 0 t ×ˢ univ, cutoff n p.2 ∂levyJumpMeasure X ω : ℝ) * I) ∂P =
      cexp (t * (T.exponent u + ∫ x : ℝ,
        cexp (u * x * I) * (cexp ((-(u * cutoff n x) : ℝ) * I) - 1) ∂T.levyMeasure)) := by
  have hε : (0 : ℝ) < 1 / (n + 1) := by positivity
  have hG : Measurable fun x ↦ ((-(u * cutoff n x) : ℝ) : ℂ) * I := by
    have := measurable_cutoff n
    fun_prop
  have h0 (x : ℝ) (hx : |x| < 1 / (n + 1 : ℝ)) : ((-(u * cutoff n x) : ℝ) : ℂ) * I = 0 := by
    simp [cutoff_of_lt hx]
  have key := hX.integral_cexp_add_finsum_mem_jump hT u hG (fun x ↦ by simp) hε h0
    (zero_le : 0 ≤ t)
  rw [tsub_zero] at key
  rw [← key]
  refine integral_congr_ae ?_
  filter_upwards [hX.ae_eval_zero] with ω hω
  rw [← setIntegral_levyJumpMeasure_Ioc_prod (hc ω) hG.stronglyMeasurable
    (by filter_upwards [Metric.ball_mem_nhds 0 hε] with x hx using h0 x (by simpa using hx)),
    integral_mul_const, integral_complex_ofReal, integral_neg, integral_const_mul, hω]
  congr 1
  push_cast
  ring

/-- The characteristic function of a Lévy process without its jumps, when all paths are càdlàg. -/
private lemma integral_cexp_sub_setIntegral_levyJumpMeasure (hX : IsLevyProcess X P)
    (hc : ∀ ω, IsCadlag fun t ↦ X t ω) (hT : HasLevyTriplet (P.map (X 1)) T)
    (hν : ∫⁻ x, ENNReal.ofReal (min 1 |x|) ∂T.levyMeasure < ∞) (t : ℝ≥0) (u : ℝ) :
    ∫ ω, cexp (u * (X t ω - ∫ p in Ioc 0 t ×ˢ univ, p.2 ∂levyJumpMeasure X ω : ℝ) * I) ∂P =
      cexp (t * ((T.drift - ∫ x, Real.truncate 1 x ∂T.levyMeasure : ℝ) * u * I -
        (T.gaussVar : ℂ) * u ^ 2 / 2)) := by
  have := hX.isProbabilityMeasure
  have htr : Integrable (Real.truncate 1) T.levyMeasure :=
    ((lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (ae_of_all _ fun x ↦ le_min zero_le_one (abs_nonneg x))).1 hν.ne).mono'
      (Real.measurable_truncate 1).aestronglyMeasurable
      (ae_of_all _ fun x ↦ le_min (Real.abs_truncate_le zero_le_one x)
        (Real.abs_truncate_le_abs 1 x))
  refine tendsto_nhds_unique (tendsto_integral_of_dominated_convergence (fun _ ↦ 1) (fun n ↦ ?_)
    (integrable_const _) (fun n ↦ ae_of_all _ fun ω ↦ ?_) ?_) ((Tendsto.cexp
      ((tendsto_exponent_add_integral_cutoff htr u).const_mul (t : ℂ))).congr
        fun n ↦ (hX.integral_cexp_sub_setIntegral_cutoff hc hT t u n).symm)
  · have hXt := hX.measurable t
    have hJ := (((measurable_cutoff n).comp measurable_snd).stronglyMeasurable.setIntegral_measure
      (measurable_levyJumpMeasure hX.measurable hc)
      (measurableSet_Ioc.prod .univ : MeasurableSet (Ioc 0 t ×ˢ (univ : Set ℝ)))).measurable
    simp only [comp_def] at hJ
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · rw [← ofReal_mul, norm_exp_ofReal_mul_I]
  · filter_upwards [hX.ae_forall_integrableOn_levyJumpMeasure hT hν] with ω hω
    have hlim : Tendsto (fun n ↦ ∫ p in Ioc 0 t ×ˢ univ, cutoff n p.2 ∂levyJumpMeasure X ω) atTop
        (𝓝 (∫ p in Ioc 0 t ×ˢ univ, p.2 ∂levyJumpMeasure X ω)) :=
      tendsto_integral_of_dominated_convergence (fun p ↦ |p.2|)
        (fun n ↦ ((measurable_cutoff n).comp measurable_snd).aestronglyMeasurable) (hω t).abs
        (fun n ↦ ae_of_all _ fun p ↦ abs_cutoff_le n p.2) (ae_of_all _ fun p ↦ tendsto_cutoff p.2)
    exact (((continuous_ofReal.tendsto _).comp (hlim.const_sub (X t ω))).const_mul (u : ℂ)
      |>.mul_const I).cexp

/-- **Without its jumps, a Lévy process with summable jumps is Gaussian.** Let `X` be a Lévy
process with triplet `(b, σ², ν)` such that `∫ min(1, |x|) dν < ∞`, and let
`d = b - ∫ x 1_{|x| ≤ 1} dν`. Then `X t` minus the sum of the jumps of `X` up to time `t` has the
law `N(t d, t σ²)`. -/
theorem hasLaw_sub_setIntegral_levyJumpMeasure (hX : IsLevyProcess X P)
    (hT : HasLevyTriplet (P.map (X 1)) T)
    (hν : ∫⁻ x, ENNReal.ofReal (min 1 |x|) ∂T.levyMeasure < ∞) (t : ℝ≥0) :
    HasLaw (fun ω ↦ X t ω - ∫ p in Ioc 0 t ×ˢ univ, p.2 ∂levyJumpMeasure X ω)
      (gaussianReal (t * (T.drift - ∫ x, Real.truncate 1 x ∂T.levyMeasure)) (t * T.gaussVar))
      P := by
  -- Reduce to a process all of whose paths are càdlàg.
  obtain ⟨Y, -, hY, hXY⟩ := hX.exists_cadlag_ae_forall_eq
  have hYc (ω : Ω) : IsCadlag fun t ↦ Y ω t := (Y ω).isCadlag
  have hm : Measurable fun ω ↦
      Y ω t - ∫ p in Ioc 0 t ×ˢ univ, p.2 ∂levyJumpMeasure (fun t ω ↦ Y ω t) ω :=
    (hY.measurable t).sub (measurable_snd.stronglyMeasurable.setIntegral_measure
      (measurable_levyJumpMeasure hY.measurable hYc) (measurableSet_Ioc.prod .univ)).measurable
  have hlaw : HasLaw (fun ω ↦
      Y ω t - ∫ p in Ioc 0 t ×ˢ univ, p.2 ∂levyJumpMeasure (fun t ω ↦ Y ω t) ω)
      (gaussianReal (t * (T.drift - ∫ x, Real.truncate 1 x ∂T.levyMeasure)) (t * T.gaussVar))
      P := by
    have := hX.isProbabilityMeasure
    have := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 ‹IsProbabilityMeasure P›
    refine ⟨hm.aemeasurable, Measure.ext_of_charFun (funext fun u ↦ ?_)⟩
    rw [charFun_apply_real, integral_map hm.aemeasurable (by fun_prop),
      hY.integral_cexp_sub_setIntegral_levyJumpMeasure hYc
        (Measure.map_congr (hXY.mono fun ω hω ↦ hω 1) ▸ hT) hν, charFun_gaussianReal]
    push_cast
    ring_nf
  refine hlaw.congr ?_
  filter_upwards [hXY] with ω hω
  simp only [levyJumpMeasure_def, hω]

/-! ### Drift plus jumps -/

/-- **Drift plus jumps.** Let `X` be a Lévy process with triplet `(b, 0, ν)` such that
`∫ min(1, |x|) dν < ∞`. Then almost surely, for all `t`,
`X t = (b - ∫ x 1_{|x| ≤ 1} dν) t + ∫_{(0,t] × ℝ} r N(ds, dr)`, where `N` is the jump measure of
`X`: the process is a drift plus the sum of its jumps. By
`TauCeti.IsLevyProcess.ae_forall_integrableOn_levyJumpMeasure`, the sum is almost surely absolutely
convergent for all `t`. -/
theorem ae_forall_eq_drift_add_setIntegral_levyJumpMeasure (hX : IsLevyProcess X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) (hσ : T.gaussVar = 0)
    (hν : ∫⁻ x, ENNReal.ofReal (min 1 |x|) ∂T.levyMeasure < ∞) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω = (T.drift - ∫ x, Real.truncate 1 x ∂T.levyMeasure) * t +
      ∫ p in Ioc 0 t ×ˢ univ, p.2 ∂levyJumpMeasure X ω := by
  set d := T.drift - ∫ x, Real.truncate 1 x ∂T.levyMeasure
  let R : ℝ≥0 → Ω → ℝ := fun t ω ↦ d * t + ∫ p in Ioc 0 t ×ˢ univ, p.2 ∂levyJumpMeasure X ω
  -- At a fixed time, `X t` without its jumps has the law `N(t d, 0)`, a Dirac mass.
  have ht (t : ℝ≥0) : ∀ᵐ ω ∂P, X t ω = R t ω := by
    have hlaw := hX.hasLaw_sub_setIntegral_levyJumpMeasure hT hν t
    rw [hσ, mul_zero, gaussianReal_zero_var] at hlaw
    filter_upwards [hlaw.ae_eq_of_dirac] with ω hω
    rw [sub_eq_iff_eq_add.1 hω, mul_comm (t : ℝ)]
  -- Both sides are càdlàg, so they agree at all times at once.
  have hR : ∀ᵐ ω ∂P, IsCadlag (R · ω) := by
    filter_upwards [hX.ae_forall_integrableOn_levyJumpMeasure hT hν] with ω hω
    exact (continuous_const.mul NNReal.continuous_coe).isCadlag.add
      (isCadlag_setIntegral_Ioc_prod .univ hω)
  have h : (fun ω ↦ Cadlag.ofFun (X · ω)) =ᵐ[P] fun ω ↦ Cadlag.ofFun (R · ω) :=
    dense_univ.cadlag_ae_eq fun t _ ↦ by
      filter_upwards [ht t, hX.ae_isCadlag, hR] with ω hω hXω hRω
      simpa only [Cadlag.coe_ofFun hXω, Cadlag.coe_ofFun hRω] using hω
  filter_upwards [h, hX.ae_isCadlag, hR] with ω hω hXω hRω t
  simpa only [Cadlag.coe_ofFun hXω, Cadlag.coe_ofFun hRω] using DFunLike.congr_fun hω t

/-! ### Compound Poisson processes -/

/-- **Finitely many jumps.** If almost surely a Lévy process has finitely many jumps up to time `1`,
its Lévy measure is finite. -/
theorem levyMeasure_univ_lt_top_of_ae_levyJumpMeasure_lt_top (hX : IsLevyProcess X P)
    (hT : HasLevyTriplet (P.map (X 1)) T)
    (h : ∀ᵐ ω ∂P, levyJumpMeasure X ω (Iic 1 ×ˢ univ) < ∞) : T.levyMeasure univ < ∞ := by
  have := hX.isProbabilityMeasure
  obtain ⟨N, hN, hXN⟩ := hX.exists_isPoissonRandomMeasure_ae_eq_levyJumpMeasure hT
  by_contra! hinf
  have htop := hN.ae_eq_top (A := Iic 1 ×ˢ univ) (measurableSet_Iic.prod .univ)
    (by simp [Measure.prod_prod, top_le_iff.1 hinf])
  obtain ⟨ω, hω, hXω, htopω⟩ := (h.and (hXN.and htop)).exists
  exact hω.ne (hXω ▸ htopω)

/-- **Compound Poisson processes.** Let `X` be a Lévy process with triplet `(b, σ², ν)`. Almost
surely `X` has finitely many jumps on every `[0, t]` and is the sum of its jumps, if and only if
`σ² = 0`, `ν` is finite and `b = ∫ x 1_{|x| ≤ 1} dν`. -/
theorem ae_forall_eq_setIntegral_levyJumpMeasure_iff (hX : IsLevyProcess X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) :
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, levyJumpMeasure X ω (Iic t ×ˢ univ) < ∞ ∧
        X t ω = ∫ p in Ioc 0 t ×ˢ univ, p.2 ∂levyJumpMeasure X ω) ↔
      T.gaussVar = 0 ∧ T.levyMeasure univ < ∞ ∧
        T.drift = ∫ x, Real.truncate 1 x ∂T.levyMeasure := by
  have := hX.isProbabilityMeasure
  have hmin (h : T.levyMeasure univ < ∞) : ∫⁻ x, ENNReal.ofReal (min 1 |x|) ∂T.levyMeasure < ∞ :=
    (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (min_le_left 1 |x|)).trans_lt
      (by simpa using h)
  refine ⟨fun h ↦ ?_, fun ⟨hσ, hfin, hb⟩ ↦ ?_⟩
  · have hfin := hX.levyMeasure_univ_lt_top_of_ae_levyJumpMeasure_lt_top hT
      (h.mono fun ω hω ↦ (hω 1).1)
    -- At time `1`, the process without its jumps vanishes and has the law `N(d, σ²)`.
    have hlaw := hX.hasLaw_sub_setIntegral_levyJumpMeasure hT (hmin hfin) 1
    have h0 : (fun ω ↦ X 1 ω - ∫ p in Ioc 0 1 ×ˢ univ, p.2 ∂levyJumpMeasure X ω) =ᵐ[P]
        0 := h.mono fun ω hω ↦ sub_eq_zero.2 (hω 1).2
    have hvar := hlaw.variance_eq
    have hmean := hlaw.integral_eq
    rw [variance_congr h0] at hvar
    rw [integral_congr_ae h0] at hmean
    simp only [variance_zero, NNReal.coe_one, one_mul, variance_id_gaussianReal, Pi.zero_apply,
      integral_zero, integral_id_gaussianReal] at hvar hmean
    exact ⟨NNReal.coe_eq_zero.1 hvar.symm, hfin, by linarith⟩
  · obtain ⟨N, hN, hXN⟩ := hX.exists_isPoissonRandomMeasure_ae_eq_levyJumpMeasure hT
    filter_upwards [hX.ae_forall_eq_drift_add_setIntegral_levyJumpMeasure hT hσ (hmin hfin), hXN,
      hN.ae_forall_integrableOn_Ioc_prod (f := fun _ ↦ (1 : ℝ)) aestronglyMeasurable_const .univ
        hfin] with ω hω hXω hNω t
    refine ⟨?_, by simpa [hb] using hω t⟩
    have h := measure_Iic_prod_eq_measure_Ioc_prod_sdiff (N := ∅)
      (levyJumpMeasure_singleton_zero_prod_univ X ω) (by simp) t univ
    rw [h, sdiff_empty, hXω]
    simpa using (integrableOn_const_iff (by simp)).1 (hNω t)

end IsLevyProcess

end TauCeti
