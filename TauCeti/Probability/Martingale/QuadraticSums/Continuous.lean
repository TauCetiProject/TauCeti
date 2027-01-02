/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.Predictable
public import TauCeti.Order.LeftStep
public import TauCeti.Probability.Process.TendstoUcp
import TauCeti.Analysis.InnerProductSpace.LinearMap
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.Truncation
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Martingale.ContinuousLimit
import TauCeti.Probability.Martingale.QuadraticSums
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.QuadraticVariation
import TauCeti.Probability.Process.SimpleProcess.LeftStep
import TauCeti.Probability.Process.SimpleProcess.Martingale
import TauCeti.Topology.Order.LeftStep.Basic

/-!
# Squared increments of a bounded continuous martingale

Let `Z` be a bounded martingale on the time index `ℝ≥0`, with values in a real Hilbert space and
with almost surely continuous paths. This file proves that the sums of the squared increments of `Z`
along finer and finer finite sets of times converge, uniformly on compacts in probability, to a
predictable process `A` with almost surely continuous nondecreasing paths, and that
`‖Z‖² - ‖Z 0‖² - A` is a martingale. The filtration is arbitrary. Continuous local martingales are
treated in `TauCeti.Probability.Martingale.Local.QuadraticVariation`, by localization.

## Main statements

* `MeasureTheory.Martingale.exists_tendstoUcp_sum_norm_sub_leftStep_sq`: the convergence of the sums
  of squared increments, uniformly on compacts in probability and in `L²` at each time, and the
  properties of the limit.

## Proof

The sum of squared increments along a finite set `D` is `‖Z t‖² - ‖Z 0‖²` minus twice the Riemann
sum `∑ d, ⟪Z d⁻, Z d - Z d⁻⟫`, where `d⁻ = D.leftStep d` is the point before `d`. This Riemann sum
is the elementary integral of a simple process, hence a continuous martingale, and it is enough to
show that it is Cauchy in `L²` at each time.

The difference `v` of two such simple processes is a simple process, and `v d` is the difference of
the values of `Z` at the two left steps. The difference of the Riemann sums is the integral of `v`,
hence `∑ d ∈ E, ⟪v d, Z d - Z d⁻⟫` for the set `E` of the endpoints of `v`. The terms are
orthogonal, so the second moment is at most the expectation of
`(sup ‖v d‖²) * ∑ d ∈ E, ‖Z d - Z d⁻‖²`. The second factor is bounded in `L²` independently of `E`,
and the first one tends to zero in `L²` by uniform continuity of the paths on compact intervals and
dominated convergence.

## References

* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, third edition, Springer, 1999,
  Chapter IV, Theorem 1.3.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace TauCeti.SimpleProcess

namespace TauCeti

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Z : ℝ≥0 → Ω → H} {C : ℝ}

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- The largest difference of the values of a continuous process at the left steps along two
finite sets tends to zero in `L⁴` as both become finer. -/
private theorem tendsto_integral_sup_sub_leftStep {D : ℕ → Finset ℝ≥0}
    (hD : ∀ t, ∀ a < t, ∀ᶠ n in atTop, a ≤ (D n).leftStep t) (hZ : ∀ t, StronglyMeasurable (Z t))
    (hc : ∀ᵐ ω ∂P, Continuous (Z · ω)) (hC : ∀ t ω, ‖Z t ω‖ ≤ C) (t : ℝ≥0)
    {E : ℕ × ℕ → Finset ℝ≥0} (hE : ∀ p, ∀ d ∈ E p, d ≤ t) :
    ∃ g : ℕ × ℕ → Ω → ℝ, (∀ p, Measurable (g p)) ∧ (∀ p ω, |g p ω| ≤ 2 * C) ∧
      (∀ p, ∀ d ∈ E p, ∀ ω, ‖Z ((D p.1).leftStep d) ω - Z ((D p.2).leftStep d) ω‖ ≤ g p ω) ∧
      Tendsto (fun p ↦ ∫ ω, (g p ω ^ 2) ^ 2 ∂P) atTop (𝓝 0) := by
  let w (p : ℕ × ℕ) (d : ℝ≥0) (ω : Ω) : ℝ≥0 :=
    ‖Z ((D p.1).leftStep d) ω - Z ((D p.2).leftStep d) ω‖₊
  let g (p : ℕ × ℕ) (ω : Ω) : ℝ := ((E p).sup (w p) ω : ℝ≥0)
  have hgm (p) : Measurable (g p) :=
    (Finset.sup_induction (p := Measurable) measurable_const (fun _ h _ h' ↦ h.sup h')
      fun d _ ↦ ((hZ _).sub (hZ _)).nnNorm.measurable).coe_nnreal_real
  have hg_le (p : ℕ × ℕ) (ω : Ω) {K : ℝ} (hK : 0 ≤ K) (h : ∀ d ∈ E p, (w p d ω : ℝ) ≤ K) :
      g p ω ≤ K := by
    lift K to ℝ≥0 using hK
    simp only [g, Finset.sup_apply]
    exact_mod_cast Finset.sup_le fun d hd ↦ NNReal.coe_le_coe.1 (h d hd)
  have hg0 (p ω) : 0 ≤ g p ω := NNReal.coe_nonneg _
  have hgC (p ω) : |g p ω| ≤ 2 * C := by
    rw [abs_of_nonneg (hg0 p ω)]
    exact hg_le p ω (by linarith [(norm_nonneg _).trans (hC 0 ω)]) fun d _ ↦
      (norm_sub_le _ _).trans (by linarith [hC ((D p.1).leftStep d) ω, hC ((D p.2).leftStep d) ω])
  refine ⟨g, hgm, hgC, fun p d hd ω ↦ ?_, ?_⟩
  · simp only [g, Finset.sup_apply]
    exact NNReal.coe_le_coe.2 (Finset.le_sup (f := fun d ↦ w p d ω) hd)
  rw [← integral_zero Ω ℝ (μ := P)]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ((2 * C) ^ 2) ^ 2)
    (.of_forall fun p ↦ (((hgm p).pow_const 2).pow_const 2).aestronglyMeasurable)
    (.of_forall fun p ↦ ae_of_all _ fun ω ↦ ?_) (integrable_const _) ?_
  · rw [Real.norm_of_nonneg (by positivity), ← sq_abs (g p ω)]
    gcongr
    exact hgC p ω
  filter_upwards [hc] with ω hω
  suffices h : Tendsto (g · ω) atTop (𝓝 0) by simpa using (h.pow 2).pow 2
  refine tendsto_order.2 ⟨fun a ha ↦ .of_forall fun p ↦ ha.trans_le (hg0 p ω), fun a ha ↦ ?_⟩
  have h := Metric.tendstoUniformlyOn_iff.1 (hω.tendstoUniformlyOn_comp_leftStep hD t) (a / 3)
    (by positivity)
  rw [← prod_atTop_atTop_eq]
  filter_upwards [h.prod_mk h] with p hp
  refine (hg_le p ω (by positivity) fun d hd ↦ ?_).trans_lt (by linarith : 2 * (a / 3) < a)
  have h₁ := hp.1 d (hE p d hd)
  have h₂ := hp.2 d (hE p d hd)
  simp only [w, coe_nnNorm, ← dist_eq_norm]
  rw [dist_comm] at h₁
  linarith [dist_triangle (Z ((D p.1).leftStep d) ω) (Z d ω) (Z ((D p.2).leftStep d) ω)]

/-- The Riemann sums of `∫ ⟪Z, dZ⟫` along finer and finer finite sets of times, as elementary
integrals of simple processes, are Cauchy in `L²` at each time. -/
private theorem tendsto_integral_sq_integral_sub {D : ℕ → Finset ℝ≥0}
    (hD : ∀ t, ∀ a < t, ∀ᶠ n in atTop, a ≤ (D n).leftStep t) (hZ : Martingale Z ℱ P)
    (hc : ∀ᵐ ω ∂P, Continuous (Z · ω)) (hC : ∀ t ω, ‖Z t ω‖ ≤ C) {V : ℕ → SimpleProcess H ℱ}
    (hV : ∀ n : ℕ, ∀ t ≤ (n : ℝ≥0), V n t = Z ((D n).leftStep t)) (t : ℝ≥0) :
    Tendsto (fun p : ℕ × ℕ ↦ ∫ ω, ((V p.1 ●[innerSL ℝ] Z) t ω - (V p.2 ●[innerSL ℝ] Z) t ω) ^ 2 ∂P)
      atTop (𝓝 0) := by
  -- The difference of two Riemann sums is the integral of `U p`, a sum over its endpoints.
  let U (p : ℕ × ℕ) : SimpleProcess H ℱ := V p.1 - V p.2
  let E (p : ℕ × ℕ) : Finset ℝ≥0 := insert t ((U p).endpoints.filter (· < t))
  have hEt (p) : ∀ d ∈ E p, d ≤ t := by grind
  obtain ⟨g, hgm, hgC, hwg, hg⟩ := tendsto_integral_sup_sub_leftStep hD
    (fun t ↦ (hZ.stronglyMeasurable t).mono (ℱ.le t)) hc hC t hEt
  have hb : ∀ᵐ ω ∂P, ‖Z t ω - Z ⊥ ω‖ ≤ 2 * C :=
    ae_of_all _ fun ω ↦ (norm_sub_le _ _).trans (by linarith [hC t ω, hC ⊥ ω])
  have hQ (p) : MemLp (fun ω ↦ ∑ d ∈ E p, ‖Z d ω - Z ((U p).endpoints.leftStep d) ω‖ ^ 2) 2 P :=
    (hZ.memLp_sum_norm_sub_leftStep_sq (U p).endpoints (p := ∞) le_top (memLp_top_of_bound
      ((hZ.integrable t).sub (hZ.integrable ⊥)).aestronglyMeasurable _ hb)).mono_exponent le_top
  have hg2 (p) : MemLp (fun ω ↦ g p ω ^ 2) 2 P := by
    refine .of_bound ((hgm p).pow_const 2).aestronglyMeasurable ((2 * C) ^ 2)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hgC p ω) 2
  have hlim := tendsto_integral_mul_of_integral_sq_le (.of_forall hg2)
    (.of_forall hQ) hg
    (.of_forall fun p ↦ hZ.integral_sq_sum_norm_sub_leftStep_sq_le (U p).endpoints hb)
  refine squeeze_zero' (.of_forall fun p ↦ integral_nonneg fun ω ↦ sq_nonneg _) ?_
    (by simpa only [mul_zero] using hlim.const_mul (‖innerSL ℝ (E := H)‖ ^ 2))
  have hev : ∀ᶠ n : ℕ in atTop, t ≤ n := tendsto_natCast_atTop_atTop.eventually_ge_atTop t
  rw [← prod_atTop_atTop_eq]
  filter_upwards [hev.prod_mk hev] with p hp
  refine (integral_congr_ae (ae_of_all _ fun ω ↦ ?_)).trans_le <|
    hZ.integral_norm_sq_sum_bilin_sub_le_integral_sq_mul_sum (innerSL ℝ) (I := E p)
      (s := (U p).endpoints.leftStep) (t := id) (v := U p) (fun d _ ↦ Finset.leftStep_le _ d)
      (fun d hd d' hd' hne ↦ hne.lt_or_gt.imp (fun h ↦ Finset.le_leftStep (by grind) h)
        fun h ↦ Finset.le_leftStep (by grind) h)
      (fun d _ ↦ ((U p).stronglyMeasurable_apply_of_notMem_Ioo fun e he h ↦
        (Finset.le_leftStep he h.2).not_gt h.1).aestronglyMeasurable)
      (fun d hd ↦ ae_of_all _ fun ω ↦ ?_)
      ((hg2 p).integrable_mul (hQ p))
  · have h := (U p).integral_apply_eq_sum_leftStep (B := innerSL ℝ) (t := t)
      (fun _ he _ _ ↦ he) Z ω
    rw [SimpleProcess.integral_sub_left, Pi.sub_apply, Pi.sub_apply] at h
    rw [h, Real.norm_eq_abs, sq_abs]
    rfl
  · have hdt := hEt p d hd
    simpa only [U, SimpleProcess.coe_sub, Pi.sub_apply, hV _ d (hdt.trans hp.1),
      hV _ d (hdt.trans hp.2)] using hwg p d hd ω

/-- For a martingale `Z` bounded everywhere, with almost surely continuous paths, the sums of
squared increments converge to `‖Z‖² - ‖Z 0‖² - 2 N` for a predictable martingale `N` with almost
surely continuous paths, uniformly on compacts in probability and in `L²` at each time. -/
private theorem exists_tendstoUcp_of_forall_norm_le {D : ℕ → Finset ℝ≥0}
    (hD : ∀ t, ∀ a < t, ∀ᶠ n in atTop, a ≤ (D n).leftStep t) (hZ : Martingale Z ℱ P)
    (hc : ∀ᵐ ω ∂P, Continuous (Z · ω)) (hC : ∀ t ω, ‖Z t ω‖ ≤ C) :
    ∃ N : ℝ≥0 → Ω → ℝ, Martingale N ℱ P ∧ IsStronglyPredictable ℱ N ∧
      (∀ᵐ ω ∂P, Continuous (N · ω)) ∧
      TendstoUcp P (fun n t ω ↦ ∑ d ∈ insert t ((D n).filter (· < t)),
          ‖Z d ω - Z ((D n).leftStep d) ω‖ ^ 2)
        (fun t ω ↦ ‖Z t ω‖ ^ 2 - ‖Z 0 ω‖ ^ 2 - 2 * N t ω) ∧
      ∀ t, Tendsto (fun n ↦ eLpNorm (fun ω ↦ ∑ d ∈ insert t ((D n).filter (· < t)),
          ‖Z d ω - Z ((D n).leftStep d) ω‖ ^ 2 - (‖Z t ω‖ ^ 2 - ‖Z 0 ω‖ ^ 2 - 2 * N t ω)) 2 P)
        atTop (𝓝 0) := by
  choose V hV _ hVI using fun n : ℕ ↦ SimpleProcess.exists_eq_comp_leftStep (F := H) (G := ℝ)
    (D := D n) (fun s _ ↦ hZ.stronglyMeasurable s) (fun s _ ↦ hC s) (n : ℝ≥0)
  have hmem (n : ℕ) (t : ℝ≥0) : MemLp ((V n ●[innerSL ℝ] Z) t) 2 P :=
    (V n).memLp_integral_apply fun s _ ↦
      .of_bound (hZ.integrable s).aestronglyMeasurable C (ae_of_all _ (hC s))
  have hcau (t : ℝ≥0) : CauchySeq fun n ↦ (hmem n t).toLp ((V n ●[innerSL ℝ] Z) t) := by
    refine cauchySeq_iff_tendsto_dist_atTop_0.2 ?_
    have h := (tendsto_integral_sq_integral_sub hD hZ hc hC hV t).sqrt
    rw [Real.sqrt_zero] at h
    refine h.congr fun p ↦ ?_
    rw [Lp.dist_edist, Lp.edist_toLp_toLp,
      ((hmem p.1 t).sub (hmem p.2 t)).eLpNorm_two_eq_ofReal_sqrt_integral,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
    simp only [Pi.sub_apply, Real.norm_eq_abs, sq_abs]
  obtain ⟨N, hN, hNp, hNL, hlim, _, -, hNc⟩ :=
    MeasureTheory.exists_continuous_martingale_of_cauchySeq_Lp
    (fun n ↦ (V n).martingale_integral hZ) (fun n ↦ hc.mono fun ω hω ↦ (V n).continuous_integral hω)
    hmem hcau
  have hsum {n : ℕ} {t : ℝ≥0} (ht : t ≤ n) (ω : Ω) :
      ∑ d ∈ insert t ((D n).filter (· < t)), ‖Z d ω - Z ((D n).leftStep d) ω‖ ^ 2 =
        ‖Z t ω‖ ^ 2 - ‖Z 0 ω‖ ^ 2 - 2 * (V n ●[innerSL ℝ] Z) t ω := by
    simpa only [hVI n (innerSL ℝ) Z t ht, innerSL_real_apply_apply, RCLike.re_to_real, bot_eq_zero]
      using (D n).sum_norm_sub_leftStep_sq (𝕜 := ℝ) (Z · ω) t
  refine ⟨N, hN, hNp, hNc.mono fun _ h ↦ h.1, tendstoUcp_iff.2 fun T ε hε ↦ ?_, fun t ↦ ?_⟩
  · have h2 := tendstoUcp_iff.1 ((tendstoUcp_const (P := P) fun t ω ↦
      ‖Z t ω‖ ^ 2 - ‖Z 0 ω‖ ^ 2).sub (hlim.const_smul (2 : ℝ))) T ε hε
    refine h2.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop T] with n hn
    congr! 7 with ω t ht
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hsum (ht.trans hn)]
  · have h2 := ENNReal.Tendsto.const_mul (a := ‖(-2 : ℝ)‖ₑ) (hNL t).2 (.inr (by simp))
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop t] with n hn
    rw [← eLpNorm_const_smul]
    refine congrArg (eLpNorm · 2 P) (funext fun ω ↦ ?_)
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hsum hn]
    ring

/-- **The quadratic variation of a bounded continuous martingale.** Let `Z` be a martingale with
values in a real Hilbert space, with almost surely continuous paths and almost surely bounded by a
constant. Along finite sets which are eventually fine, the sums of the squared increments of `Z`
converge, uniformly on compacts in probability, to a predictable process `A` with almost surely
continuous nondecreasing paths, `A 0 = 0`, and `‖Z‖² - ‖Z 0‖² - A` is a martingale. At each fixed
time the convergence also holds in `L²`. The filtration need not be complete or right-continuous. -/
theorem _root_.MeasureTheory.Martingale.exists_tendstoUcp_sum_norm_sub_leftStep_sq
    (hZ : Martingale Z ℱ P) (hc : ∀ᵐ ω ∂P, Continuous (Z · ω))
    (hC : ∀ᵐ ω ∂P, ∀ t, ‖Z t ω‖ ≤ C) {D : ℕ → Finset ℝ≥0}
    (hD : ∀ t, ∀ a < t, ∀ᶠ n in atTop, a ≤ (D n).leftStep t) :
    ∃ A : ℝ≥0 → Ω → ℝ, IsStronglyPredictable ℱ A ∧
      (∀ᵐ ω ∂P, Continuous (A · ω) ∧ Monotone (A · ω) ∧ A 0 ω = 0) ∧
      Martingale (fun t ω ↦ ‖Z t ω‖ ^ 2 - ‖Z 0 ω‖ ^ 2 - A t ω) ℱ P ∧
      TendstoUcp P (fun n t ω ↦ ∑ d ∈ insert t ((D n).filter (· < t)),
        ‖Z d ω - Z ((D n).leftStep d) ω‖ ^ 2) A ∧
      ∀ t, Tendsto (fun n ↦ eLpNorm (fun ω ↦ ∑ d ∈ insert t ((D n).filter (· < t)),
        ‖Z d ω - Z ((D n).leftStep d) ω‖ ^ 2 - A t ω) 2 P) atTop (𝓝 0) := by
  obtain ⟨Y, hYp, -, hYZ⟩ :=
    hZ.stronglyAdapted.exists_isStronglyPredictable_indist_of_ae_continuous hc
  -- A predictable version of `Z` which is bounded everywhere.
  let W : ℝ≥0 → Ω → H := fun t ω ↦ if ‖Y t ω‖ ≤ |C| then Y t ω else 0
  have hWp : IsStronglyPredictable ℱ W := StronglyMeasurable.ite_norm_le hYp |C|
  have hWZ : W ≡ᵐ[P] Z := by
    filter_upwards [hYZ, hC] with ω h hω t
    rw [← h t]
    exact ite_eq_left (by simpa only [h t] using (hω t).trans (le_abs_self C))
  have hWa := hWp.isStronglyProgressive.stronglyAdapted
  have hWm : Martingale W ℱ P := hZ.congr hWa fun t ↦ (hWZ.ae_eq_eval t).symm
  have hWc : ∀ᵐ ω ∂P, Continuous (W · ω) := by
    filter_upwards [hWZ, hc] with ω h hω
    simpa only [h] using hω
  obtain ⟨N, hN, hNp, hNc, hlim, hL2⟩ := exists_tendstoUcp_of_forall_norm_le hD hWm hWc
    (C := |C|) fun t ω ↦ by
      simpa only [Set.indicator_apply, Set.mem_ofPred_eq] using
        norm_indicator_setOf_norm_le_le (Y t) (abs_nonneg C) ω
  have hAp : IsStronglyPredictable ℱ fun t ω ↦ ‖W t ω‖ ^ 2 - ‖W 0 ω‖ ^ 2 - 2 * N t ω :=
    ((hWp.norm.pow 2).sub ((isStronglyPredictable_const_bot
      (bot_eq_zero (α := ℝ≥0) ▸ hWa ⊥)).norm.pow 2)).sub (hNp.const_mul 2)
  refine ⟨_, hAp, ?_, ?_, ?_, fun t ↦ (hL2 t).congr fun n ↦ eLpNorm_congr_ae ?_⟩
  · filter_upwards [hWc, hNc, hlim.ae_apply_bot_of_sum_norm_sub_leftStep_sq,
      hlim.ae_monotone_of_sum_norm_sub_leftStep_sq (hWc.mono fun ω h t ↦
        (h.tendstoUniformlyOn_comp_leftStep hD t).tendsto_at Set.self_mem_Iic)] with ω h₁ h₂ h₃ h₄
    exact ⟨by fun_prop, h₄, h₃⟩
  · refine (hN.smul (2 : ℝ)).congr (fun t ↦ ((hZ.stronglyMeasurable t).norm.pow 2).sub
      (((hZ.stronglyMeasurable 0).mono (ℱ.mono zero_le)).norm.pow 2) |>.sub
        (hAp.isStronglyProgressive.stronglyAdapted t)) fun t ↦ ?_
    filter_upwards [hWZ] with ω h
    simp only [Pi.smul_apply, smul_eq_mul, h]
    ring
  · refine hlim.congr fun n ↦ hWZ.mono fun ω h t ↦ ?_
    simp only [h]
  · filter_upwards [hWZ] with ω h
    simp only [h]

end TauCeti
