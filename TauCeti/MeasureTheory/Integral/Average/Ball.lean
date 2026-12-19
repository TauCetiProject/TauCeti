/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Topology.Instances.EReal.Lemmas
public import TauCeti.Topology.Semicontinuity.Basic
import Mathlib.Topology.TietzeExtension
import TauCeti.MeasureTheory.Function.Lp.BallAverage
import TauCeti.MeasureTheory.Integral.IntegrableOn
import TauCeti.Topology.Instances.EReal.Affine
import TauCeti.Topology.Semicontinuity.Approximation

/-!
# Ball means by continuous minorants

For lower semicontinuous functions which may take the value `⊤`, the supremum of averages of
continuous minorants gives a ball mean without requiring integrability or assigning a finite
value to a divergent integral. Minorants are tested on the closed ball and averaged on the
open ball. For continuous real data the result agrees with the usual average. We use
`TauCeti.ballAverage_comp_add` to transport these averages under translation.

On a compact closed ball one can use strict minorants. This allows a single member of a
directed family to dominate a test function throughout the ball, and allows translation of
tests to nearby centres for Haar measure. These facts are used to pass mean inequalities to
upper and lower envelopes.

Among functions that are lower semicontinuous and never `⊥` on the closed ball, the mean depends
only on the almost-everywhere class on the open ball (`TauCeti.ballMean_congr_ae`), and any
function lying almost everywhere below such a `t` has mean at most that of `t`
(`TauCeti.ballMean_mono_ae`), although minorants are tested at every point of the closed ball.
The key step is that a continuous function lying below such a `t` almost everywhere has its
average below the mean of `t` (`ContinuousMap.setAverage_le_ballMean_of_ae_le`); its proof
approximates `min φ t` from below by continuous functions (`TauCeti.lscApproxAux`) and uses
monotone convergence.
-/

public section

namespace TauCeti

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

section Metric

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] {μ : Measure E}
  {s t : E → EReal} {x : E} {r : ℝ} {a : EReal}

/-- The supremum of open-ball averages of continuous real minorants on the closed ball.
The supremum is `⊥` if there are no such minorants. -/
noncomputable def ballMean (s : E → EReal) (x : E) (r : ℝ) (μ : Measure E := by volume_tac) :
    EReal :=
  ⨆ (φ : C(E, ℝ)) (_ : ∀ y ∈ closedBall x r, (φ y : EReal) ≤ s y),
    ((⨍ y in ball x r, φ y ∂μ : ℝ) : EReal)

/-- The defining supremum of the ball mean. -/
theorem ballMean_def (s : E → EReal) (x : E) (r : ℝ) (μ : Measure E) :
    ballMean s x r μ = ⨆ (φ : C(E, ℝ)) (_ : ∀ y ∈ closedBall x r, (φ y : EReal) ≤ s y),
      ((⨍ y in ball x r, φ y ∂μ : ℝ) : EReal) := (rfl)

/-- Every continuous minorant contributes a lower bound for the mean. -/
theorem _root_.ContinuousMap.setAverage_le_ballMean (φ : C(E, ℝ))
    (hφ : ∀ y ∈ closedBall x r, (φ y : EReal) ≤ s y) :
    ((⨍ y in ball x r, φ y ∂μ : ℝ) : EReal) ≤ ballMean s x r μ := by
  rw [ballMean_def]
  exact le_iSup₂ (f := fun (ψ : C(E, ℝ)) _ ↦ ((⨍ y in ball x r, ψ y ∂μ : ℝ) : EReal)) φ hφ

/-- To bound the mean from above it suffices to bound every test average. -/
theorem ballMean_le (h : ∀ φ : C(E, ℝ), (∀ y ∈ closedBall x r, (φ y : EReal) ≤ s y) →
    ((⨍ y in ball x r, φ y ∂μ : ℝ) : EReal) ≤ a) : ballMean s x r μ ≤ a := by
  rw [ballMean_def]
  exact iSup₂_le h

/-- Comparing functions on the closed ball suffices to compare their ball means. -/
theorem ballMean_mono (h : ∀ y ∈ closedBall x r, s y ≤ t y) :
    ballMean s x r μ ≤ ballMean t x r μ :=
  ballMean_le fun φ hφ ↦ φ.setAverage_le_ballMean fun y hy ↦ (hφ y hy).trans (h y hy)

/-- A constant lower bound on the closed ball bounds the mean from below. -/
theorem le_ballMean_of_forall_le {c : ℝ} (h₀ : μ (ball x r) ≠ 0) (hfin : μ (ball x r) ≠ ⊤)
    (hc : ∀ y ∈ closedBall x r, (c : EReal) ≤ s y) : (c : EReal) ≤ ballMean s x r μ := by
  simpa only [ContinuousMap.const_apply, setAverage_const h₀ hfin] using
    (ContinuousMap.const E c).setAverage_le_ballMean (μ := μ) hc

variable [OpensMeasurableSpace E] [ProperSpace E] [IsFiniteMeasureOnCompacts μ]

/-- For a real function continuous on the closed ball the ball mean is its usual average. -/
theorem _root_.ContinuousOn.ballMean_coe_eq_setAverage {f : E → ℝ}
    (hf : ContinuousOn f (closedBall x r)) :
    ballMean (fun y ↦ (f y : EReal)) x r μ = ((⨍ y in ball x r, f y ∂μ : ℝ) : EReal) := by
  refine le_antisymm (ballMean_le fun φ hφ ↦ EReal.coe_le_coe_iff.2 ?_) ?_
  · exact average_mono_ae φ.continuous.continuousOn.integrableOn_ball hf.integrableOn_ball
      ((ae_restrict_mem measurableSet_ball).mono fun y hy ↦
        EReal.coe_le_coe_iff.1 (hφ y (ball_subset_closedBall hy)))
  · obtain ⟨φ, heq⟩ := ContinuousMap.exists_restrict_eq isClosed_closedBall
      ⟨_, continuousOn_iff_continuous_domRestrict.mp hf⟩
    have hφ : EqOn φ f (closedBall x r) := fun y hy ↦ DFunLike.congr_fun heq ⟨y, hy⟩
    rw [setAverage_congr_fun measurableSet_ball
      (ae_of_all μ fun y hy ↦ (hφ (ball_subset_closedBall hy)).symm)]
    exact φ.setAverage_le_ballMean fun y hy ↦ (congrArg Real.toEReal (hφ hy)).le

/-- A real function integrable on the open ball and lying above `s` almost everywhere there
bounds the ball mean of `s` by its usual average. The function `s` may take the value `⊤` on a
null set, such as the pole of a kernel. -/
theorem ballMean_le_coe_setAverage_of_ae_le {g : E → ℝ} (hg : IntegrableOn g (ball x r) μ)
    (h : ∀ᵐ y ∂μ.restrict (ball x r), s y ≤ g y) :
    ballMean s x r μ ≤ ((⨍ y in ball x r, g y ∂μ : ℝ) : EReal) :=
  ballMean_le fun φ hφ ↦ EReal.coe_le_coe_iff.2 <|
    average_mono_ae φ.continuous.continuousOn.integrableOn_ball hg <| by
      filter_upwards [h, ae_restrict_mem measurableSet_ball] with y hy hyB
      exact EReal.coe_le_coe_iff.1 ((hφ y (ball_subset_closedBall hyB)).trans hy)

/-- Subtracting continuous real data translates the extended mean by the ordinary average.
This applies even when the extended mean is infinite. -/
theorem _root_.ContinuousOn.ballMean_sub_coe {f : E → ℝ} (hf : ContinuousOn f (closedBall x r)) :
    ballMean (fun y ↦ s y - f y) x r μ =
      ballMean s x r μ - ((⨍ y in ball x r, f y ∂μ : ℝ) : EReal) := by
  have hi : IntegrableOn f (ball x r) μ := hf.integrableOn_ball
  refine le_antisymm (ballMean_le fun φ hφ ↦ ?_) ?_
  · rw [EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)),
      ← EReal.coe_add, ← setAverage_add φ.continuous.continuousOn.integrableOn_ball hi,
      ← (φ.continuous.continuousOn.add hf).ballMean_coe_eq_setAverage]
    refine ballMean_mono fun y hy ↦ ?_
    rw [Pi.add_apply, EReal.coe_add]
    exact EReal.add_le_of_le_sub (hφ y hy)
  · apply EReal.sub_le_of_le_add
    refine ballMean_le fun φ hφ ↦ ?_
    rw [← EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)),
      ← EReal.coe_sub, ← setAverage_sub φ.continuous.continuousOn.integrableOn_ball hi,
      ← (φ.continuous.continuousOn.sub hf).ballMean_coe_eq_setAverage]
    refine ballMean_mono fun y hy ↦ ?_
    rw [Pi.sub_apply, EReal.coe_sub]
    exact EReal.sub_le_sub (hφ y hy) le_rfl

omit [ProperSpace E] [IsFiniteMeasureOnCompacts μ] in
/-- If a function is lower semicontinuous on an open ball of finite measure and bounded below
by a real constant on the closed ball, its mean strictly exceeds the constant whenever the
function does so anywhere in the open ball. -/
theorem lt_ballMean_of_exists_lt [μ.IsOpenPosMeasure] {c : ℝ}
    (hfin : μ (ball x r) ≠ ⊤) (hs : LowerSemicontinuousOn s (ball x r))
    (hle : ∀ y ∈ closedBall x r, (c : EReal) ≤ s y)
    (hlt : ∃ y ∈ ball x r, (c : EReal) < s y) : (c : EReal) < ballMean s x r μ := by
  obtain ⟨y, hy, hyc⟩ := hlt
  obtain ⟨b, hcb, hb⟩ := EReal.exists_between_coe_real hyc
  have hev := hs y hy b hb
  rw [nhdsWithin_eq_nhds.2 (isOpen_ball.mem_nhds hy)] at hev
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 hev
  -- Raise the constant by a tent supported where the function exceeds b.
  let g : E → ℝ := fun z ↦ max 0 (min (b - c) (ε - dist z y))
  have hg : Continuous g := by unfold g; fun_prop
  have hpos : 0 < g y := by
    simp [g, sub_pos.2 (EReal.coe_lt_coe_iff.1 hcb), hε]
  have hbound (z : E) : g z ≤ b - c :=
    max_le (sub_nonneg.2 (EReal.coe_lt_coe_iff.1 hcb).le) (min_le_left _ _)
  have hi : IntegrableOn g (ball x r) μ := by
    refine IntegrableOn.of_bound hfin.lt_top hg.aestronglyMeasurable (b - c) ?_
    exact ae_of_all _ fun z ↦ (Real.norm_of_nonneg (le_max_left _ _)).trans_le (hbound z)
  have hint : 0 < ∫ z in ball x r, g z ∂μ :=
    (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun z ↦ le_max_left _ _) hi).2
      ((hg.isOpen_support.inter isOpen_ball).measure_pos μ ⟨y, hpos.ne', hy⟩)
  have hμ := (measure_ball_pos μ x (pos_of_mem_ball hy)).ne'
  have havg : 0 < ⨍ z in ball x r, g z ∂μ := by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_pos (inv_pos.2 (ENNReal.toReal_pos hμ hfin)) hint
  let φ : C(E, ℝ) := ⟨fun z ↦ c + g z, continuous_const.add hg⟩
  refine lt_of_lt_of_le ?_ (φ.setAverage_le_ballMean fun z hz ↦ ?_)
  · rw [EReal.coe_lt_coe_iff, ContinuousMap.coe_mk,
      setAverage_fun_add (integrableOn_const hfin) hi, setAverage_const hμ hfin]
    exact lt_add_of_pos_right _ havg
  · by_cases h : z ∈ ball y ε
    · refine le_trans (EReal.coe_le_coe_iff.2 ?_) (le_of_lt (hsub h))
      exact add_le_of_le_sub_left (hbound z)
    · have hz' : ε - dist z y ≤ 0 := sub_nonpos.2 (not_lt.1 h)
      simpa only [φ, ContinuousMap.coe_mk, g, max_eq_left ((min_le_right _ _).trans hz'),
        add_zero] using hle z hz

/-- A strict lower bound for the mean is witnessed by a *strict* continuous minorant. -/
theorem lt_ballMean_iff :
    a < ballMean s x r μ ↔ ∃ φ : C(E, ℝ), (∀ y ∈ closedBall x r, (φ y : EReal) < s y) ∧
      a < ((⨍ y in ball x r, φ y ∂μ : ℝ) : EReal) := by
  refine ⟨fun ha ↦ ?_, fun ⟨φ, hφ, h⟩ ↦
    h.trans_le (φ.setAverage_le_ballMean fun y hy ↦ (hφ y hy).le)⟩
  rw [ballMean_def] at ha
  obtain ⟨φ, hφ⟩ := lt_iSup_iff.1 ha
  obtain ⟨hle, hlt⟩ := lt_iSup_iff.1 hφ
  obtain ⟨b, hab, hb⟩ := EReal.exists_between_coe_real hlt
  let ε := (⨍ y in ball x r, φ y ∂μ) - b
  have hε : 0 < ε := sub_pos.2 (EReal.coe_lt_coe_iff.1 hb)
  refine ⟨⟨fun y ↦ φ y - ε, φ.continuous.sub continuous_const⟩,
    fun y hy ↦ (EReal.coe_lt_coe (sub_lt_self _ hε)).trans_le (hle y hy), ?_⟩
  have hint : IntegrableOn φ (ball x r) μ := φ.continuous.continuousOn.integrableOn_ball
  by_cases h₀ : μ (ball x r) = 0
  · simpa only [Measure.restrict_eq_zero.2 h₀, average_zero_measure] using hlt
  rw [ContinuousMap.coe_mk, setAverage_fun_sub hint (integrableOn_const measure_ball_lt_top.ne),
    setAverage_const h₀ measure_ball_lt_top.ne, sub_sub_cancel]
  exact hab

/-- The mean commutes with a nonempty directed supremum of lower semicontinuous functions.
Directedness and lower semicontinuity are only required on the closed ball. -/
theorem ballMean_iSup_of_directed {ι : Type*} [Nonempty ι] {F : ι → E → EReal}
    (hc : ∀ i, LowerSemicontinuousOn (F i) (closedBall x r))
    (hd : Directed (fun f g ↦ ∀ y ∈ closedBall x r, f y ≤ g y) F) :
    ballMean (fun y ↦ ⨆ i, F i y) x r μ = ⨆ i, ballMean (F i) x r μ := by
  refine le_antisymm (le_of_not_gt fun h ↦ ?_) (iSup_le fun i ↦
    ballMean_mono fun y _ ↦ le_iSup (fun j ↦ F j y) i)
  obtain ⟨φ, hφ, hlt⟩ := lt_ballMean_iff.1 h
  let U (i : ι) := {y : closedBall x r | (φ y : EReal) < F i y}
  have hopen (i : ι) : IsOpen (U i) :=
    (continuous_coe_real_ereal.comp (φ.continuous.comp continuous_subtypeVal))
      |>.upperSemicontinuous.isOpen_lt (lowerSemicontinuous_restrict_iff.2 (hc i))
  have hdir : Directed (· ⊆ ·) U := by
    intro i j
    obtain ⟨k, hik, hjk⟩ := hd i j
    exact ⟨k, fun y hy ↦ lt_of_lt_of_le hy (hik y y.property),
      fun y hy ↦ lt_of_lt_of_le hy (hjk y y.property)⟩
  have := isCompact_iff_compactSpace.1 (isCompact_closedBall x r)
  obtain ⟨i, hi⟩ := isCompact_univ.elim_directed_cover U hopen
    (fun y _ ↦ mem_iUnion.2 (lt_iSup_iff.1 (hφ y y.property))) hdir
  exact hlt.not_ge ((φ.setAverage_le_ballMean (μ := μ) (s := F i)
    fun y hy ↦ le_of_lt (hi (mem_univ (⟨y, hy⟩ : closedBall x r)))).trans
      (le_iSup (fun j ↦ ballMean (F j) x r μ) i))

/-- If `ENNReal.ofReal a` lies below the truncation at `0` of `e - c`, where `c ≤ e`, then
`c + a ≤ e`. -/
private theorem coe_add_le_of_ofReal_le_toENNReal_sub {a c : ℝ} {e : EReal}
    (hc : (c : EReal) ≤ e) (h : ENNReal.ofReal a ≤ (e - c).toENNReal) :
    ((c + a : ℝ) : EReal) ≤ e := by
  induction e using EReal.rec with
  | bot => exact absurd hc (EReal.coe_ne_bot c ∘ le_bot_iff.1)
  | top => exact le_top
  | coe e =>
    rw [← EReal.coe_sub, EReal.real_coe_toENNReal, ENNReal.ofReal_le_ofReal_iff'] at h
    rw [EReal.coe_le_coe_iff] at hc ⊢
    rcases h with h | h <;> linarith

/-- The approximation step of `ContinuousMap.setAverage_le_ballMean_of_ae_le`: the average of a
continuous function `φ` is at most the mean of a function `m` that is lower semicontinuous and
bounded below by a real constant on the closed ball, and equal to `φ` almost everywhere on the
open ball. The minorants are `c` plus the inf-convolutions `lscApproxAux` of `m - c`, whose
averages converge to that of `φ` by monotone convergence. -/
private theorem setAverage_le_ballMean_of_ae_eq (φ : C(E, ℝ)) {m : E → EReal} {c : ℝ}
    (hm : LowerSemicontinuousOn m (closedBall x r)) (hc : ∀ y ∈ closedBall x r, (c : EReal) ≤ m y)
    (h : ∀ᵐ y ∂μ.restrict (ball x r), m y = φ y) :
    ((⨍ y in ball x r, φ y ∂μ : ℝ) : EReal) ≤ ballMean m x r μ := by
  set f : E → ℝ≥0∞ := fun y ↦ (m y - c).toENNReal with hf
  have hg : Continuous fun e : EReal ↦ (e - c).toENNReal := by
    have := EReal.continuous_toENNReal.comp (EReal.continuous_add_coe (-c))
    simpa only [Function.comp_def, EReal.coe_neg, ← sub_eq_add_neg] using this
  have hgm : Monotone fun e : EReal ↦ (e - c).toENNReal :=
    fun _ _ he ↦ EReal.toENNReal_le_toENNReal (EReal.sub_le_sub he le_rfl)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℕ → C(E, ℝ), ∀ n y, ψ n y = c + lscApproxAux f n y :=
    ⟨fun n ↦ ⟨_, continuous_const.add (continuous_lscApproxAux f n)⟩, fun _ _ ↦ rfl⟩
  have hψm (n : ℕ) : ∀ y ∈ closedBall x r, (ψ n y : EReal) ≤ m y := by
    intro y hy
    rw [hψ]
    exact coe_add_le_of_ofReal_le_toENNReal_sub (hc y hy) (ofReal_lscApproxAux_le f n y)
  have hlim : Tendsto (fun n ↦ ⨍ y in ball x r, ψ n y ∂μ) atTop
      (𝓝 (⨍ y in ball x r, φ y ∂μ)) := by
    simp_rw [setAverage_eq]
    refine Tendsto.const_smul (integral_tendsto_of_tendsto_of_monotone
      (fun n ↦ (ψ n).continuous.continuousOn.integrableOn_ball)
      φ.continuous.continuousOn.integrableOn_ball
      (ae_of_all _ fun y i j hij ↦ by
        simp only [hψ]
        exact (add_le_add_iff_left c).2 (monotone_lscApproxAux f y hij)) ?_) _
    filter_upwards [h, ae_restrict_mem measurableSet_ball] with y hmy hyB
    have hlsc : LowerSemicontinuousAt f y := by
      refine hg.continuousAt.comp_lowerSemicontinuousAt (fun a ha ↦ ?_) hgm
      simpa only [nhdsWithin_eq_nhds.2 (closedBall_mem_nhds_of_mem hyB)] using
        hm y (ball_subset_closedBall hyB) a ha
    have hcφ : c ≤ φ y := EReal.coe_le_coe_iff.1 (hmy ▸ hc y (ball_subset_closedBall hyB))
    have hfy : f y = ENNReal.ofReal (φ y - c) := by
      simp only [hf, hmy, ← EReal.coe_sub, EReal.real_coe_toENNReal]
    have hconv := tendsto_lscApproxAux hlsc (hfy ▸ ENNReal.ofReal_ne_top)
    rw [hfy, ENNReal.toReal_ofReal (sub_nonneg.2 hcφ)] at hconv
    simpa only [hψ, add_sub_cancel] using hconv.const_add c
  exact le_of_tendsto' ((continuous_coe_real_ereal.tendsto _).comp hlim)
    fun n ↦ (ψ n).setAverage_le_ballMean (hψm n)

/-- A continuous function lying almost everywhere on the open ball below a function `t` that is
lower semicontinuous and never `⊥` on the closed ball has its average below the mean of `t`. The
function need not be a minorant of `t` at every point of the closed ball. -/
theorem _root_.ContinuousMap.setAverage_le_ballMean_of_ae_le (φ : C(E, ℝ))
    (ht : LowerSemicontinuousOn t (closedBall x r)) (hbot : ∀ y ∈ closedBall x r, t y ≠ ⊥)
    (h : ∀ᵐ y ∂μ.restrict (ball x r), (φ y : EReal) ≤ t y) :
    ((⨍ y in ball x r, φ y ∂μ : ℝ) : EReal) ≤ ballMean t x r μ := by
  -- The minimum `m` of `φ` and `t` is lower semicontinuous, equal to `φ` almost everywhere on
  -- the open ball, and bounded below on the compact closed ball by a real constant.
  set m : E → EReal := fun y ↦ min (φ y : EReal) (t y)
  have hmc : LowerSemicontinuousOn m (closedBall x r) :=
    (continuous_coe_real_ereal.comp φ.continuous).lowerSemicontinuous.lowerSemicontinuousOn _
      |>.inf ht
  obtain ⟨c, hc⟩ := hmc.exists_forall_coe_le (isCompact_closedBall x r) fun y hy ↦ by
    simpa only [m, ne_eq, min_eq_bot, EReal.coe_ne_bot, false_or] using hbot y hy
  exact (setAverage_le_ballMean_of_ae_eq φ hmc hc (h.mono fun _ hy ↦ min_eq_left hy)).trans
    (ballMean_mono fun _ _ ↦ min_le_right _ _)

/-- Ball means are monotone for the almost-everywhere order on the open ball, as soon as the
larger function is lower semicontinuous and never `⊥` on the closed ball. -/
theorem ballMean_mono_ae (ht : LowerSemicontinuousOn t (closedBall x r))
    (hbot : ∀ y ∈ closedBall x r, t y ≠ ⊥) (h : s ≤ᵐ[μ.restrict (ball x r)] t) :
    ballMean s x r μ ≤ ballMean t x r μ :=
  ballMean_le fun φ hφ ↦ φ.setAverage_le_ballMean_of_ae_le ht hbot <| by
    filter_upwards [h, ae_restrict_mem measurableSet_ball] with y hy hyB
    exact (hφ y (ball_subset_closedBall hyB)).trans hy

/-- Two functions that are lower semicontinuous and never `⊥` on the closed ball and agree
almost everywhere on the open ball have the same ball mean. -/
theorem ballMean_congr_ae (hs : LowerSemicontinuousOn s (closedBall x r))
    (hsbot : ∀ y ∈ closedBall x r, s y ≠ ⊥) (ht : LowerSemicontinuousOn t (closedBall x r))
    (htbot : ∀ y ∈ closedBall x r, t y ≠ ⊥) (h : s =ᵐ[μ.restrict (ball x r)] t) :
    ballMean s x r μ = ballMean t x r μ :=
  le_antisymm (ballMean_mono_ae ht htbot h.le) (ballMean_mono_ae hs hsbot h.symm.le)

end Metric

section Translation

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [ProperSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {s : E → EReal}

/-- For Haar measure, the mean of a lower semicontinuous function is lower semicontinuous
in the centre of the ball. -/
theorem _root_.LowerSemicontinuous.ballMean (hs : LowerSemicontinuous s) (r : ℝ) :
    LowerSemicontinuous fun x ↦ ballMean s x r μ := by
  intro x a ha
  obtain ⟨φ, hφ, hlt⟩ := lt_ballMean_iff.1 ha
  have hnear : ∀ᶠ z in 𝓝 x, ∀ y ∈ closedBall x r, (φ y : EReal) < s (y + (z - x)) := by
    refine (isCompact_closedBall x r).eventually_forall_of_forall_eventually fun y hy ↦ ?_
    have ht : Continuous (fun p : E × E ↦ p.2 + (p.1 - x)) := by fun_prop
    have hopen := (continuous_coe_real_ereal.comp (φ.continuous.comp continuous_snd))
      |>.upperSemicontinuous.isOpen_lt (hs.comp ht)
    exact hopen.mem_nhds (by simpa using hφ y hy)
  filter_upwards [hnear] with z hz
  let ψ : C(E, ℝ) := ⟨fun y ↦ φ (y + (x - z)), φ.continuous.comp
    (continuous_id.add continuous_const)⟩
  have hψ : ∀ y ∈ closedBall z r, (ψ y : EReal) ≤ s y := by
    intro y hy
    have hmem : y + (x - z) ∈ closedBall x r := by
      simpa using (dist_add_right y z (x - z)).le.trans (mem_closedBall.1 hy)
    simpa [ψ, add_assoc] using (hz _ hmem).le
  have havg : (⨍ y in ball z r, ψ y ∂μ) = ⨍ y in ball x r, φ y ∂μ := by
    simpa only [ψ, ContinuousMap.coe_mk, ballAverage_apply, add_sub_cancel] using
      ballAverage_comp_add (mu := μ) (r := r) (f := φ) (x - z) z
  exact hlt.trans_le (havg ▸ ψ.setAverage_le_ballMean (μ := μ) hψ)

end Translation

end TauCeti
