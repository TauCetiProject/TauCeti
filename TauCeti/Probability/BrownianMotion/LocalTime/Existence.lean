/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Ito.Basic
public import TauCeti.Probability.BrownianMotion.LocalTime.Basic
import TauCeti.Analysis.Normed.Group.Real
import TauCeti.MeasureTheory.Integral.Bochner.SimpleFunc
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.IntervalIntegral.HalfLine
import TauCeti.MeasureTheory.Measure.WithDensity.Continuous
import TauCeti.Probability.BrownianMotion.Integral.Ito.Formula
import TauCeti.Probability.BrownianMotion.Predictable
import TauCeti.Probability.BrownianMotion.Version
import TauCeti.Probability.Martingale.Local.BurkholderDavisGundy
import TauCeti.Probability.Process.ContinuousAE
import TauCeti.Probability.Process.Indistinguishable
import TauCeti.Probability.Process.Kolmogorov.Parameter
import TauCeti.Topology.MetricSpace.ThickenedIndicator
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Existence of Brownian local time

Every real Brownian motion `B` has a local time `L`, which is almost surely jointly continuous in
the time and the level (`ProbabilityTheory.IsBrownianReal.exists_isBrownianLocalTime`). If `B` is a
Brownian motion relative to a filtration, then every local time of `B` satisfies Tanaka's formula
for the positive part (`TauCeti.Probability.IsBrownianLocalTime.ae_posPart_sub_eq`): for each fixed
level `a`, almost surely for all times `t`,

`(B t - a)⁺ = (B 0 - a)⁺ + ∫₀ᵗ 1_{B > a} dB + L t a / 2`.

The exceptional event of the formula may depend on the level, and the continuity of `L` holds
outside one event of probability zero, not on every path. Tanaka's formula for `|B - a|` and for the
negative part are derived from it in `TauCeti.Probability.BrownianMotion.LocalTime.Tanaka`.

## Proof

The formula itself is used to define the local time, so the point is to choose the stochastic
integrals `Y a` of the indicators of the half-lines `(a, ∞)` jointly continuous in the level `a` and
the time.

* The bracket of `Y a - Y b` on `[0, T]` is the time that `B` spends between the two levels. Itô's
  formula for a second primitive of a bump function bounds its second moment by a multiple of
  `(b - a) ^ 2`. The Burkholder–Davis–Gundy inequality bounds the fourth moment of the uniform
  distance on `[0, T]` by the same quantity, and Kolmogorov's continuity criterion with values in
  the continuous functions on `[0, T]` provides the jointly continuous versions.
* For a continuous `f` with compact support, Itô's formula writes `∫₀ᵗ f (B s) ds` through the
  stochastic integral of a primitive of `f`, which is an average of the indicators of half-lines. A
  stochastic Fubini theorem, proved by rounding the levels to finitely many values, exchanges this
  average with the stochastic integral, so the occupation measure has the density `L t` against `f`.
* Taking for `f` the thickened indicators of the intervals with rational endpoints identifies the
  occupation measure for all times simultaneously, on one event of probability one.

## References

* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, third edition, Springer, 1999,
  Chapter VI, §1.
* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition, Springer,
  1991, §3.6.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W : ℝ≥0 → Ω → ℝ}

/-! ### Joint continuity in the level and the time -/

/-- The thickened indicator of `[p, q]` with thickness `δ` vanishes outside `[p - δ, q + δ]`. -/
private theorem coe_thickenedIndicator_Icc_eq_zero {p q δ : ℝ} (hδ : 0 < δ) (hpq : p ≤ q) {x : ℝ}
    (hx : x ∉ Icc (p - δ) (q + δ)) : (thickenedIndicator hδ (Icc p q) x : ℝ) = 0 := by
  refine coe_thickenedIndicator_eq_zero hδ _ ?_
  rw [Real.thickening_Icc hδ hpq]
  exact fun h ↦ hx (Ioo_subset_Icc_self h)

/-- The fourth power of the root, in extended nonnegative reals. -/
private theorem ofReal_sqrt_rpow_four {x : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal √x ^ (4 : ℝ) = ENNReal.ofReal x ^ 2 := by
  have h : √x ^ 4 = x ^ 2 := by
    calc √x ^ 4 = (√x ^ 2) ^ 2 := by ring
      _ = x ^ 2 := by rw [Real.sq_sqrt hx]
  rw [ENNReal.rpow_ofNat, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), h, ENNReal.ofReal_pow hx]

/-- The squared difference of the indicators of the half-lines above `a ≤ b` is dominated by every
nonnegative function that is one on `[a, b]`. -/
private theorem indicator_Ioi_sub_sq_le {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (h0 : ∀ x, 0 ≤ f x)
    (h1 : ∀ x ∈ Icc a b, f x = 1) (x : ℝ) :
    ((Ioi a).indicator 1 x - (Ioi b).indicator 1 x) ^ 2 ≤ f x := by
  by_cases ha : a < x
  · by_cases hb : b < x
    · simpa [ha, hb] using h0 x
    · simp [ha, hb, h1 x ⟨ha.le, not_lt.1 hb⟩]
  · simpa [ha, ((not_lt.1 ha).trans hab).not_gt] using h0 x

/-- The bound for the second moment of the bracket, as a multiple of the squared distance of the
levels. -/
private theorem ofReal_mul_sub_sq_mul (a b : ℝ) (T : ℝ≥0) :
    ENNReal.ofReal (16 * (3 * (b - a)) ^ 2 * T) = (144 * T : ℝ≥0) * edist a b ^ 2 := by
  rw [edist_comm, eDist_eq_eNorm_sub, Real.enorm_sq_eq_ofReal_sq,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  congr 1
  push_cast
  ring

/-- **The moment bound in the level.** The integrals of the indicators of the half-lines above two
levels `a < b` have a uniform distance on `[0, T]` whose fourth moment is of order `(b - a) ^ 2`. -/
private theorem lintegral_iSup_edist_rpow_le (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (W · ω)) {a b : ℝ} (hab : a < b)
    {J₁ J₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : IsItoIntegral ℱ P W (fun s ω ↦ (Ioi a).indicator 1 (W s ω)) J₁)
    (h₂ : IsItoIntegral ℱ P W (fun s ω ↦ (Ioi b).indicator 1 (W s ω)) J₂) (T : ℝ≥0) :
    ∫⁻ ω, (⨆ t ≤ T, edist (J₁ t ω) (J₂ t ω)) ^ (4 : ℝ) ∂P ≤
      (2 ^ 15 * (144 * T) : ℝ≥0) * edist a b ^ (2 : ℝ) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hδ : 0 < b - a := sub_pos.2 hab
  let f : ℝ → ℝ := fun x ↦ thickenedIndicator hδ (Icc a b) x
  have hf : Continuous f := NNReal.continuous_coe.comp (thickenedIndicator hδ (Icc a b)).continuous
  have hf0 (x : ℝ) : 0 ≤ f x := NNReal.coe_nonneg _
  have hK (x : ℝ) : |∫ y in (a - (b - a))..x, f y| ≤ 3 * (b - a) := by
    refine (TauCeti.intervalIntegral.norm_integral_le_mul_measureReal_Icc (μ := volume)
      (d := b + (b - a)) (fun y _ ↦ norm_coe_thickenedIndicator_le hδ (Icc a b) y)
      (fun y hy ↦ coe_thickenedIndicator_Icc_eq_zero hδ hab.le hy) x).trans_eq ?_
    rw [Real.volume_real_Icc_of_le (by linarith)]
    ring
  -- The difference of the integrals, in a predictable version, and its bracket.
  let H : ℝ≥0 → Ω → ℝ :=
    (fun s ω ↦ (Ioi a).indicator 1 (W s ω)) - fun s ω ↦ (Ioi b).indicator 1 (W s ω)
  let A : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∫ s, H s ω ^ 2 ∂timeMeasure t
  obtain ⟨V, hVp, hV, hVD⟩ := (h₁.sub h₂).exists_isStronglyPredictable_indist hW.adapted
  have hVprog := hVp.isStronglyProgressive
  have hBDG := Locally.lintegral_iSup_eNorm_rpow_le (A := A) (p := 4)
    (hV.locally_martingale hW hVprog) hV.ae_continuous
    (by simpa only [Real.norm_eq_abs, sq_abs] using hV.locally_martingale_sq_sub hW hVprog)
    (by filter_upwards [hV.locallyBrownianIntegrable.ae_monotone_integral_sq_timeMeasure,
          hV.locallyBrownianIntegrable.ae_continuous_integral_sq_timeMeasure] with ω h h'
        exact ⟨h, h'⟩)
    hV.eval_zero_ae_eq_zero (by simp [A]) (by norm_num) T
  have hbracket : ∀ᵐ ω ∂P, ENNReal.ofReal √(A T ω) ^ (4 : ℝ) ≤
      ‖∫ s, f (W s ω) ∂timeMeasure T‖ₑ ^ 2 := by
    filter_upwards [hc] with ω hω
    rw [ofReal_sqrt_rpow_four (integral_nonneg fun _ ↦ sq_nonneg _)]
    refine pow_le_pow_left₀ zero_le
      ((ENNReal.ofReal_le_ofReal ?_).trans (Real.ofReal_le_eNorm _)) 2
    refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
      (memLp_one_iff_integrable.1 ((hf.comp hω).memLp_timeMeasure 1 T))
      (ae_of_all _ fun s ↦ ?_)
    exact indicator_Ioi_sub_sq_le hab.le hf0
      (fun x hx ↦ coe_thickenedIndicator_eq_one hδ _ hx) (W s ω)
  calc ∫⁻ ω, (⨆ t ≤ T, edist (J₁ t ω) (J₂ t ω)) ^ (4 : ℝ) ∂P
      = ∫⁻ ω, (⨆ t ≤ T, ‖V t ω‖ₑ) ^ (4 : ℝ) ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hVD] with ω hω
        simp only [hω, Pi.sub_apply, eDist_eq_eNorm_sub]
    _ ≤ 2 ^ (((4 : ℝ) + 1) * (4 + 2) / 2) * ∫⁻ ω, ENNReal.ofReal √(A T ω) ^ (4 : ℝ) ∂P := hBDG
    _ ≤ 2 ^ 15 * ENNReal.ofReal (16 * (3 * (b - a)) ^ 2 * T) := by
        rw [show ((4 : ℝ) + 1) * (4 + 2) / 2 = 15 by norm_num, ENNReal.rpow_ofNat]
        gcongr
        exact (lintegral_mono_ae hbracket).trans
          (hW.lintegral_eNorm_integral_comp_sq_le hc hf _ hK T)
    _ = (2 ^ 15 * (144 * T) : ℝ≥0) * edist a b ^ (2 : ℝ) := by
        rw [ofReal_mul_sub_sq_mul, ENNReal.rpow_ofNat, ENNReal.coe_mul (2 ^ 15), mul_assoc]
        simp only [ENNReal.coe_pow, ENNReal.coe_ofNat]

/-- **The stochastic integrals of the half-line indicators are jointly continuous.** There are
versions `Y a` of the integrals of the indicators of `(a, ∞)` along the path that are almost surely
continuous in the level `a` and the time together. -/
private theorem exists_continuous_isItoIntegral_indicator (hW : IsFilteredPreBrownianReal ℱ W P)
    (hp : IsStronglyPredictable ℱ W) (hc : ∀ᵐ ω ∂P, Continuous (W · ω)) :
    ∃ Y : ℝ → ℝ≥0 → Ω → ℝ, (∀ᵐ ω ∂P, Continuous fun x : ℝ × ℝ≥0 ↦ Y x.1 x.2 ω) ∧
      ∀ a, IsItoIntegral ℱ P W (fun s ω ↦ (Ioi a).indicator 1 (W s ω)) (Y a) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hind (a : ℝ) : BrownianIntegrable ℱ P fun s ω ↦ (Ioi a).indicator 1 (W s ω) :=
    hp.brownianIntegrable_comp (measurable_one.indicator measurableSet_Ioi) (C := 1) fun x ↦ by
      by_cases h : a < x <;> simp [h]
  choose J hJ using fun a ↦ ((hind a).exists_isItoIntegral hW).imp fun _ h ↦ h.1
  have hle (N : ℕ) (a b : ℝ) : ∫⁻ ω, (⨆ t ≤ (N : ℝ≥0), edist (J a t ω) (J b t ω)) ^ (4 : ℝ) ∂P ≤
      (2 ^ 15 * (144 * N) : ℝ≥0) * edist a b ^ (2 : ℝ) := by
    rcases lt_trichotomy a b with hab | rfl | hab
    · exact lintegral_iSup_edist_rpow_le hW hc hab (hJ a) (hJ b) N
    · simp
    · simpa only [edist_comm] using lintegral_iSup_edist_rpow_le hW hc hab (hJ b) (hJ a) N
  obtain ⟨Y, -, hY, hYJ⟩ := exists_continuous_uncurry_modification
    (fun a t ↦ ((hJ a).aestronglyMeasurable hW.adapted t).aemeasurable)
    (fun a ↦ (hJ a).ae_continuous) one_lt_two fun N a _ b _ ↦ hle N a b
  exact ⟨Y, hY, fun a ↦ (hJ a).congr (hYJ a).symm⟩

/-! ### The stochastic Fubini theorem -/

/-- If the levels `φ n a` converge to `a` for almost every `a`, then the weighted averages of the
indicators of the half-lines above `φ n a` converge pointwise to the average of the indicators of
the half-lines above `a`. -/
private theorem tendsto_integral_indicator_Ioi_mul {μ : Measure ℝ} [NullSingletonClass μ]
    {f : ℝ → ℝ} (hf : Integrable f μ) {φ : ℕ → SimpleFunc ℝ ℝ}
    (hφ : ∀ᵐ a ∂μ, Tendsto (fun n ↦ φ n a) atTop (𝓝 a)) (x : ℝ) :
    Tendsto (fun n ↦ ∫ a, (Ioi (φ n a)).indicator 1 x * f a ∂μ) atTop
      (𝓝 (∫ a, (Ioi a).indicator 1 x * f a ∂μ)) := by
  have hind (a : ℝ) : (Ioi a).indicator (1 : ℝ → ℝ) x = (Iio x).indicator 1 a := by
    by_cases h : a < x <;> simp [h]
  simp only [hind]
  refine tendsto_integral_smul_of_tendsto_ae
    (c := fun n a ↦ (Iio x).indicator (1 : ℝ → ℝ) (φ n a)) (K := 1) hf
    (.of_forall fun n ↦ ((measurable_one.indicator measurableSet_Iio).comp
      (φ n).measurable).aestronglyMeasurable)
    (.of_forall fun n ↦ ae_of_all _ fun a ↦ by by_cases h : φ n a < x <;> simp [h]) ?_
  filter_upwards [hφ, Measure.ae_ne μ x] with a ha hax
  refine Tendsto.comp (ContinuousAt.tendsto ?_) ha
  exact continuous_one.continuousOn.continuousAt_indicator (by simpa using hax)

/-- **Stochastic Fubini theorem for the half-line indicators.** The stochastic integral of a
weighted average of the indicators of `(a, ∞)`, `a ∈ [c, d]`, is the weighted average of their
integrals, for versions of these that are jointly continuous in the level and the time. -/
private theorem ae_eq_setIntegral_of_isItoIntegral (hW : IsFilteredPreBrownianReal ℱ W P)
    {Y : ℝ → ℝ≥0 → Ω → ℝ} (hYc : ∀ᵐ ω ∂P, Continuous fun x : ℝ × ℝ≥0 ↦ Y x.1 x.2 ω)
    (hY : ∀ a, IsItoIntegral ℱ P W (fun s ω ↦ (Ioi a).indicator 1 (W s ω)) (Y a))
    {f : ℝ → ℝ} (hf : Continuous f) {c d : ℝ} (hcd : c ≤ d) {I : ℝ≥0 → Ω → ℝ}
    (hI : IsItoIntegral ℱ P W
      (fun s ω ↦ ∫ a in Icc c d, (Ioi a).indicator 1 (W s ω) * f a) I) (t : ℝ≥0) :
    I t =ᵐ[P] fun ω ↦ ∫ a in Icc c d, Y a t ω * f a := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  set μ := volume.restrict (Icc c d)
  have hfμ : Integrable f μ := hf.integrableOn_Icc
  -- Round the levels to finitely many values in `[c, d]`.
  let φ (n : ℕ) : SimpleFunc ℝ ℝ :=
    SimpleFunc.approxOn id measurable_id (Icc c d) c (left_mem_Icc.2 hcd) n
  have hφmem (n : ℕ) (a : ℝ) : φ n a ∈ Icc c d := SimpleFunc.approxOn_mem _ _ n a
  have hφ : ∀ᵐ a ∂μ, Tendsto (fun n ↦ φ n a) atTop (𝓝 a) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with a ha
    exact SimpleFunc.tendsto_approxOn measurable_id _ (subset_closure ha)
  let S (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ := ∫ a, Y (φ n a) t ω * f a ∂μ
  have hS (n : ℕ) : IsItoIntegral ℱ P W
      (fun s ω ↦ ∫ a, (Ioi (φ n a)).indicator 1 (W s ω) * f a ∂μ) (S n) := by
    have hG : (fun s ω ↦ ∫ a, (Ioi (φ n a)).indicator 1 (W s ω) * f a ∂μ) =
        ∑ v ∈ (φ n).range, (∫ a in φ n ⁻¹' {v}, f a ∂μ) •
          fun s ω ↦ (Ioi v).indicator (1 : ℝ → ℝ) (W s ω) := by
      ext s ω
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using
        (φ n).integral_comp_smul_eq_sum hfμ fun v ↦ (Ioi v).indicator (1 : ℝ → ℝ) (W s ω)
    have hSn : S n = ∑ v ∈ (φ n).range, (∫ a in φ n ⁻¹' {v}, f a ∂μ) • Y v := by
      ext s ω
      simpa only [S, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using
        (φ n).integral_comp_smul_eq_sum hfμ fun v ↦ Y v s ω
    rw [hG, hSn]
    exact .finsetSum_smul _ _ fun v _ ↦ hY v
  -- The rounded integrals converge to the average of the continuous versions.
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ S n t ω) atTop (𝓝 (∫ a, Y a t ω * f a ∂μ)) := by
    filter_upwards [hYc] with ω hω
    have hYt : Continuous (Y · t ω) := hω.comp (Continuous.prodMk_left t)
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := c) (b := d)).exists_bound_of_continuousOn
      hYt.continuousOn
    refine tendsto_integral_smul_of_tendsto_ae hfμ
      (.of_forall fun n ↦ (hYt.measurable.comp (φ n).measurable).aestronglyMeasurable)
      (.of_forall fun n ↦ ae_of_all _ fun a ↦ hC _ (hφmem n a)) ?_
    filter_upwards [hφ] with a ha using (hYt.tendsto a).comp ha
  -- By dominated convergence for Itô integrals, they also converge to the integral of the average.
  have hbound (x : ℝ) (n : ℕ) :
      ‖∫ a, (Ioi (φ n a)).indicator 1 x * f a ∂μ‖ ≤ ∫ a, ‖f a‖ ∂μ := by
    refine norm_integral_le_of_norm_le hfμ.norm (ae_of_all _ fun a ↦ ?_)
    by_cases h : φ n a < x <;> simp [h]
  exact tendstoInMeasure_ae_unique
    (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (hI.tendsto_eLpNorm_sub_of_bound hW hS
      (fun n ↦ ae_of_all _ fun _ ↦ hbound _ n) (ae_of_all _ fun _ ↦
        tendsto_integral_indicator_Ioi_mul hfμ hφ _)))
    (tendstoInMeasure_of_tendsto_ae (fun n ↦ (hS n).aestronglyMeasurable hW.adapted t) hlim)

/-! ### The occupation formula -/

/-- **The occupation formula for a continuous function** vanishing outside `[c, d]`. The density
`2 ((W t - a)⁺ - (0 - a)⁺ - Y a t)` is the one given by Itô's formula for a second primitive. -/
private theorem ae_integral_comp_eq_setIntegral (hW : IsFilteredPreBrownianReal ℱ W P)
    (hp : IsStronglyPredictable ℱ W) (hc : ∀ᵐ ω ∂P, Continuous (W · ω)) {Y : ℝ → ℝ≥0 → Ω → ℝ}
    (hYc : ∀ᵐ ω ∂P, Continuous fun x : ℝ × ℝ≥0 ↦ Y x.1 x.2 ω)
    (hY : ∀ a, IsItoIntegral ℱ P W (fun s ω ↦ (Ioi a).indicator 1 (W s ω)) (Y a))
    {f : ℝ → ℝ} (hf : Continuous f) {c d : ℝ} (hcd : c ≤ d) (hz : ∀ x ∉ Icc c d, f x = 0) :
    ∀ᵐ ω ∂P, ∀ t, ∫ s, f (W s ω) ∂timeMeasure t =
      ∫ a in Icc c d, f a * (2 * ((W t ω - a)⁺ - (0 - a)⁺ - Y a t ω)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  -- The primitive of `f` is bounded, since `f` is bounded on `[c, d]` and vanishes elsewhere.
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := c) (b := d)).exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨I, hI, -, -⟩ := (hp.brownianIntegrable_comp (P := P)
    (intervalIntegral.continuous_primitive hf.intervalIntegrable c).measurable
    (TauCeti.intervalIntegral.norm_integral_le_mul_measureReal_Icc (μ := volume) hC
      hz)).exists_isItoIntegral hW
  have hIY : I ≡ᵐ[P] fun t ω ↦ ∫ a in Icc c d, Y a t ω * f a := by
    refine indist_of_forall_ae_eq hI.ae_continuous ?_ (ae_eq_setIntegral_of_isItoIntegral hW hYc hY
      hf hcd (by simpa only [TauCeti.intervalIntegral.integral_eq_setIntegral_indicator_Ioi_smul hz,
        smul_eq_mul] using hI))
    filter_upwards [hYc] with ω hω
    exact continuous_parametric_integral_of_continuous
      ((hω.comp continuous_swap).mul (hf.comp continuous_snd)) isCompact_Icc
  filter_upwards [hI.ae_integral_comp_eq hW hc hf c, hIY, hYc] with ω hω hωI hωY t
  have hYt : Continuous (Y · t ω) := hωY.comp (Continuous.prodMk_left t)
  have hpos (x a : ℝ) : (x - a)⁺ = max x a - a := by
    rw [posPart_def, ← max_sub_sub_right, sub_self]
  rw [hω t, hωI t, TauCeti.intervalIntegral.integral_integral_eq_setIntegral_max_sub_max_smul
    hf.integrableOn_Icc hz, ← integral_sub, ← integral_const_mul]
  · refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
    simp only [hpos, smul_eq_mul]
    ring
  · exact Continuous.integrableOn_Icc (by fun_prop)
  · exact Continuous.integrableOn_Icc (by fun_prop)

/-- The density of the occupation measures is jointly continuous. -/
private theorem ae_continuous_density {Y : ℝ → ℝ≥0 → Ω → ℝ} (hc : ∀ᵐ ω ∂P, Continuous (W · ω))
    (hYc : ∀ᵐ ω ∂P, Continuous fun x : ℝ × ℝ≥0 ↦ Y x.1 x.2 ω) :
    ∀ᵐ ω ∂P, Continuous fun x : ℝ≥0 × ℝ ↦
      2 * ((W x.1 ω - x.2)⁺ - (0 - x.2)⁺ - Y x.2 x.1 ω) := by
  filter_upwards [hc, hYc] with ω hω hωY
  exact continuous_const.mul (((continuous_posPart.comp ((hω.comp continuous_fst).sub
    continuous_snd)).sub (continuous_posPart.comp (continuous_const.sub continuous_snd))).sub
    (hωY.comp continuous_swap))

/-- **The occupation measures have continuous densities.** Outside one null set, the occupation
measure of the path on `(0, t]` has the density `2 ((W t - a)⁺ - (0 - a)⁺ - Y a t)`, for all times
`t`, and this density is nonnegative. -/
private theorem ae_map_timeMeasure_eq_withDensity (hW : IsFilteredPreBrownianReal ℱ W P)
    (hp : IsStronglyPredictable ℱ W) (hc : ∀ᵐ ω ∂P, Continuous (W · ω)) {Y : ℝ → ℝ≥0 → Ω → ℝ}
    (hYc : ∀ᵐ ω ∂P, Continuous fun x : ℝ × ℝ≥0 ↦ Y x.1 x.2 ω)
    (hY : ∀ a, IsItoIntegral ℱ P W (fun s ω ↦ (Ioi a).indicator 1 (W s ω)) (Y a)) :
    ∀ᵐ ω ∂P, ∀ t, (∀ a, 0 ≤ 2 * ((W t ω - a)⁺ - (0 - a)⁺ - Y a t ω)) ∧
      (timeMeasure t).map (W · ω) = volume.withDensity fun a ↦
        ENNReal.ofReal (2 * ((W t ω - a)⁺ - (0 - a)⁺ - Y a t ω)) := by
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hδ (n : ℕ) : 0 < δ n := Nat.one_div_pos_of_nat
  have hδ1 (n : ℕ) : δ n ≤ 1 := by
    simpa [δ] using Nat.one_div_le_one_div (α := ℝ) (Nat.zero_le n)
  have hocc : ∀ᵐ ω ∂P, ∀ p q : ℚ, p ≤ q → ∀ n t,
      ∫ s, (thickenedIndicator (hδ n) (Icc (p : ℝ) q) (W s ω) : ℝ) ∂timeMeasure t =
        ∫ a in Icc (p - 1 : ℝ) (q + 1), thickenedIndicator (hδ n) (Icc (p : ℝ) q) a *
          (2 * ((W t ω - a)⁺ - (0 - a)⁺ - Y a t ω)) := by
    refine ae_all_iff.2 fun p ↦ ae_all_iff.2 fun q ↦ ae_all_iff.2 fun hpq ↦ ae_all_iff.2 fun n ↦ ?_
    have hpq' : (p : ℝ) ≤ q := Rat.cast_le.2 hpq
    have hz (x : ℝ) (hx : x ∉ Icc (p - 1 : ℝ) (q + 1)) :
        (thickenedIndicator (hδ n) (Icc (p : ℝ) q) x : ℝ) = 0 := by
      exact coe_thickenedIndicator_Icc_eq_zero (hδ n) hpq' fun h ↦ hx
        ⟨by linarith [h.1, hδ1 n], by linarith [h.2, hδ1 n]⟩
    have hcd : (p - 1 : ℝ) ≤ q + 1 := by linarith
    exact ae_integral_comp_eq_setIntegral hW hp hc hYc hY
      (NNReal.continuous_coe.comp (thickenedIndicator (hδ n) _).continuous) hcd hz
  filter_upwards [hc, ae_continuous_density hc hYc, hocc] with ω hω hωL hωo t
  have hℓ := hωL.comp (Continuous.prodMk_right t)
  refine eq_withDensity_ofReal_of_forall_measureReal_Icc_rat hℓ fun p q hpq ↦
    measureReal_eq_setIntegral_of_thickenedIndicator isClosed_Icc
      (Icc_subset_Icc (sub_le_self _ zero_le_one) (le_add_of_nonneg_right zero_le_one))
      hℓ.integrableOn_Icc hδ tendsto_one_div_add_atTop_nhds_zero_nat fun n ↦ ?_
  exact (integral_map hω.aemeasurable (NNReal.continuous_coe.comp
    (thickenedIndicator (hδ n) _).continuous).aestronglyMeasurable).trans (hωo p q hpq n t)

/-- **Existence of the local time** of a predictable Brownian motion. The local time is given by
Tanaka's formula, from jointly continuous versions `Y a` of the stochastic integrals of the
indicators of the half-lines `(a, ∞)`. -/
private theorem isBrownianLocalTime_of_continuous (hW : IsFilteredPreBrownianReal ℱ W P)
    (hp : IsStronglyPredictable ℱ W) (hc : ∀ᵐ ω ∂P, Continuous (W · ω)) {Y : ℝ → ℝ≥0 → Ω → ℝ}
    (hYc : ∀ᵐ ω ∂P, Continuous fun x : ℝ × ℝ≥0 ↦ Y x.1 x.2 ω)
    (hY : ∀ a, IsItoIntegral ℱ P W (fun s ω ↦ (Ioi a).indicator 1 (W s ω)) (Y a)) :
    IsBrownianLocalTime P W fun t a ω ↦ 2 * ((W t ω - a)⁺ - (0 - a)⁺ - Y a t ω) := by
  have hLc := ae_continuous_density hc hYc
  have hdens := ae_map_timeMeasure_eq_withDensity hW hp hc hYc hY
  refine ⟨hLc, ?_, ?_, ?_⟩
  · filter_upwards [hc, hLc, hdens] with ω hωc hωL hω a s t hst
    refine le_of_withDensity_ofReal_le (μ := volume) (hωL.comp (Continuous.prodMk_right s))
      (hωL.comp (Continuous.prodMk_right t)) (hω t).1 ?_ a
    simp only [Function.comp_apply, ← (hω _).2]
    exact Measure.map_mono (timeMeasure_mono hst) hωc.measurable
  · filter_upwards [hLc, hdens] with ω hωL hω a
    refine ((hω 0).1 a).antisymm' ?_
    refine le_of_withDensity_ofReal_le (μ := volume) (hωL.comp (Continuous.prodMk_right 0))
      (continuous_const (y := (0 : ℝ))) (fun _ ↦ le_rfl) ?_ a
    simp only [Function.comp_apply, ← (hω _).2]
    simp
  · filter_upwards [hc, hLc, hdens] with ω hω hωL hωd t f hf
    have hm : Measurable fun a ↦ ENNReal.ofReal (2 * ((W t ω - a)⁺ - (0 - a)⁺ - Y a t ω)) :=
      (hωL.comp (Continuous.prodMk_right t)).measurable.ennreal_ofReal
    rw [← lintegral_map hf hω.measurable, (hωd t).2, lintegral_withDensity_eq_lintegral_mul _ hm hf]
    simp only [Pi.mul_apply, mul_comm]

/-! ### The local time -/

variable {B : ℝ≥0 → Ω → ℝ} {L : ℝ≥0 → ℝ → Ω → ℝ} {H I : ℝ≥0 → Ω → ℝ} {a : ℝ}

/-- The local time together with the positive-part formula for one choice of the stochastic
integrals. -/
private theorem exists_isBrownianLocalTime_posPart (hB : IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (B · ω)) :
    ∃ L, IsBrownianLocalTime P B L ∧ ∀ a, ∃ H I, IsItoIntegral ℱ P B H I ∧
      (∀ T, Function.uncurry H =ᵐ[(timeMeasure T).prod P]
        Function.uncurry fun s ω ↦ (Ioi a).indicator 1 (B s ω)) ∧
      ∀ᵐ ω ∂P, ∀ t, (B t ω - a)⁺ = (B 0 ω - a)⁺ + I t ω + L t a ω / 2 := by
  obtain ⟨W, hp, hWB, hW, hWeq⟩ := hB.exists_isStronglyPredictable_isBrownianReal_indist hc
  obtain ⟨Y, hYc, hY⟩ := exists_continuous_isItoIntegral_indicator hW hp hWB.cont
  refine ⟨_, (isBrownianLocalTime_of_continuous hW hp hWB.cont hYc hY).congr hWeq
    (ae_of_all _ fun _ _ _ ↦ rfl), fun a ↦ ⟨_, Y a,
    (hY a).congr_integrator hWeq.ae_eq_eval, fun T ↦ ?_, ?_⟩⟩
  · exact (ProbabilityTheory.Indistinguishable.uncurry_ae_eq_prod hWeq (timeMeasure T)).mono
      fun _ hz ↦ congrArg ((Ioi a).indicator 1) hz
  · filter_upwards [hWeq, hB.eval_zero_ae_eq_zero] with ω hω h0 t
    rw [hω t, h0]
    ring

/-- **Existence of Brownian local time.** Every real Brownian motion has a local time. By definition
the local time is almost surely jointly continuous in the time and the level. -/
theorem _root_.ProbabilityTheory.IsBrownianReal.exists_isBrownianLocalTime
    (hB : IsBrownianReal B P) : ∃ L, IsBrownianLocalTime P B L := by
  obtain ⟨W, hWm, hWc, -, hW, hWB⟩ := hB.exists_stronglyMeasurable_continuous_indist
  obtain ⟨L, hL, -⟩ := exists_isBrownianLocalTime_posPart
    (hW.toIsPreBrownianReal.isFilteredPreBrownianReal_natural hWm) (ae_of_all _ hWc)
  exact ⟨L, hL.congr hWB (ae_of_all _ fun _ _ _ ↦ rfl)⟩

namespace IsBrownianLocalTime

/-- **Tanaka's formula for the positive part.** For every local time `L` of a Brownian motion `B`
and every level `a`, almost surely for all times `t`,
`(B t - a)⁺ = (B 0 - a)⁺ + ∫₀ᵗ 1_{B > a} dB + L t a / 2`. -/
theorem ae_posPart_sub_eq (hL : IsBrownianLocalTime P B L) (hB : IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (B · ω)) (hI : IsItoIntegral ℱ P B H I)
    (hH : ∀ T, Function.uncurry H =ᵐ[(timeMeasure T).prod P]
      Function.uncurry fun s ω ↦ (Ioi a).indicator 1 (B s ω)) :
    ∀ᵐ ω ∂P, ∀ t, (B t ω - a)⁺ = (B 0 ω - a)⁺ + I t ω + L t a ω / 2 := by
  obtain ⟨L', hL', h⟩ := exists_isBrownianLocalTime_posPart hB hc
  obtain ⟨H', I', hI', hH', h⟩ := h a
  filter_upwards [hL.ae_eq hL', hI.indist_of_ae_eq hB (fun T ↦ (hH T).trans (hH' T).symm) hI', h]
    with ω hω hωI hωB t
  rw [hω, hωI, hωB]

end IsBrownianLocalTime

end TauCeti.Probability
