/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Probability.Distributions.Stable.LevyMeasure.SpectrallyPositiveStableTriplet
public import TauCeti.Probability.Moments.ExpNegRemainder
public import TauCeti.MeasureTheory.Function.LpSeminorm.Truncation
public import Mathlib.Topology.UrysohnsLemma
public import TauCeti.MeasureTheory.Function.TendstoInDistribution
public import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.TruncatedMoments
public import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Moments
public import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Norming
public import TauCeti.Probability.Distributions.Stable.Classification
public import TauCeti.Probability.InfinitelyDivisible.ScaledRoot
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
/-!
# Laplace asymptotics for normalized i.i.d. sums

Cutoff and truncation estimates and the fixed-scale Laplace expansion for sums of i.i.d. random
variables in a stable domain of attraction.

## Main results

* `ProbabilityTheory.iIndepFun.tendsto_natCast_mul_integral_expNegRemainder`: for `0 < y`,
  `n E[expNegRemainder y (X 0 / B n)] → y ^ α`, with `X 0` almost surely bounded below by some
  constant `m`. The truncated-moment limits used here live in
  `TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.TruncatedMoments`.
-/
public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology BoundedContinuousFunction
namespace TauCeti.Probability
/-- A continuous compactly supported separator equal to `1` on `[δ, M]` in absolute value and to
`0` near the origin. -/
private theorem exists_plateau_separator {δ M : ℝ} (hδ : 0 < δ) :
    ∃ χ : C(ℝ, ℝ), HasCompactSupport (χ : ℝ → ℝ) ∧
      (∀ r, 0 ≤ χ r ∧ χ r ≤ 1) ∧
      (∀ r, |r| < δ / 2 → χ r = 0) ∧
      (∀ r, δ ≤ |r| → |r| ≤ M → χ r = 1) := by
  let s : Set ℝ := Icc (-M) (-δ) ∪ Icc δ M
  let t : Set ℝ := Icc (-(δ / 2)) (δ / 2)
  have hs : IsCompact s := isCompact_Icc.union isCompact_Icc
  have ht : IsClosed t := isClosed_Icc
  have hdisj : Disjoint s t := by
    refine Set.disjoint_left.mpr fun r hr hrt => ?_
    simp only [s, t, Set.mem_union, Set.mem_Icc] at hr hrt
    rcases hr with ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩
    · linarith [hr1, hr2, hrt.1, hrt.2, hδ]
    · linarith [hr1, hr2, hrt.1, hrt.2, hδ]
  obtain ⟨χ, h1, h0, hcs, h01⟩ :=
    exists_continuous_one_zero_of_isCompact (X := ℝ) hs ht hdisj
  refine ⟨χ, hcs, fun r => ?_, fun r hr => ?_, fun r hδr hrM => ?_⟩
  · simpa using h01 r
  · apply h0
    exact abs_le.mp hr.le
  · apply h1
    rcases le_or_gt 0 r with hr0 | hrneg
    · right
      have habs : |r| = r := abs_of_nonneg hr0
      have hδr' : δ ≤ r := by rwa [habs] at hδr
      have hrM' : r ≤ M := by rwa [habs] at hrM
      exact ⟨hδr', hrM'⟩
    · left
      have habs : |r| = -r := abs_of_neg hrneg
      have hδr' : δ ≤ -r := by rwa [habs] at hδr
      have hrM' : -r ≤ M := by rwa [habs] at hrM
      exact ⟨by linarith [hrM'], by linarith [hδr']⟩
/-- The product of the exponential remainder and a compactly supported cutoff is bounded. -/
private theorem expNegRemainder_mul_cutoff_bounded {y : ℝ} {χ : C(ℝ, ℝ)}
    (hχcs : HasCompactSupport (χ : ℝ → ℝ)) :
    ∃ C : ℝ, ∀ r : ℝ, |expNegRemainder y r * χ r| ≤ C := by
  let f : ℝ → ℝ := fun r => expNegRemainder y r * χ r
  have hcont : Continuous f := (continuous_expNegRemainder y).mul χ.continuous
  have hcs : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact hχcs ?_
    intro r hr
    exact subset_tsupport (χ : ℝ → ℝ) fun hχ0 => hr (by simp [f, hχ0])
  have hcont_abs : Continuous (fun r : ℝ => |f r|) := hcont.abs
  have hcs_abs : HasCompactSupport (fun r : ℝ => |f r|) := hcs.abs
  obtain ⟨C, hC⟩ := hcont_abs.bounded_above_of_compact_support hcs_abs
  exact ⟨C, fun r => by simpa [f, Real.norm_eq_abs] using hC r⟩
end TauCeti.Probability
namespace ProbabilityTheory.iIndepFun
open TauCeti TauCeti.Probability
/-- Cutoff-regularized Laplace integrals converge to the corresponding Lévy-measure integral. -/
private theorem tendsto_natCast_mul_integral_expNegRemainder_mul_cutoff {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {α : ℝ}
    (hα : α ∈ Ioo 1 2)
    [IsProbabilityMeasure (stableMeasure α 1 (stableScale α) (stableLocation α))]
    {B : ℕ → ℝ}
    (hconv : TendstoInDistribution (fun n ω => (∑ i ∈ Finset.range n, X i ω) / B n) atTop id
      (fun _ : ℕ => P) (stableMeasure α 1 (stableScale α) (stableLocation α))) {y δ : ℝ}
    (hδ : 0 < δ) (χ : C(ℝ, ℝ)) (hχcs : HasCompactSupport (χ : ℝ → ℝ))
    (hχ0 : ∀ r, |r| < δ / 2 → χ r = 0) :
    Tendsto (fun n : ℕ => n * ∫ ω, expNegRemainder y (X 0 ω / B n) *
      χ (X 0 ω / B n) ∂P) atTop
      (𝓝 (∫ r, expNegRemainder y r * χ r
        ∂(spectrallyPositiveStableTriplet α hα).levyMeasure)) := by
  let Q := stableMeasure α 1 (stableScale α) (stableLocation α)
  let T := spectrallyPositiveStableTriplet α hα
  have hQprob : IsProbabilityMeasure Q := by
    simpa only [Q] using
      (isStableLawWithIndex_spectrallyPositiveStableMeasure hα).isProbabilityMeasure
  let : IsProbabilityMeasure Q := hQprob
  have hX : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  have hT := hasLevyTriplet_spectrallyPositiveStableTriplet hα
  let ρ : ℕ → Measure ℝ := fun n =>
    (P.map (X 0)).map fun x => (x - (0 : ℝ) / n) / B n
  have hconv_zero : TendstoInDistribution (fun n ω => (∑ i ∈ Finset.range n, X i ω - (0 : ℝ)) / B n)
    atTop id (fun _ => P) Q := by
    simpa only [Q, sub_zero] using hconv
  have hrows := (hindep.tendstoInDistribution_sum_range_sub_div_iff_iid hident (ν := Q) (a := B) (b
    := fun _ => (0 : ℝ))).1 hconv_zero
  have hρprob (n : ℕ) : IsProbabilityMeasure (ρ n) := by unfold ρ; infer_instance
  have hav : TendstoAwayFromZero (fun n : ℕ => (n : ℝ≥0∞) • ρ n) T.levyMeasure :=
    hrows.tendstoAwayFromZero_of_iid tendsto_id hT
  -- Stage 1: rescaled laws and their vague convergence away from zero.
  let f : ℝ → ℝ := fun r => expNegRemainder y r * χ r
  have hcont : Continuous f := by
    exact (continuous_expNegRemainder y).mul χ.continuous
  obtain ⟨C, hC⟩ := expNegRemainder_mul_cutoff_bounded (y := y) hχcs
  have hvan : ∀ r, |r| < δ / 2 → f r = 0 := by
    intro r hr; simp [f, hχ0 r hr]
  have hfin := hav.tendsto_integral (f := f) hcont hC (half_pos hδ) hvan
  -- Stage 2: identify the rescaled integral with the sample integral.
  have hmap : Tendsto (fun n : ℕ => n * ∫ ω, f (X 0 ω / B n) ∂P) atTop (𝓝 (∫ r, f r ∂T.levyMeasure))
    := by
    refine hfin.congr' ?_
    filter_upwards with n; rw [integral_smul_measure, ENNReal.toReal_natCast, smul_eq_mul]; congr 1
    have hint_eq : (∫ r, f r ∂ρ n) = ∫ ω, f (X 0 ω / B n) ∂P := by
      dsimp only [ρ]
      rw [integral_map (by fun_prop : Measurable fun x : ℝ => (x - (0 : ℝ) / n) / B n).aemeasurable
        hcont.measurable.aestronglyMeasurable]
      rw [integral_map hX]
      · refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        simp [div_eq_mul_inv]
      · exact (hcont.measurable.comp (by fun_prop : Measurable fun x : ℝ => (x - (0 : ℝ) / n) / B
        n)).aestronglyMeasurable
    rw [hint_eq]
  simpa only [f] using hmap
end ProbabilityTheory.iIndepFun
namespace TauCeti.Probability
private theorem neg_le_div_of_lower_bound {x b m M : ℝ} (hlow : m ≤ x) (hb0 : 0 < b)
    (hb1 : 1 ≤ b) (hM1 : 1 < M) (hMlow : -M ≤ m) : -M ≤ x / b := by
  have h2 : m / b ≤ x / b := div_le_div_of_nonneg_right hlow hb0.le
  have hmdiv : -M ≤ m / b := by
    by_cases hm : 0 ≤ m
    · have : 0 ≤ m / b := div_nonneg hm hb0.le
      linarith [hM1]
    · have hmneg : m ≤ 0 := le_of_not_ge hm
      have hbinv : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb1
      have hmul : m ≤ m * b⁻¹ := by
        simpa using mul_le_mul_of_nonpos_left hbinv hmneg
      have hdiv : m / b = m * b⁻¹ := div_eq_mul_inv _ _
      rw [hdiv]; linarith
  linarith
/-- The large-jump integral of `X 0 / B n` is `X 0 / B n` minus its truncation at `M * B n`. -/
private theorem ae_div_mul_indicator_eq_sub_truncate_div {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {B : ℕ → ℝ} {m M : ℝ}
    (hlower : ∀ᵐ ω ∂P, m ≤ X 0 ω) {n : ℕ} (hn : 1 ≤ B n) (hM1 : 1 < M) (hMlow : -M ≤ m) :
    (fun ω : Ω => (X 0 ω / B n) *
        ((Ioi M).indicator (fun _ => (1 : ℝ)) (X 0 ω / B n))) =ᵐ[P]
      fun ω : Ω => X 0 ω / B n - Real.truncate (M * B n) (X 0 ω) / B n := by
  have hMpos : 0 < M := lt_trans zero_lt_one hM1
  have hBpos : 0 < B n := lt_of_lt_of_le zero_lt_one hn
  filter_upwards [hlower] with ω hlow
  have hRlow : -M ≤ X 0 ω / B n :=
    neg_le_div_of_lower_bound hlow hBpos hn hM1 hMlow
  by_cases hgt : M < X 0 ω / B n
  · have hXeq : (X 0 ω / B n) * B n = X 0 ω := by field_simp [hBpos.ne']
    have hXpos : 0 < X 0 ω := by
      have hq : 0 < X 0 ω / B n := lt_trans hMpos hgt
      have hm := mul_pos hq hBpos
      rwa [hXeq] at hm
    have htr0 : Real.truncate (M * B n) (X 0 ω) = 0 := by
      apply Real.truncate_of_lt_abs
      rw [abs_of_pos hXpos]; have hm := mul_lt_mul_of_pos_right hgt hBpos; rwa [hXeq] at hm
    rw [indicator_of_mem (mem_Ioi.mpr hgt), htr0]; simp
  · have hle : X 0 ω / B n ≤ M := le_of_not_gt hgt
    have htrX : Real.truncate (M * B n) (X 0 ω) = X 0 ω := by
      apply Real.truncate_of_abs_le
      have hRabs : |X 0 ω / B n| ≤ M := abs_le.mpr ⟨hRlow, hle⟩
      calc |X 0 ω| = |(X 0 ω / B n) * B n| := by field_simp [hBpos.ne']
        _ = |X 0 ω / B n| * B n := by rw [abs_mul, abs_of_pos hBpos]
        _ ≤ M * B n := mul_le_mul_of_nonneg_right hRabs hBpos.le
    rw [indicator_of_notMem (by simpa [mem_Ioi] using hgt), htrX]; simp
/-- Far-jump truncation limit: `n` times the integral of `(X 0 / B n)` over its large values
converges to the tail first moment of the stable Lévy measure. -/
private theorem expNegRemainder_far_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hX0int : Integrable (X 0) P)
    (hmean : ∫ ω, X 0 ω ∂P = 0) {m : ℝ} (hlower : ∀ᵐ ω ∂P, m ≤ X 0 ω) {α : ℝ} (hα : α ∈ Ioo 1 2)
    [IsProbabilityMeasure (stableMeasure α 1 (stableScale α) (stableLocation α))]
    {B : ℕ → ℝ} (hBtop : Tendsto B atTop atTop)
    (hconv : TendstoInDistribution (fun n ω => (∑ i ∈ Finset.range n, X i ω) / B n) atTop id
      (fun _ : ℕ => P) (stableMeasure α 1 (stableScale α) (stableLocation α))) {M : ℝ}
    (hM1 : 1 < M) (hMlow : -M ≤ m) :
    Tendsto (fun n : ℕ => n * ∫ ω, (X 0 ω / B n) *
      ((Ioi M).indicator (fun _ => (1 : ℝ)) (X 0 ω / B n)) ∂P) atTop
      (𝓝 (∫ r in Ioi M, r ∂(spectrallyPositiveStableTriplet α hα).levyMeasure)) := by
  -- Stage 1: collect the truncation and moment limits from the general truncated-moment theorem.
  have hMpos : 0 < M := lt_trans zero_lt_one hM1
  have hB : ∀ᶠ n : ℕ in atTop, 0 < B n := hBtop.eventually_gt_atTop 0
  have hX : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  have hB1 : ∀ᶠ n : ℕ in atTop, 1 ≤ B n := hBtop.eventually (eventually_ge_atTop 1)
  let Q := stableMeasure α 1 (stableScale α) (stableLocation α)
  have hQstable : IsStableLaw Q := by
    simpa only [Q] using (isStableLawWithIndex_spectrallyPositiveStableMeasure hα).isStableLaw
  have hT := hasLevyTriplet_spectrallyPositiveStableTriplet hα
  have htruncM : Tendsto (fun n : ℕ => n * ∫ ω, Real.truncate (M * B n) (X 0 ω) / B n ∂P) atTop
      (𝓝 (M * ((spectrallyPositiveStableTriplet α hα).mapAffine
        (ne_of_gt (inv_pos.mpr hMpos)) 0).drift)) := by
    simpa only [Q] using
      (ProbabilityTheory.iIndepFun.tendsto_natCast_mul_integral_truncate_div hindep hident hQstable
        hT hB hconv hMpos)
  have hclosed := mul_mapAffine_drift_spectrallyPositiveStableTriplet hα hMpos
  have hlim_eq : -(M * ((spectrallyPositiveStableTriplet α hα).mapAffine
      (ne_of_gt (inv_pos.mpr hMpos)) 0).drift) =
      ∫ r in Ioi M, r ∂(spectrallyPositiveStableTriplet α hα).levyMeasure := by
    rw [hclosed]; ring
  rw [← hlim_eq]
  -- Stage 2: rewrite the large-jump integral using the a.e. truncation identity.
  refine htruncM.neg.congr' ?_
  filter_upwards [hB1] with n hn
  have hae := ae_div_mul_indicator_eq_sub_truncate_div (X := X) (B := B) hlower hn hM1 hMlow
  have hRint : Integrable (fun ω : Ω => X 0 ω / B n) P :=
    hX0int.div_const _
  have htrunc_int : Integrable (fun ω : Ω => Real.truncate (M * B n) (X 0 ω) / B n) P :=
    ((hX.memLp_truncate_comp (M * B n) 2).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).div_const _
  -- Stage 3: evaluate the integral by linearity and centeredness.
  have hval : (∫ ω : Ω, (X 0 ω / B n) * (Ioi M).indicator (fun _ => (1 : ℝ)) (X 0 ω / B n) ∂P) =
      -∫ ω : Ω, Real.truncate (M * B n) (X 0 ω) / B n ∂P := by
    rw [integral_congr_ae hae, integral_sub hRint htrunc_int]
    have hRzero : (∫ ω : Ω, X 0 ω / B n ∂P) = 0 := by rw [integral_div, hmean, zero_div]
    rw [hRzero, zero_sub]
  rw [hval]; ring
private theorem abs_expNegRemainder_sub_mul_cutoff_le {y δ M r : ℝ} (hy : 0 < y)
    (hδ1 : δ ≤ 1) (hM1 : 1 < M) (hyδ : y * δ ≤ 1) (hrlow : -M ≤ r)
    (χ : C(ℝ, ℝ)) (hχ01 : ∀ r, 0 ≤ χ r ∧ χ r ≤ 1)
    (hχplateau : ∀ r, δ ≤ |r| → |r| ≤ M → χ r = 1) :
    |expNegRemainder y r - expNegRemainder y r * χ r| ≤
      y ^ 2 * ((Icc (-δ) δ).indicator (fun r : ℝ => r ^ 2) r) +
        y * ((Ioi M).indicator (fun r : ℝ => r) r) := by
  let Nδ : ℝ → ℝ := (Icc (-δ) δ).indicator (fun r : ℝ => r ^ 2)
  let Ftail : ℝ → ℝ := (Ioi M).indicator (fun r : ℝ => r)
  change |expNegRemainder y r - expNegRemainder y r * χ r| ≤
    y ^ 2 * Nδ r + y * Ftail r
  have hfact : expNegRemainder y r - expNegRemainder y r * χ r =
      expNegRemainder y r * (1 - χ r) := by ring
  -- Case 1: near the origin, use the quadratic bound and the cutoff bound.
  by_cases hnear : |r| ≤ δ
  · have hyR : |y * r| ≤ 1 := by
      rw [abs_mul, abs_of_pos hy]
      calc y * |r| ≤ y * δ := mul_le_mul_of_nonneg_left hnear hy.le
        _ ≤ 1 := hyδ
    have hphi : |expNegRemainder y r| ≤ y ^ 2 * r ^ 2 :=
      abs_expNegRemainder_le hyR
    have hN : Nδ r = r ^ 2 := by
      unfold Nδ
      have hmem : r ∈ Icc (-δ) δ := abs_le.mp hnear
      rw [indicator_of_mem hmem]
    have hF0 : Ftail r = 0 := by
      unfold Ftail
      have hnot : r ∉ Ioi M := by
        simp only [mem_Ioi, not_lt]
        have hδM : δ ≤ M := by linarith [hδ1, hM1]
        linarith [le_abs_self r, hnear, hδM]
      rw [indicator_of_notMem hnot]
    have hcabs : |1 - χ r| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (hχ01 r).2)]
      linarith [(hχ01 r).1]
    rw [hfact, abs_mul, hN, hF0, mul_zero, add_zero]
    have hmul := mul_le_mul hphi hcabs (abs_nonneg (1 - χ r))
      (mul_nonneg (sq_nonneg y) (sq_nonneg r))
    simpa only [mul_one] using hmul
  · have hδle : δ < |r| := lt_of_not_ge hnear
    -- Case 2: on the plateau the cutoff is `1`, so the difference vanishes.
    by_cases hmid : |r| ≤ M
    · have hc1 : χ r = 1 := hχplateau r hδle.le hmid
      have hN0 : Nδ r = 0 := by
        unfold Nδ
        have hnot : r ∉ Icc (-δ) δ := fun hmem => hnear (abs_le.mpr ⟨hmem.1, hmem.2⟩)
        rw [indicator_of_notMem hnot]
      have hF0 : Ftail r = 0 := by
        unfold Ftail
        have hnot : r ∉ Ioi M := by simp only [mem_Ioi, not_lt]; linarith [hmid, le_abs_self r]
        rw [indicator_of_notMem hnot]
      rw [hc1, mul_one, sub_self, abs_zero, hN0, hF0, mul_zero, mul_zero, add_zero]
    · -- Case 3: in the far tail use the linear bound `expNegRemainder ≤ y * r`.
      have hfarM : M < |r| := lt_of_not_ge hmid
      have hrpos : 0 < r := by
        by_contra hnot
        have hle : r ≤ 0 := le_of_not_gt hnot
        rw [abs_of_nonpos hle] at hfarM; linarith [hM1, hrlow]
      have hF : Ftail r = r := by
        unfold Ftail; rw [indicator_of_mem (mem_Ioi.mpr (by rwa [abs_of_pos hrpos] at hfarM))]
      have hN0 : Nδ r = 0 := by
        unfold Nδ
        have hnot : r ∉ Icc (-δ) δ := by
          intro hmem; have habs := abs_le.mpr ⟨hmem.1, hmem.2⟩; linarith [hδ1, hM1, hfarM]
        rw [indicator_of_notMem hnot]
      have hphi_nonneg : 0 ≤ expNegRemainder y r := expNegRemainder_nonneg y r
      have hphi_le : expNegRemainder y r ≤ y * r :=
        expNegRemainder_le_mul (mul_nonneg hy.le hrpos.le)
      have hcabs : |1 - χ r| ≤ 1 := by
        rw [abs_of_nonneg (sub_nonneg.mpr (hχ01 r).2)]
        linarith [(hχ01 r).1]
      rw [hfact, abs_mul, hN0, hF]; simp only [mul_zero, zero_add]
      rw [abs_of_nonneg hphi_nonneg]
      have hmul := mul_le_mul hphi_le hcabs (abs_nonneg _) (mul_nonneg hy.le hrpos.le)
      nlinarith [hmul]
private theorem expNegRemainder_T_point_bound {α : ℝ} (hα : α ∈ Ioo 1 2) {y δ M : ℝ} (hy : 0 < y)
    (hδ1 : δ ≤ 1) (hM1 : 1 < M) (hyδ : y * δ ≤ 1)
    (χ : C(ℝ, ℝ)) (hχ01 : ∀ r, 0 ≤ χ r ∧ χ r ≤ 1)
    (hχplateau : ∀ r, δ ≤ |r| → |r| ≤ M → χ r = 1) :
    ∀ᵐ r ∂(spectrallyPositiveStableTriplet α hα).levyMeasure,
      |expNegRemainder y r - expNegRemainder y r * χ r| ≤
        y ^ 2 * ((Icc (-δ) δ).indicator (fun r : ℝ => r ^ 2) r) +
          y * ((Ioi M).indicator (fun r : ℝ => r) r) := by
  filter_upwards [ae_nonneg_levyMeasure_spectrallyPositiveStableTriplet hα] with r hr
  exact abs_expNegRemainder_sub_mul_cutoff_le hy hδ1 hM1 hyδ (by linarith [hM1]) χ hχ01
    hχplateau
private theorem expNegRemainder_P_point_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : ℕ → Ω → ℝ} {B : ℕ → ℝ} {m : ℝ} (hlower : ∀ᵐ ω ∂P, m ≤ X 0 ω) {y δ M : ℝ} (hy : 0 < y)
  (hδ1 : δ ≤ 1) (hM1 : 1 < M) (hMlow : -M ≤ m) (hyδ : y * δ ≤ 1) {n : ℕ}
  (hn : 1 ≤ B n) (χ : C(ℝ, ℝ)) (hχ01 : ∀ r, 0 ≤ χ r ∧ χ r ≤ 1)
  (hχplateau : ∀ r, δ ≤ |r| → |r| ≤ M → χ r = 1) : ∀ᵐ ω ∂P,
      |expNegRemainder y (X 0 ω / B n) - expNegRemainder y (X 0 ω / B n) *
        χ (X 0 ω / B n)| ≤
      y ^ 2 * (Real.truncate (δ * B n) (X 0 ω) / B n) ^ 2 +
        y * ((X 0 ω / B n) * (Ioi M).indicator (fun _ => (1 : ℝ)) (X 0 ω / B n)) := by
  filter_upwards [hlower] with ω hlow
  have hBpos : 0 < B n := lt_of_lt_of_le zero_lt_one hn
  have hRlow : -M ≤ X 0 ω / B n := neg_le_div_of_lower_bound hlow hBpos hn hM1 hMlow
  have hscalar := abs_expNegRemainder_sub_mul_cutoff_le hy hδ1 hM1 hyδ hRlow χ hχ01
    hχplateau
  have htrunc : Real.truncate (δ * B n) (X 0 ω) / B n =
      Real.truncate δ (X 0 ω / B n) := by
    have hX : X 0 ω = B n * (X 0 ω / B n) := by field_simp [hBpos.ne']
    rw [hX, Real.truncate_mul, abs_of_pos hBpos,
      show δ * B n / B n = δ by field_simp [hBpos.ne']]
    field_simp [hBpos.ne']
  have hnear_eq : ((Icc (-δ) δ).indicator (fun r : ℝ => r ^ 2) (X 0 ω / B n)) =
      (Real.truncate (δ * B n) (X 0 ω) / B n) ^ 2 := by
    rw [htrunc, Real.truncate_def]
    by_cases hmem : X 0 ω / B n ∈ Icc (-δ) δ <;> simp [hmem]
  have hfar_eq : ((Ioi M).indicator (fun r : ℝ => r) (X 0 ω / B n)) =
      (X 0 ω / B n) * ((Ioi M).indicator (fun _ : ℝ => (1 : ℝ)) (X 0 ω / B n)) := by
    by_cases hmem : X 0 ω / B n ∈ Ioi M <;> simp [hmem]
  simpa only [hnear_eq, hfar_eq] using hscalar
private theorem abs_integral_expNegRemainder_sub_mul_cutoff_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {R N F : Ω → ℝ} {y : ℝ} (χ : C(ℝ, ℝ))
    (hφ_int : Integrable (fun x => expNegRemainder y (R x)) μ)
    (hcut_int : Integrable (fun x => expNegRemainder y (R x) * χ (R x)) μ)
    (hN_int : Integrable N μ) (hF_int : Integrable F μ)
    (hpoint : ∀ᵐ x ∂μ, |expNegRemainder y (R x) -
      expNegRemainder y (R x) * χ (R x)| ≤ y ^ 2 * N x + y * F x) :
    |(∫ x, expNegRemainder y (R x) ∂μ) -
        ∫ x, expNegRemainder y (R x) * χ (R x) ∂μ| ≤
      y ^ 2 * (∫ x, N x ∂μ) + y * (∫ x, F x ∂μ) := by
  rw [← integral_sub hφ_int hcut_int]
  have hrhs : Integrable (fun x => y ^ 2 * N x + y * F x) μ :=
    (hN_int.const_mul (y ^ 2)).add (hF_int.const_mul y)
  have hle := norm_integral_le_of_norm_le
    (f := fun x => expNegRemainder y (R x) - expNegRemainder y (R x) * χ (R x)) hrhs (by
      filter_upwards [hpoint] with x hx
      simpa only [Real.norm_eq_abs] using hx)
  rw [integral_add (hN_int.const_mul (y ^ 2)) (hF_int.const_mul y), integral_const_mul,
    integral_const_mul] at hle
  simpa only [Real.norm_eq_abs] using hle
private theorem expNegRemainder_T_int_bound {α : ℝ} (hα : α ∈ Ioo 1 2) {y δ M : ℝ} (hy : 0 < y)
    (hδ1 : δ ≤ 1) (hM1 : 1 < M) (hyδ : y * δ ≤ 1)
    (χ : C(ℝ, ℝ)) (hχ01 : ∀ r, 0 ≤ χ r ∧ χ r ≤ 1)
    (hχplateau : ∀ r, δ ≤ |r| → |r| ≤ M → χ r = 1) :
    |(∫ r : ℝ, expNegRemainder y r ∂(spectrallyPositiveStableTriplet α hα).levyMeasure) -
      ∫ r : ℝ, expNegRemainder y r * χ r
        ∂(spectrallyPositiveStableTriplet α hα).levyMeasure| ≤
      y ^ 2 * (∫ r in Icc (-δ) δ, r ^ 2 ∂(spectrallyPositiveStableTriplet α hα).levyMeasure) +
        y * (∫ r in Ioi M, r ∂(spectrallyPositiveStableTriplet α hα).levyMeasure) := by
  let T := spectrallyPositiveStableTriplet α hα
  let Nδ : ℝ → ℝ := (Icc (-δ) δ).indicator (fun r : ℝ => r ^ 2)
  let Ftail : ℝ → ℝ := (Ioi M).indicator (fun r : ℝ => r)
  have hφ_int : Integrable (expNegRemainder y) T.levyMeasure := by
    have h := integrable_expNegRemainder_spectrallyPositiveStableTriplet hα hy.le
    simpa only [T] using h
  have hcut_int : Integrable (fun r => expNegRemainder y r * χ r) T.levyMeasure := by
    refine hφ_int.mul_bdd (c := 1) χ.continuous.measurable.aestronglyMeasurable ?_
    filter_upwards with r
    rw [Real.norm_eq_abs, abs_of_nonneg (hχ01 r).1]
    exact (hχ01 r).2
  have hN_int : Integrable Nδ T.levyMeasure := by
    have hbase : IntegrableOn (fun r : ℝ => r ^ 2) (Icc (-1 : ℝ) 1) T.levyMeasure :=
      (integrable_indicator_iff measurableSet_Icc).1 T.integrable_indicator_sq
    have hsub : IntegrableOn (fun r : ℝ => r ^ 2) (Icc (-δ) δ) T.levyMeasure :=
      hbase.mono_set (Icc_subset_Icc (by linarith : (-1 : ℝ) ≤ -δ) hδ1)
    exact (integrable_indicator_iff measurableSet_Icc).2 hsub
  have hFtail_int : Integrable Ftail T.levyMeasure := by
    have hI : IntegrableOn (fun r : ℝ => r) (Ioi (1 : ℝ)) T.levyMeasure :=
      integrableOn_id_spectrallyPositiveStableTriplet_Ioi hα one_pos
    have hsub : IntegrableOn (fun r : ℝ => r) (Ioi M) T.levyMeasure :=
      hI.mono_set (Ioi_subset_Ioi (le_of_lt hM1))
    exact (integrable_indicator_iff measurableSet_Ioi).2 hsub
  have hT_point : ∀ᵐ r ∂T.levyMeasure,
      |expNegRemainder y r - expNegRemainder y r * χ r| ≤
        y ^ 2 * Nδ r + y * Ftail r := by
    have h := expNegRemainder_T_point_bound hα hy hδ1 hM1 hyδ χ hχ01 hχplateau
    simpa only [T, Nδ, Ftail] using h
  have hN_eq : (∫ r, Nδ r ∂T.levyMeasure) = (∫ r in Icc (-δ) δ, r ^ 2 ∂T.levyMeasure) := by
    simpa only [Nδ] using integral_indicator (μ := T.levyMeasure) (f := fun r : ℝ => r ^ 2)
      measurableSet_Icc
  have hF_eq : (∫ r, Ftail r ∂T.levyMeasure) = (∫ r in Ioi M, r ∂T.levyMeasure) := by
    simpa only [Ftail] using integral_indicator (μ := T.levyMeasure) (f := fun r : ℝ => r)
      measurableSet_Ioi
  have h := abs_integral_expNegRemainder_sub_mul_cutoff_le (μ := T.levyMeasure)
    (R := fun r : ℝ => r) (N := Nδ) (F := Ftail) (y := y) χ hφ_int hcut_int hN_int hFtail_int
    (by simpa only [T] using hT_point)
  rw [hN_eq, hF_eq] at h
  simpa only [T, id_eq] using h
private theorem expNegRemainder_P_abs_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX0int : Integrable (X 0) P)
  {m : ℝ} (hlower : ∀ᵐ ω ∂P, m ≤ X 0 ω) {B : ℕ → ℝ} {y δ M : ℝ} (hy : 0 < y)
  (hδ1 : δ ≤ 1) (hM1 : 1 < M) (hMlow : -M ≤ m) (hyδ : y * δ ≤ 1) {n : ℕ}
  (hn : 1 ≤ B n) (χ : C(ℝ, ℝ)) (hχ01 : ∀ r, 0 ≤ χ r ∧ χ r ≤ 1)
  (hχplateau : ∀ r, δ ≤ |r| → |r| ≤ M → χ r = 1) :
  |(∫ ω : Ω, expNegRemainder y (X 0 ω / B n) ∂P) -
      ∫ ω : Ω, expNegRemainder y (X 0 ω / B n) * χ (X 0 ω / B n) ∂P| ≤
    y ^ 2 * (∫ ω : Ω, (Real.truncate (δ * B n) (X 0 ω) / B n) ^ 2 ∂P) +
      y * (∫ ω : Ω, (X 0 ω / B n) * ((Ioi M).indicator (fun _ => (1 : ℝ))
        (X 0 ω / B n)) ∂P) := by
  have hX : AEMeasurable (X 0) P := hX0int.aemeasurable
  have hBpos : 0 < B n := lt_of_lt_of_le zero_lt_one hn
  have hφR_int : Integrable (fun ω : Ω => expNegRemainder y (X 0 ω / B n)) P :=
    (hX0int.div_const (B n)).expNegRemainder_comp (b := m / B n)
      (hlower.mono fun ω h => div_le_div_of_nonneg_right h hBpos.le) hy.le
  have hcut_int : Integrable (fun ω : Ω => expNegRemainder y (X 0 ω / B n) *
      χ (X 0 ω / B n)) P := by
    refine hφR_int.mul_bdd (c := 1) ?_ ?_
    · exact (χ.continuous.measurable.comp_aemeasurable (hX.div_const (B n))).aestronglyMeasurable
    · filter_upwards with ω
      rw [Real.norm_eq_abs, abs_of_nonneg (hχ01 (X 0 ω / B n)).1]
      exact (hχ01 (X 0 ω / B n)).2
  have hnearR_int : Integrable (fun ω : Ω => (Real.truncate (δ * B n) (X 0 ω) / B n) ^ 2) P :=
    ((hX.memLp_truncate_comp (δ * B n) 2).mul_const (B n)⁻¹).integrable_sq
  have hfarR_int : Integrable (fun ω : Ω => (X 0 ω / B n) * ((Ioi M).indicator (fun _ => (1
    : ℝ)) (X 0 ω / B n))) P := by
    have hset : NullMeasurableSet ((fun ω : Ω => X 0 ω / B n) ⁻¹' Ioi M) P :=
      (hX.div_const (B n)).nullMeasurableSet_preimage measurableSet_Ioi
    have hR_int : Integrable (fun ω : Ω => X 0 ω / B n) P := hX0int.div_const _
    refine (hR_int.indicator₀ hset).congr (Eventually.of_forall fun ω => ?_)
    by_cases hmem : X 0 ω / B n ∈ Ioi M <;> simp [hmem]
  have hP_point_ae := expNegRemainder_P_point_bound (X := X) (B := B) hlower hy hδ1 hM1 hMlow
    hyδ hn χ hχ01 hχplateau
  have h := abs_integral_expNegRemainder_sub_mul_cutoff_le (μ := P)
    (R := fun ω : Ω => X 0 ω / B n)
    (N := fun ω : Ω => (Real.truncate (δ * B n) (X 0 ω) / B n) ^ 2)
    (F := fun ω : Ω => (X 0 ω / B n) * ((Ioi M).indicator (fun _ => (1 : ℝ)) (X 0 ω / B n)))
    (y := y) χ hφR_int hcut_int hnearR_int hfarR_int hP_point_ae
  simpa only [Pi.sub_apply] using h
private theorem expNegRemainder_exists_good_parameters {α : ℝ} (hα : α ∈ Ioo 1 2) {m : ℝ} {y : ℝ}
    (hy : 0 < y) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ M : ℝ, 0 < δ ∧ y * δ ≤ 1 ∧ δ ≤ 1 ∧ 1 < M ∧ -M ≤ m ∧
      2 * y ^ 2 * (∫ r in Icc (-δ) δ, r ^ 2
        ∂(spectrallyPositiveStableTriplet α hα).levyMeasure) < ε / 8 ∧
      y * (|∫ r in Ioi M, r ∂(spectrallyPositiveStableTriplet α hα).levyMeasure| +
        (∫ r in Ioi M, r ∂(spectrallyPositiveStableTriplet α hα).levyMeasure)) < ε / 8 := by
  let T := spectrallyPositiveStableTriplet α hα
  let L2 : ℝ → ℝ := fun δ => ∫ r in Icc (-δ) δ, r ^ 2 ∂T.levyMeasure
  let Ltail : ℝ → ℝ := fun M => ∫ r in Ioi M, r ∂T.levyMeasure
  have hsec_zero := LevyTriplet.tendsto_integral_sq_levyMeasure_Icc_zero T
  have htail_zero : Tendsto (fun M : ℝ => ∫ r in Ioi M, r ∂T.levyMeasure) atTop (𝓝 0) := by
    have h := tendsto_integral_Ioi_zero (μ := T.levyMeasure) (f := fun r : ℝ => r) tendsto_id
    simpa only [id_eq, T] using h
  have hL2lim : Tendsto (fun δ => 2 * y ^ 2 * L2 δ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have := (hsec_zero.const_mul (2 * y ^ 2))
    simpa [L2, T] using this
  have hLtail_lim : Tendsto Ltail atTop (𝓝 0) := by simpa [Ltail] using htail_zero
  have hδevent : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ ∧ y * δ ≤ 1 ∧ δ ≤ 1 ∧ 2 * y ^ 2 * L2 δ < ε / 8 :=
    by
    have h1 : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 2 * y ^ 2 * L2 δ < ε / 8 :=
      hL2lim.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / 8 by linarith))
    have h2 : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), δ < 1 / y :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).eventually
        (eventually_lt_nhds (one_div_pos.mpr hy))
    have h3 : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), δ ≤ 1 :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).eventually (eventually_le_nhds zero_lt_one)
    filter_upwards [self_mem_nhdsWithin, h1, h2, h3] with δ hδpos hlt hdy hd1
    refine ⟨hδpos, ?_, hd1, hlt⟩
    have hlt1 : y * δ < 1 := by
      have hmul := mul_lt_mul_of_pos_left hdy hy
      have hyinv : y * (1 / y) = 1 := by field_simp [hy.ne']
      rwa [hyinv] at hmul
    exact hlt1.le
  have hMevent : ∀ᶠ M : ℝ in atTop,
      1 < M ∧ -M ≤ m ∧ y * (|Ltail M| + Ltail M) < ε / 8 := by
    have h1 : ∀ᶠ M : ℝ in atTop, y * (|Ltail M| + Ltail M) < ε / 8 := by
      have hsum : Tendsto (fun M => y * (|Ltail M| + Ltail M)) atTop (𝓝 0) := by
        have h := (hLtail_lim.abs.add hLtail_lim).const_mul y
        simpa using h
      exact hsum.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / 8 by linarith))
    have hMgt : ∀ᶠ M : ℝ in atTop, 1 < M ∧ -M ≤ m := by
      filter_upwards [eventually_gt_atTop (max 1 (-m))] with M hM
      exact ⟨lt_of_le_of_lt (le_max_left _ _) hM,
        by have : -m < M := lt_of_le_of_lt (le_max_right _ _) hM; linarith⟩
    filter_upwards [hMgt, h1] with M hM hb; exact ⟨hM.1, hM.2, hb⟩
  let : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, one_pos⟩
  obtain ⟨δ, hδpos, hyδ, hδ1, hδerr⟩ := Filter.Eventually.exists hδevent
  obtain ⟨M, hM1, hMlow, hMerr⟩ := Filter.Eventually.exists hMevent
  exact ⟨δ, M, hδpos, hyδ, hδ1, hM1, hMlow, hδerr, hMerr⟩
end TauCeti.Probability
namespace ProbabilityTheory.iIndepFun
open TauCeti TauCeti.Probability
/-- **Laplace expansion.** Let `X 0, X 1, …` be independent identically distributed real random
variables with `X 0` almost surely bounded below by some constant `m`, and let the normalized sums
converge in distribution to `S₀(α, 1, s_α, m_α)`, the spectrally positive stable law with Laplace
exponent `λ ^ α`, for `1 < α < 2`, along eventually positive norming constants `B n`. Then
`n E[expNegRemainder y (X 0 / B n)] → y ^ α` for every `y > 0`. Integrability and centering of `X 0`
and divergence of `B n` are not assumed; they are consequences of the convergence hypothesis. -/
theorem tendsto_natCast_mul_integral_expNegRemainder {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {m : ℝ} (hlower : ∀ᵐ ω ∂P, m ≤ X 0 ω) {α : ℝ}
    (hα : α ∈ Ioo 1 2) {B : ℕ → ℝ} (hB : ∀ᶠ n : ℕ in atTop, 0 < B n)
    [IsProbabilityMeasure (stableMeasure α 1 (stableScale α) (stableLocation α))]
    (hconv : TendstoInDistribution (fun n ω => (∑ i ∈ Finset.range n, X i ω) / B n) atTop id
      (fun _ : ℕ => P) (stableMeasure α 1 (stableScale α) (stableLocation α)))
    {y : ℝ} (hy : 0 < y) :
    Tendsto (fun n : ℕ => n * ∫ ω, expNegRemainder y (X 0 ω / B n) ∂P) atTop (𝓝 (y ^ α)) := by
  -- Stage 1: norming, integrability and mean consequences of convergence in distribution.
  obtain ⟨hBtop, hX0int, hmean⟩ :=
    tendsto_norming_and_integrable_mean_of_tendsto_stableMeasure hindep hident hα hB hconv
  have hQstable : IsStableLaw (stableMeasure α 1 (stableScale α) (stableLocation α)) :=
    (isStableLawWithIndex_spectrallyPositiveStableMeasure hα).isStableLaw
  have hT := hasLevyTriplet_spectrallyPositiveStableTriplet hα
  -- Stage 2: choose cutoff parameters and collect the four limit/error facts.
  rw [Metric.tendsto_atTop]; intro ε hε; rw [← Filter.eventually_atTop]; obtain ⟨δ, M, hδpos, hyδ,
    hδ1, hM1, hMlow, hδerr, hMerr⟩ :=
    expNegRemainder_exists_good_parameters (m := m) hα hy hε
  obtain ⟨χ, hχcs, hχ01, hχ0, hχplateau⟩ := exists_plateau_separator hδpos
  let T := spectrallyPositiveStableTriplet α hα
  let φ : ℝ → ℝ := expNegRemainder y
  let L2 : ℝ → ℝ := fun δ => ∫ r in Icc (-δ) δ, r ^ 2 ∂T.levyMeasure
  let Ltail : ℝ → ℝ := fun M => ∫ r in Ioi M, r ∂T.levyMeasure
  have hB1 : ∀ᶠ n : ℕ in atTop, 1 ≤ B n := hBtop.eventually (eventually_ge_atTop 1)
  have hsecond := fun c (hc : 0 < c) =>
    tendsto_natCast_mul_integral_truncate_div_sq hindep hident hQstable hT hB hconv hc
  have hnear : Tendsto (fun n : ℕ => n * ∫ ω, (Real.truncate (δ * B n) (X 0 ω) / B n) ^ 2 ∂P) atTop
    (𝓝 (L2 δ)) := by
    simpa [L2, T] using hsecond δ hδpos
  have hfar : Tendsto (fun n : ℕ => n * ∫ ω, (X 0 ω / B n) * ((Ioi M).indicator (fun _ => (1 : ℝ))
    (X 0 ω / B n)) ∂P) atTop (𝓝 (Ltail M)) := by
    have h := expNegRemainder_far_tendsto hindep hident hX0int hmean hlower hα hBtop hconv hM1
      hMlow
    simpa only [Ltail, T] using h
  have hcutlim := tendsto_natCast_mul_integral_expNegRemainder_mul_cutoff (y := y) (δ := δ)
    hindep hident hα hconv hδpos χ hχcs hχ0
  have hphi_int : (∫ r : ℝ, φ r ∂T.levyMeasure) = y ^ α := by
    have h := integral_expNegRemainder_spectrallyPositiveStableTriplet_eq hα hy.le
    simpa only [φ, T] using h
  have hT_int_bound : |(∫ r : ℝ, φ r ∂T.levyMeasure) -
      ∫ r : ℝ, φ r * χ r ∂T.levyMeasure| ≤
      y ^ 2 * L2 δ + y * Ltail M := by
    have h := expNegRemainder_T_int_bound hα hy hδ1 hM1 hyδ χ hχ01 hχplateau
    simpa only [φ, T, L2, Ltail] using h
  have hP_abs_bound : ∀ (n : ℕ) (hn : 1 ≤ B n), |(∫ ω : Ω, φ (X 0 ω / B n) ∂P) -
      ∫ ω : Ω, φ (X 0 ω / B n) * χ (X 0 ω / B n) ∂P| ≤
      y ^ 2 * (∫ ω : Ω, (Real.truncate (δ * B n) (X 0 ω) / B n) ^ 2 ∂P) +
        y * (∫ ω : Ω, (X 0 ω / B n) * ((Ioi M).indicator (fun _ => (1 : ℝ))
          (X 0 ω / B n)) ∂P) := by
    intro n hn
    have h := expNegRemainder_P_abs_bound hX0int hlower hy hδ1 hM1 hMlow hyδ hn χ hχ01
      hχplateau
    simpa only [φ] using h
  have hcut_event : ∀ᶠ n : ℕ in atTop, |(n : ℝ) * (∫ ω : Ω, φ (X 0 ω / B n) *
      χ (X 0 ω / B n) ∂P) -
      ∫ r, φ r * χ r ∂T.levyMeasure| < ε / 4 := by
    have h := hcutlim.eventually
      (Metric.ball_mem_nhds (∫ r, φ r * χ r ∂T.levyMeasure) (by linarith : (0 : ℝ) <
        ε / 4))
    filter_upwards [h] with n hn; rw [Real.dist_eq] at hn; simpa only [φ, abs_sub_comm] using hn
  filter_upwards [hB1, hcut_event, hnear.eventually (Metric.ball_mem_nhds (L2 δ) (by positivity : (0
    : ℝ) < ε / (8 * y ^ 2))), hfar.eventually (Metric.ball_mem_nhds (Ltail M) (by positivity : (0 :
    ℝ) < ε / (8 * y)))] with n hn hfc hnd hfd
  -- Stage 3: scalar ε-estimate combining the cutoff error, the near integral and the far integral.
  have hnd' : (n : ℝ) * (∫ ω : Ω, (Real.truncate (δ * B n) (X 0 ω) / B n) ^ 2 ∂P) <
      L2 δ + ε / (8 * y ^ 2) := by
    have h := Metric.mem_ball.mp hnd
    rw [Real.dist_eq, abs_lt] at h; linarith [h.2]
  have hfd' : (n : ℝ) * (∫ ω : Ω, (X 0 ω / B n) * ((Ioi M).indicator (fun _ => (1 : ℝ))
      (X 0 ω / B n)) ∂P) < |Ltail M| + ε / (8 * y) := by
    have h := Metric.mem_ball.mp hfd
    rw [Real.dist_eq, abs_lt] at h; linarith [h.2, le_abs_self (Ltail M)]
  let E : ℝ := ∫ ω : Ω, φ (X 0 ω / B n) ∂P
  let Fp : ℝ := ∫ ω : Ω, φ (X 0 ω / B n) * χ (X 0 ω / B n) ∂P
  let E0 : ℝ := ∫ r, φ r ∂T.levyMeasure
  let F0 : ℝ := ∫ r, φ r * χ r ∂T.levyMeasure
  have htri : |(n : ℝ) * E - E0| ≤ |(n : ℝ) * Fp - F0| + (n : ℝ) * |E - Fp| + |E0 - F0| := by
    have h := dist_triangle4 ((n : ℝ) * E) ((n : ℝ) * Fp) F0 E0
    have h1 : dist ((n : ℝ) * E) E0 = |(n : ℝ) * E - E0| := Real.dist_eq _ _
    have h2 : dist ((n : ℝ) * E) ((n : ℝ) * Fp) = (n : ℝ) * |E - Fp| := by
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    have h3 : dist ((n : ℝ) * Fp) F0 = |(n : ℝ) * Fp - F0| := Real.dist_eq _ _
    have h4 : dist F0 E0 = |E0 - F0| := by
      rw [Real.dist_eq, abs_sub_comm]
    rw [h1, h2, h3, h4] at h
    linarith
  have hEFp : |E - Fp| ≤ y ^ 2 * (∫ ω : Ω, (Real.truncate (δ * B n) (X 0 ω) / B n) ^ 2 ∂P) +
      y * (∫ ω : Ω, (X 0 ω / B n) * ((Ioi M).indicator (fun _ => (1 : ℝ))
        (X 0 ω / B n)) ∂P) := hP_abs_bound n hn
  have hE0F0 : |E0 - F0| ≤ y ^ 2 * L2 δ + y * Ltail M := hT_int_bound
  have hbound_n : |(n : ℝ) * E - E0| ≤ |(n : ℝ) * Fp - F0| + y ^ 2 * ((n : ℝ) * (∫ ω : Ω,
      (Real.truncate (δ * B n) (X 0 ω) / B n) ^ 2 ∂P) + L2 δ) + y * ((n : ℝ) * (∫ ω : Ω,
        (X 0 ω / B n) * ((Ioi M).indicator (fun _ => (1 : ℝ)) (X 0 ω / B n)) ∂P) +
          Ltail M) := by
    have hstar : |(n : ℝ) * E - E0| ≤ |(n : ℝ) * Fp - F0| + ((n : ℝ) * (y ^ 2 * (∫ ω : Ω,
        (Real.truncate (δ * B n) (X 0 ω) / B n) ^ 2 ∂P) + y * (∫ ω : Ω, (X 0 ω / B n) *
          ((Ioi M).indicator (fun _ => (1 : ℝ)) (X 0 ω / B n)) ∂P)) +
            (y ^ 2 * L2 δ + y * Ltail M)) := by
      calc |(n : ℝ) * E - E0|
          ≤ |(n : ℝ) * Fp - F0| + ((n : ℝ) * |E - Fp| + |E0 - F0|) := by
            simpa [add_assoc] using htri
        _ ≤ |(n : ℝ) * Fp - F0| + ((n : ℝ) * (y ^ 2 * (∫ ω : Ω,
            (Real.truncate (δ * B n) (X 0 ω) / B n) ^ 2 ∂P) + y * (∫ ω : Ω, (X 0 ω / B n) *
              ((Ioi M).indicator (fun _ => (1 : ℝ)) (X 0 ω / B n)) ∂P)) +
                (y ^ 2 * L2 δ + y * Ltail M)) :=
            add_le_add le_rfl
              (add_le_add (mul_le_mul_of_nonneg_left hEFp (Nat.cast_nonneg n)) hE0F0)
    refine hstar.trans_eq ?_
    ring
  have hnear_final : y ^ 2 * ((n : ℝ) * (∫ ω : Ω, (Real.truncate (δ * B n) (X 0 ω) / B n) ^ 2 ∂P)
      + L2 δ) < ε / 4 := by
    have h := mul_le_mul_of_nonneg_left hnd'.le (sq_nonneg y)
    have hεterm : y ^ 2 * (ε / (8 * y ^ 2)) = ε / 8 := by field_simp [pow_ne_zero 2 hy.ne']
    have hyy : y ^ 2 * (L2 δ + ε / (8 * y ^ 2)) = y ^ 2 * L2 δ + ε / 8 := by rw [mul_add, hεterm]
    have hthis : y ^ 2 * ((n : ℝ) * (∫ ω : Ω, (Real.truncate (δ * B n) (X 0 ω) / B n) ^ 2 ∂P)
        + L2 δ) = y ^ 2 * ((n : ℝ) * (∫ ω : Ω, (Real.truncate (δ * B n) (X 0 ω) / B n) ^ 2 ∂P)) +
          y ^ 2 * L2 δ := by ring
    have hbound : y ^ 2 * ((n : ℝ) * (∫ ω : Ω, (Real.truncate (δ * B n) (X 0 ω) / B n) ^ 2 ∂P))
        ≤ y ^ 2 * (L2 δ + ε / (8 * y ^ 2)) := h
    have hle := hbound.trans_eq hyy
    rw [hthis]; linarith [hle, hδerr]
  have hfar_final : y * ((n : ℝ) * (∫ ω : Ω, (X 0 ω / B n) * ((Ioi M).indicator (fun _ =>
      (1 : ℝ)) (X 0 ω / B n)) ∂P) + Ltail M) < ε / 4 := by
    have h := mul_le_mul_of_nonneg_left hfd'.le hy.le
    have hεterm : y * (ε / (8 * y)) = ε / 8 := by field_simp [hy.ne']
    have hyy : y * (|Ltail M| + ε / (8 * y)) = y * |Ltail M| + ε / 8 := by rw [mul_add, hεterm]
    have hthis : y * ((n : ℝ) * (∫ ω : Ω, (X 0 ω / B n) * ((Ioi M).indicator (fun _ => (1 : ℝ))
        (X 0 ω / B n)) ∂P) + Ltail M) = y * ((n : ℝ) * (∫ ω : Ω, (X 0 ω / B n) *
          ((Ioi M).indicator (fun _ => (1 : ℝ)) (X 0 ω / B n)) ∂P)) + y * Ltail M := by ring
    have h' := h.trans_eq hyy
    rw [hthis]; linarith [h', hMerr]
  rw [Real.dist_eq, ← hphi_int]
  have hgoal : |(n : ℝ) * E - E0| < ε := by
    linarith [hbound_n, hfc, hnear_final, hfar_final]
  simpa only [E, E0] using hgoal
end ProbabilityTheory.iIndepFun
