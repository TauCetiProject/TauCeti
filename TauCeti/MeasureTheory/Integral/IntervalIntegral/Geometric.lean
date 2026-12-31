/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Integrating geometric scale sums

Integration over one multiplicative cell converts a finite geometric scale sum into an
integral over the corresponding consecutive cells. Consequently a uniform bound on consecutive
finite scale sums bounds every truncated logarithmic integral, with the factor `log q`
for the dilation ratio `q > 1`. The cutoffs need not be powers of `q`: at each point of the
base cell, restricting to the cutoff interval selects a consecutive interval of scales.

This applies to continuous scale averages of convolution operators, where the finite
scale estimates come from dyadic decompositions.

Logarithmic integrals over short intervals `[a, ca]` also vanish uniformly as `a → 0⁺` or
`a → ∞` when the unweighted integrand tends to zero there, for `c` in any fixed bounded
interval `[1, C]`.

## References

The short-interval estimates adapt Mathlib's `Frullani.norm_integral_inv_smul_sub_le`,
`Frullani.tendsto_integral_inv_smul_of_tendsto_uniform`,
`Frullani.tendsto_integral_inv_smul_nhdsWithin` and `Frullani.tendsto_integral_inv_smul_atTop`
by Louis (Yiyang) Liu to limit zero, uniformly in the endpoint ratio and without local
integrability or completeness assumptions.
-/

public noncomputable section

open MeasureTheory Set
open Filter
open scoped Topology

namespace TauCeti.intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Rescaling an integrable function on a geometric cell gives an integrable function
on the base cell, including at negative integer scales. -/
theorem intervalIntegrable_zpow_smul_comp_mul {q : ℝ} (hq : 0 < q) {f : ℝ → E} {j : ℤ}
    (hf : IntervalIntegrable f volume (q ^ j) (q ^ (j + 1))) :
    IntervalIntegrable (fun r ↦ q ^ j • f (q ^ j * r)) volume 1 q := by
  have h := hf.comp_mul_left (c := q ^ j) (by simp) (by simp)
  simpa only [div_self (ne_of_gt (zpow_pos hq j)),
    Pi.smul_def, zpow_add₀ hq.ne', zpow_one,
    mul_div_cancel_left₀ _ (ne_of_gt (zpow_pos hq j))] using h.smul (q ^ j)

/-- Integrating a finite geometric sum over one multiplicative cell unfolds it to the
integral over all the consecutive cells, including negative integer scales. -/
theorem integral_sum_zpow_smul_comp_mul {q : ℝ} (hq : 0 < q) (f : ℝ → E)
    {m n : ℤ} (hmn : m ≤ n)
    (hf : ∀ j ∈ Finset.Ico m n, IntervalIntegrable f volume (q ^ j) (q ^ (j + 1))) :
    (∫ r in (1 : ℝ)..q, ∑ j ∈ Finset.Ico m n, q ^ j • f (q ^ j * r)) =
      ∫ t in q ^ m..q ^ n, f t := by
  have hi (j : ℤ) (hj : j ∈ Finset.Ico m n) :
      IntervalIntegrable (fun r ↦ q ^ j • f (q ^ j * r)) volume 1 q :=
    intervalIntegrable_zpow_smul_comp_mul hq (hf j hj)
  rw [_root_.intervalIntegral.integral_finsetSum hi]
  simp_rw [_root_.intervalIntegral.integral_smul,
    _root_.intervalIntegral.smul_integral_comp_mul_left, mul_one,
    ← zpow_add_one₀ hq.ne']
  exact sum_integral_adjacent_intervals_Ico_int hmn _ hf

/-- Uniform bounds for consecutive finite geometric scale sums give the same bound, multiplied
by `log q`, for every logarithmic scale integral. The interval cutoffs are arbitrary
positive real numbers, rather than only geometric grid points. -/
theorem norm_integral_inv_smul_le_of_sum_zpow_le {q a b C : ℝ} (hq : 1 < q)
    (ha : 0 < a) (hab : a ≤ b) (f : ℝ → E)
    (hf : IntervalIntegrable (fun t ↦ t⁻¹ • f t) volume a b)
    (hC : ∀ (m n : ℤ) (r : ℝ), r ∈ Ico 1 q →
      ‖∑ j ∈ Finset.Ico m n, f (q ^ j * r)‖ ≤ C) :
    ‖∫ t in a..b, t⁻¹ • f t‖ ≤ Real.log q * C := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  obtain ⟨m, hm⟩ := exists_mem_Ico_zpow ha hq
  obtain ⟨k, hk⟩ := exists_mem_Ico_zpow (ha.trans_le hab) hq
  have hmk : m ≤ k + 1 :=
    ((zpow_lt_zpow_iff_right₀ hq).mp ((hm.1.trans hab).trans_lt hk.2)).le
  let g : ℝ → E := (Ioc a b).indicator (fun t ↦ t⁻¹ • f t)
  have hg : Integrable g := (hf.1).integrable_indicator measurableSet_Ioc
  have heq : (∫ t in q ^ m..q ^ (k + 1), g t) = ∫ t in a..b, t⁻¹ • f t := by
    rw [_root_.intervalIntegral.integral_of_le (zpow_le_zpow_right₀ hq.le hmk),
      _root_.intervalIntegral.integral_of_le hab, setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (Ioc_subset_Ioc hm.1 hk.2.le)]
  rw [← heq, ← integral_sum_zpow_smul_comp_mul hq0 g hmk
    (fun _ _ ↦ hg.intervalIntegrable)]
  have hi : IntervalIntegrable (fun r : ℝ ↦ r⁻¹ * C) volume 1 q :=
    (_root_.intervalIntegral.intervalIntegrable_inv
      (fun r hr ↦ ne_of_gt ((lt_min zero_lt_one hq0).trans_le hr.1))
      continuousOn_id).mul_const C
  refine (_root_.intervalIntegral.norm_integral_le_of_norm_le hq.le ?_ hi).trans_eq ?_
  · filter_upwards [Measure.ae_ne volume q] with r hrq hr
    let s := (Finset.Ico m (k + 1)).filter (fun j ↦ q ^ j * r ∈ Ioc a b)
    have hr0 : 0 < r := zero_lt_one.trans hr.1
    have hcut (t : ℝ) (ht : 0 < t) : ∃ n : ℤ, ∀ j : ℤ, q ^ j * r ≤ t ↔ j ≤ n := by
      obtain ⟨n, hn⟩ := exists_mem_Ico_zpow (div_pos ht hr0) hq
      refine ⟨n, fun j ↦ ?_⟩
      rw [← le_div_iff₀ hr0]
      constructor
      · exact fun hj ↦ Int.lt_add_one_iff.mp ((zpow_lt_zpow_iff_right₀ hq).mp (hj.trans_lt hn.2))
      · exact fun hj ↦ (zpow_le_zpow_right₀ hq.le hj).trans hn.1
    obtain ⟨u, hu⟩ := hcut a ha
    obtain ⟨v, hv⟩ := hcut b (ha.trans_le hab)
    have hs : s = Finset.Ico (max m (u + 1)) (min (k + 1) (v + 1)) := by
      ext j
      simp only [s, Finset.mem_filter, Finset.mem_Ico, mem_Ioc, ← not_le, hu, hv]
      omega
    have hsum : (∑ j ∈ Finset.Ico m (k + 1), q ^ j • g (q ^ j * r)) =
        r⁻¹ • ∑ j ∈ s, f (q ^ j * r) := by
      rw [Finset.smul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : q ^ j * r ∈ Ioc a b
      · simp only [g, indicator_of_mem hj, ite_eq_left hj, smul_smul]
        congr 1
        field_simp
      · simp [g, hj]
    rw [hsum, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le), hs]
    exact mul_le_mul_of_nonneg_left (hC _ _ r ⟨hr.1.le, lt_of_le_of_ne hr.2 hrq⟩)
      (inv_nonneg.mpr hr0.le)
  · rw [_root_.intervalIntegral.integral_mul_const,
      _root_.integral_inv_of_pos zero_lt_one hq0, div_one]

/-- A constant bound on the unweighted integrand bounds a logarithmic integral over
positive scales by the constant times the logarithm of the endpoint ratio. Neither
measurability nor integrability of the integrand is required. -/
theorem norm_integral_inv_smul_le_of_norm_le_const {f : ℝ → E} {a b δ : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hf : ∀ r ∈ Ioc a b, ‖f r‖ ≤ δ) :
    ‖∫ r in a..b, r⁻¹ • f r‖ ≤ δ * Real.log (b / a) := by
  have hi : IntervalIntegrable (fun r : ℝ ↦ r⁻¹ * δ) volume a b :=
    (_root_.intervalIntegral.intervalIntegrable_inv
      (fun r hr ↦ ne_of_gt (ha.trans_le (by simpa [hab] using hr.1)))
      continuousOn_id).mul_const δ
  refine (_root_.intervalIntegral.norm_integral_le_of_norm_le hab ?_ hi).trans_eq ?_
  · exact Filter.Eventually.of_forall fun r hr ↦ by
      have hr0 : 0 < r := ha.trans hr.1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le)]
      exact mul_le_mul_of_nonneg_left (hf r hr) (inv_nonneg.mpr hr0.le)
  · rw [_root_.intervalIntegral.integral_mul_const,
      _root_.integral_inv_of_pos ha (ha.trans_le hab), mul_comm]

/-- Integrating a norm bound of the form `M / t` on an interval starting
at or above one costs at most a logarithm of the upper endpoint. -/
theorem norm_integral_le_mul_log {a x M : ℝ} {f : ℝ → E}
    (ha : 1 ≤ a) (hax : a ≤ x) (hf : ∀ t ∈ Icc a x, ‖f t‖ ≤ M / t) :
    ‖∫ t in a..x, f t‖ ≤ M * Real.log x := by
  have ha₀ := zero_lt_one.trans_le ha
  have hM : 0 ≤ M := by
    simpa using (le_div_iff₀ ha₀).mp ((norm_nonneg _).trans (hf a ⟨le_rfl, hax⟩))
  have he : (∫ t in a..x, f t) = ∫ t in a..x, t⁻¹ • (t • f t) := by
    refine _root_.intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hax] at ht
    exact (inv_smul_smul₀ (ha₀.trans_le ht.1).ne' _).symm
  rw [he]
  refine (norm_integral_inv_smul_le_of_norm_le_const ha₀ hax (δ := M)
    (f := fun t ↦ t • f t) ?_).trans ?_
  · intro t ht
    have ht₀ := ha₀.trans ht.1
    rw [norm_smul, Real.norm_of_nonneg ht₀.le]
    exact (le_div_iff₀' ht₀).mp (hf t ⟨ht.1.le, ht.2⟩)
  · rw [Real.log_div (ha₀.trans_le hax).ne' ha₀.ne']
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (Real.log_nonneg ha)) hM

private theorem tendstoUniformlyOn_integral_inv_smul_of_eventually_norm_le
    {f : ℝ → E} {l : Filter ℝ} (C : ℝ)
    (hf : ∀ δ > 0, ∀ᶠ a in l, 0 < a ∧ ∀ r ∈ Ioc a (C * a), ‖f r‖ ≤ δ) :
    TendstoUniformlyOn (fun a c : ℝ ↦ ∫ r in a..c * a, r⁻¹ • f r)
      (fun _ ↦ 0) l (Icc 1 C) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let δ := ε / (|C| + 1)
  have hδ : 0 < δ := by positivity
  filter_upwards [hf δ hδ] with a ⟨ha, hbound⟩
  intro c hc
  have hab : a ≤ c * a := by nlinarith [hc.1]
  have h := norm_integral_inv_smul_le_of_norm_le_const ha hab (δ := δ) (f := f) fun r hr ↦
    hbound r ⟨hr.1, hr.2.trans (mul_le_mul_of_nonneg_right hc.2 ha.le)⟩
  rw [mul_div_cancel_right₀ _ ha.ne'] at h
  have hlog : δ * Real.log c ≤ δ * (c - 1) :=
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hc.1)) hδ.le
  have hlt : δ * (c - 1) < ε := by
    have hδε : δ * (|C| + 1) = ε := by dsimp [δ]; field_simp
    nlinarith [hc.2, le_abs_self C]
  simpa only [dist_zero_left] using h.trans_lt (hlog.trans_lt hlt)

/-- A logarithmic integral over a bounded range of radius ratios vanishes uniformly at
zero whenever its unweighted integrand tends to zero there. No integrability assumption
is needed. -/
theorem tendstoUniformlyOn_integral_inv_smul_nhdsGT_zero {f : ℝ → E}
    (hf : Tendsto f (𝓝[>] 0) (𝓝 0)) (C : ℝ) :
    TendstoUniformlyOn (fun a c : ℝ ↦ ∫ r in a..c * a, r⁻¹ • f r)
      (fun _ ↦ 0) (𝓝[>] 0) (Icc 1 C) := by
  apply tendstoUniformlyOn_integral_inv_smul_of_eventually_norm_le C
  intro δ hδ
  have he := (tendsto_zero_iff_norm_tendsto_zero.mp hf).eventually (gt_mem_nhds hδ)
  obtain ⟨η, hη, hbound⟩ := Metric.mem_nhdsWithin_iff.mp he
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (div_pos hη (by positivity : 0 < |C| + 1)))]
      with a ha hsmall
  simp only [mem_Ioi, mem_Iio] at ha hsmall
  refine ⟨ha, fun r hr ↦ ?_⟩
  have hr0 : 0 < r := ha.trans hr.1
  have hrη : dist r 0 < η := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hr0]
    have h := (lt_div_iff₀ (by positivity : 0 < |C| + 1)).mp hsmall
    nlinarith [hr.2, mul_le_mul_of_nonneg_right (le_abs_self C) ha.le]
  exact (hbound ⟨Metric.mem_ball.mpr hrη, hr0⟩).le

/-- A logarithmic integral over a bounded range of radius ratios vanishes uniformly at
infinity whenever its unweighted integrand tends to zero there. -/
theorem tendstoUniformlyOn_integral_inv_smul_atTop {f : ℝ → E}
    (hf : Tendsto f atTop (𝓝 0)) (C : ℝ) :
    TendstoUniformlyOn (fun a c : ℝ ↦ ∫ r in a..c * a, r⁻¹ • f r)
      (fun _ ↦ 0) atTop (Icc 1 C) := by
  apply tendstoUniformlyOn_integral_inv_smul_of_eventually_norm_le C
  intro δ hδ
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    ((tendsto_zero_iff_norm_tendsto_zero.mp hf).eventually (gt_mem_nhds hδ))
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop R] with a ha hRa
  exact ⟨ha, fun r hr ↦ (hR r (hRa.trans hr.1.le)).le⟩

end TauCeti.intervalIntegral
