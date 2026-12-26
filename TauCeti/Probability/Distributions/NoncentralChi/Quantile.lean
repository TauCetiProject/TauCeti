/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.Probability.Distributions.NoncentralChi.Basic
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Quantile

/-!
# Quantiles of noncentral chi laws

At nonnegative scale, noncentral chi quantiles are scaled square roots of noncentral chi-squared
quantiles. At nonnegative degree and positive scale, the quantiles at interior levels are zero
through the degree-zero atom `exp (-δ ^ 2 / 2)` and otherwise the unique positive roots of the
noncentral chi cdf, and the quantile function is strictly increasing above the atom. Its limit at
level one is positive infinity, except for the Dirac law at zero degree and noncentrality, whose
quantiles vanish. At all parameters the quantile function is continuous on `(0, 1)` and tends to
zero as the level tends to zero from above.

## References

* N. L. Johnson, S. Kotz, N. Balakrishnan, *Continuous Univariate Distributions*, vol. 2,
  second edition, Wiley, 1995, chapter 29.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped NNReal

namespace TauCeti.Probability

variable {k s u x : ℝ} {δ : ℝ≥0}

/-- The noncentral chi quantile is the scaled square root of the noncentral chi-squared quantile
of noncentrality `δ ^ 2`, at nonnegative scale and every degree and level. -/
theorem quantile_noncentralChiMeasure (hs : 0 ≤ s) (u : ℝ) :
    (noncentralChiMeasure k δ s).quantile u =
      s * √((noncentralChiSquaredMeasure k (δ ^ 2)).quantile u) := by
  rcases hs.eq_or_lt with rfl | hs
  · rw [noncentralChiMeasure_of_scale_nonpos le_rfl, Measure.quantile_zero, zero_mul]
  rcases le_or_gt u 0 with hu | hu
  · rw [Measure.quantile_of_nonpos _ hu, Measure.quantile_of_nonpos _ hu, sqrt_zero, mul_zero]
  have hnonneg {x : ℝ} (hx : u ≤ cdf (noncentralChiSquaredMeasure k (δ ^ 2)) x) : 0 ≤ x := by
    by_contra! h
    exact hu.not_ge (cdf_noncentralChiSquaredMeasure_of_neg _ h ▸ hx)
  have hset : {x | u ≤ cdf (noncentralChiMeasure k δ s) x} =
      (fun x ↦ s * √x) '' {x | u ≤ cdf (noncentralChiSquaredMeasure k (δ ^ 2)) x} := by
    ext y
    simp only [mem_ofPred_eq, mem_image, cdf_noncentralChiMeasure_eq hs]
    constructor
    · split_ifs with hy
      · exact fun h ↦ (hu.not_ge h).elim
      · exact fun h ↦ ⟨_, h, by
          rw [sqrt_sq (div_nonneg (not_lt.1 hy) hs.le), mul_div_cancel₀ _ hs.ne']⟩
    · rintro ⟨x, hx, rfl⟩
      rwa [ite_eq_right (not_lt.2 (by positivity)), mul_div_cancel_left₀ _ hs.ne',
        sq_sqrt (hnonneg hx)]
  rw [Measure.quantile_def, Measure.quantile_def, hset]
  rcases eq_empty_or_nonempty {x | u ≤ cdf (noncentralChiSquaredMeasure k (δ ^ 2)) x} with h | h
  · simp [h]
  · exact (Monotone.map_csInf_of_continuousAt (by fun_prop)
      (fun x y hxy ↦ mul_le_mul_of_nonneg_left (sqrt_le_sqrt hxy) hs.le) h
      ⟨0, fun _ ↦ hnonneg⟩).symm

/-- At nonnegative degree and positive scale, quantiles at levels below one vanish exactly through
the atom at zero, which is present only at degree zero. -/
theorem quantile_noncentralChiMeasure_eq_zero_iff (hk : 0 ≤ k) (hs : 0 < s) (hu : u < 1) :
    (noncentralChiMeasure k δ s).quantile u = 0 ↔
      u ≤ if k = 0 then exp (-(δ : ℝ) ^ 2 / 2) else 0 := by
  rcases le_or_gt u 0 with hu0 | hu0
  · exact iff_of_true (Measure.quantile_of_nonpos _ hu0)
      (hu0.trans (by split_ifs <;> positivity))
  have hu' : u ∈ Ioo 0 1 := ⟨hu0, hu⟩
  rw [quantile_noncentralChiMeasure hs.le, mul_eq_zero, or_iff_right hs.ne',
    sqrt_eq_zero (quantile_noncentralChiSquaredMeasure_nonneg hk _ hu'),
    quantile_noncentralChiSquaredMeasure_eq_zero_iff hk _ hu', NNReal.coe_pow]

/-- At nonnegative degree and positive scale, at a level below one and above the atom, the quantile
is the unique positive root of the cdf. -/
theorem quantile_noncentralChiMeasure_eq_iff (hk : 0 ≤ k) (hs : 0 < s) (hu : u < 1)
    (hcut : (if k = 0 then exp (-(δ : ℝ) ^ 2 / 2) else 0) < u) :
    (noncentralChiMeasure k δ s).quantile u = x ↔
      0 < x ∧ cdf (noncentralChiMeasure k δ s) x = u := by
  have hu' : u ∈ Ioo 0 1 := ⟨lt_of_le_of_lt (by split_ifs <;> positivity) hcut, hu⟩
  have hcut' : (if k = 0 then exp (-(((δ ^ 2 : ℝ≥0)) : ℝ) / 2) else 0) < u := by
    rwa [NNReal.coe_pow]
  have hpos := quantile_noncentralChiSquaredMeasure_pos hk hu' hcut'
  rw [quantile_noncentralChiMeasure hs.le]
  constructor
  · rintro rfl
    refine ⟨mul_pos hs (sqrt_pos.2 hpos), ?_⟩
    rw [cdf_noncentralChiMeasure_eq hs, ite_eq_right (not_lt.mpr (by positivity)),
      mul_div_cancel_left₀ _ hs.ne', sq_sqrt hpos.le,
      cdf_quantile_noncentralChiSquaredMeasure hk hu' hcut']
  · rintro ⟨hx, hcdf⟩
    rw [cdf_noncentralChiMeasure_eq hs, ite_eq_right (not_lt.mpr hx.le)] at hcdf
    rw [((quantile_noncentralChiSquaredMeasure_eq_iff hk hu' hcut').2
      ⟨by positivity, hcdf⟩), sqrt_sq (div_pos hx hs).le, mul_div_cancel₀ _ hs.ne']

/-- At nonnegative degree and positive scale, the quantile function is strictly increasing above
the atom. -/
theorem strictMonoOn_quantile_noncentralChiMeasure (hk : 0 ≤ k) (hs : 0 < s) :
    StrictMonoOn (noncentralChiMeasure k δ s).quantile
      (Ioo (if k = 0 then exp (-(δ : ℝ) ^ 2 / 2) else 0) 1) := by
  have hnonneg : 0 ≤ if k = 0 then exp (-(δ : ℝ) ^ 2 / 2) else 0 := by
    split_ifs <;> positivity
  have hmono := strictMonoOn_quantile_noncentralChiSquaredMeasure hk (δ ^ 2)
  rw [NNReal.coe_pow] at hmono
  intro a ha b hb hab
  have ha' : a ∈ Ioo 0 1 := ⟨hnonneg.trans_lt ha.1, ha.2⟩
  rw [quantile_noncentralChiMeasure hs.le, quantile_noncentralChiMeasure hs.le]
  exact mul_lt_mul_of_pos_left (sqrt_lt_sqrt
    (quantile_noncentralChiSquaredMeasure_nonneg hk _ ha') (hmono ha hb hab)) hs

/-- The quantile function is continuous on the open unit interval. -/
theorem continuousOn_quantile_noncentralChiMeasure (k : ℝ) (δ : ℝ≥0) (s : ℝ) :
    ContinuousOn (noncentralChiMeasure k δ s).quantile (Ioo 0 1) := by
  rcases lt_or_ge k 0 with hk | hk
  · rw [noncentralChiMeasure_of_neg hk, funext Measure.quantile_zero]
    exact continuousOn_const
  rcases le_or_gt s 0 with hs | hs
  · rw [noncentralChiMeasure_of_scale_nonpos hs, funext Measure.quantile_zero]
    exact continuousOn_const
  refine (by fun_prop : Continuous fun x : ℝ ↦ s * √x).comp_continuousOn
    (continuousOn_quantile_noncentralChiSquaredMeasure hk (δ ^ 2)) |>.congr fun u _ ↦ ?_
  exact quantile_noncentralChiMeasure hs.le u

/-- Noncentral chi quantiles tend to zero along every filter along which the noncentral
chi-squared quantiles do. -/
private theorem tendsto_quantile_noncentralChiMeasure_zero {l : Filter ℝ}
    (h : Tendsto (fun u ↦ ((noncentralChiSquaredMeasure k (δ ^ 2)).quantile u : EReal)) l
      (𝓝 0)) :
    Tendsto (fun u ↦ ((noncentralChiMeasure k δ s).quantile u : EReal)) l (𝓝 0) := by
  rcases lt_or_ge s 0 with hs | hs
  · simpa [noncentralChiMeasure_of_scale_nonpos hs.le] using tendsto_const_nhds
  have hlim := ((by fun_prop : Continuous fun x : ℝ ↦ s * √x).tendsto 0).comp
    (EReal.tendsto_coe.1 h)
  simp only [sqrt_zero, mul_zero] at hlim
  simpa only [quantile_noncentralChiMeasure hs, Function.comp_def, EReal.coe_zero] using
    EReal.tendsto_coe.2 hlim

/-- Noncentral chi quantiles tend to zero as the level tends to zero from above. At invalid
parameters they are identically zero. -/
theorem tendsto_quantile_noncentralChiMeasure_nhdsGT_zero (k : ℝ) (δ : ℝ≥0) (s : ℝ) :
    Tendsto (fun u ↦ ((noncentralChiMeasure k δ s).quantile u : EReal)) (𝓝[>] 0) (𝓝 0) := by
  rcases lt_or_ge k 0 with hk | hk
  · simp [noncentralChiMeasure_of_neg hk]
  · exact tendsto_quantile_noncentralChiMeasure_zero
      (tendsto_quantile_noncentralChiSquaredMeasure_nhdsGT_zero hk (δ ^ 2))

/-- At nonnegative degree and positive scale, quantiles tend to infinity as the level tends to one,
except for the Dirac law at zero degree and noncentrality, where they remain zero. -/
theorem tendsto_quantile_noncentralChiMeasure_nhdsLT_one (hk : 0 ≤ k) (hs : 0 < s) :
    Tendsto (fun u ↦ ((noncentralChiMeasure k δ s).quantile u : EReal))
      (𝓝[<] 1) (𝓝 (if k = 0 ∧ δ = 0 then 0 else ⊤)) := by
  have hlim := tendsto_quantile_noncentralChiSquaredMeasure_nhdsLT_one hk (δ ^ 2)
  simp only [pow_eq_zero_iff two_ne_zero] at hlim
  by_cases h : k = 0 ∧ δ = 0
  · rw [ite_eq_left h] at hlim ⊢
    exact tendsto_quantile_noncentralChiMeasure_zero hlim
  · rw [ite_eq_right h] at hlim ⊢
    rw [EReal.tendsto_coe_nhds_top_iff] at hlim ⊢
    exact ((tendsto_sqrt_atTop.comp hlim).const_mul_atTop hs).congr fun u ↦
      (quantile_noncentralChiMeasure hs.le u).symm

end TauCeti.Probability
