/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.Distributions.HalfStudentT.Basic
public import TauCeti.Probability.Distributions.StudentT.Quantile

/-!
# Cdfs and quantiles of half-Student t laws

The cdf of a half-Student t variable at a nonnegative point is twice the Student t cdf at the
standardized point minus one. Its interior quantile is the Student t quantile at level
`(1 + u) / 2`, multiplied by the scale. This applies to the half-Cauchy specialization too.
The quantile is continuous and strictly increasing, with endpoint limits zero and infinity.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology

namespace TauCeti.Probability

variable {ν s u x : ℝ}

private theorem cdf_halfStudentTMeasure_eq_cdf_map_abs (hν : 0 < ν) (hs : 0 < s) (x : ℝ) :
    cdf (halfStudentTMeasure ν s) x = cdf ((studentTMeasure ν).map (|·|)) (x / s) := by
  let _ := isProbabilityMeasure_studentTMeasure hν
  rw [halfStudentTMeasure_eq_map_abs hs]
  simpa only [zero_add, sub_zero] using
    cdf_map_affine_of_pos (μ := (studentTMeasure ν).map (|·|)) (a := 0) hs x

private theorem quantile_halfStudentTMeasure_eq_quantile_map_abs (hν : 0 < ν) (hs : 0 < s)
    (hu : u ∈ Ioo 0 1) :
    (halfStudentTMeasure ν s).quantile u = s * ((studentTMeasure ν).map (|·|)).quantile u := by
  let _ := isProbabilityMeasure_studentTMeasure hν
  rw [halfStudentTMeasure_eq_map_abs hs]
  simpa only [zero_add] using
    quantile_map_affine_pos (μ := (studentTMeasure ν).map (|·|)) (a := 0) hs hu.1 hu.2

/-- At positive scale, the half-Student t cdf on the nonnegative half-line is obtained by folding
the Student t cdf and rescaling its argument. For `ν ≤ 0` both sides are `1`. -/
theorem cdf_halfStudentTMeasure_of_nonneg (hs : 0 < s) (hx : 0 ≤ x) :
    cdf (halfStudentTMeasure ν s) x = 2 * cdf (studentTMeasure ν) (x / s) - 1 := by
  rcases le_or_gt ν 0 with hν | hν
  · rw [halfStudentTMeasure_of_not_pos (fun h ↦ h.1.not_ge hν), studentTMeasure_of_nonpos hν,
      cdf_zero, cdf_zero, ite_eq_left hx, ite_eq_left (div_nonneg hx hs.le)]
    norm_num
  let _ := isProbabilityMeasure_studentTMeasure hν
  rw [cdf_halfStudentTMeasure_eq_cdf_map_abs hν hs,
    Measure.cdf_map_abs_of_isNegInvariant _ (div_nonneg hx hs.le)]

/-- Below zero the half-Student t cdf vanishes, also at invalid parameters, where the law is the
zero measure. -/
@[simp]
theorem cdf_halfStudentTMeasure_of_neg (ν s : ℝ) (hx : x < 0) :
    cdf (halfStudentTMeasure ν s) x = 0 := by
  by_cases h : 0 < ν ∧ 0 < s
  swap
  · rw [halfStudentTMeasure_of_not_pos h, cdf_zero, ite_eq_right (not_le.2 hx)]
  obtain ⟨hν, hs⟩ := h
  let _ := isProbabilityMeasure_studentTMeasure hν
  rw [cdf_halfStudentTMeasure_eq_cdf_map_abs hν hs,
    Measure.cdf_map_abs_of_neg _ (div_neg_of_neg_of_pos hx hs)]

/-- The cdf of the half-Student t law at positive scale, including its zero extension below the
support. For `ν ≤ 0` it is the cdf of the zero measure. -/
theorem cdf_halfStudentTMeasure_eq (hs : 0 < s) (x : ℝ) :
    cdf (halfStudentTMeasure ν s) x =
      if x < 0 then 0 else 2 * cdf (studentTMeasure ν) (x / s) - 1 := by
  split_ifs with hx
  · exact cdf_halfStudentTMeasure_of_neg ν s hx
  · exact cdf_halfStudentTMeasure_of_nonneg hs (le_of_not_gt hx)

/-- Every valid half-Student t law has a continuous cdf. -/
theorem continuous_cdf_halfStudentTMeasure (hν : 0 < ν) (hs : 0 < s) :
    Continuous (cdf (halfStudentTMeasure ν s)) := by
  let _ := isProbabilityMeasure_halfStudentTMeasure hν hs
  exact Measure.continuous_cdf_of_noAtoms _

/-- The half-Student t cdf is strictly increasing on its nonnegative support. -/
theorem strictMonoOn_cdf_halfStudentTMeasure (hν : 0 < ν) (hs : 0 < s) :
    StrictMonoOn (cdf (halfStudentTMeasure ν s)) (Ici 0) := by
  intro x hx y hy hxy
  rw [cdf_halfStudentTMeasure_of_nonneg hs hx, cdf_halfStudentTMeasure_of_nonneg hs hy]
  have h := strictMono_cdf_studentTMeasure hν ((div_lt_div_iff_of_pos_right hs).2 hxy)
  linarith

/-- At positive scale, the interior half-Student t quantile is a rescaled upper-half Student t
quantile. For `ν ≤ 0` both sides are `0`. -/
@[simp]
theorem quantile_halfStudentTMeasure (hs : 0 < s) (hu : u ∈ Ioo 0 1) :
    (halfStudentTMeasure ν s).quantile u = s * (studentTMeasure ν).quantile ((1 + u) / 2) := by
  rcases le_or_gt ν 0 with hν | hν
  · rw [halfStudentTMeasure_of_not_pos (fun h ↦ h.1.not_ge hν), studentTMeasure_of_nonpos hν,
      Measure.quantile_zero, Measure.quantile_zero, mul_zero]
  let _ := isProbabilityMeasure_studentTMeasure hν
  rw [quantile_halfStudentTMeasure_eq_quantile_map_abs hν hs hu, Measure.quantile_map_abs _ hu.1]

/-- Interior half-Student t quantiles are strictly positive. -/
theorem quantile_halfStudentTMeasure_pos (hν : 0 < ν) (hs : 0 < s) (hu : u ∈ Ioo 0 1) :
    0 < (halfStudentTMeasure ν s).quantile u := by
  rw [quantile_halfStudentTMeasure hs hu]
  exact mul_pos hs (quantile_studentTMeasure_pos hν (by constructor <;> linarith [hu.1, hu.2]))

/-- The half-Student t quantile is strictly increasing on interior probability levels. -/
theorem strictMonoOn_quantile_halfStudentTMeasure (hν : 0 < ν) (hs : 0 < s) :
    StrictMonoOn (halfStudentTMeasure ν s).quantile (Ioo 0 1) :=
  Measure.strictMonoOn_quantile _ (continuous_cdf_halfStudentTMeasure hν hs)

/-- The half-Student t quantile is continuous on interior probability levels. At invalid parameters
it is constantly zero. -/
theorem continuousOn_quantile_halfStudentTMeasure (ν s : ℝ) :
    ContinuousOn (halfStudentTMeasure ν s).quantile (Ioo 0 1) := by
  by_cases h : 0 < ν ∧ 0 < s
  swap
  · rw [halfStudentTMeasure_of_not_pos h, funext Measure.quantile_zero]
    exact continuousOn_const
  obtain ⟨hν, hs⟩ := h
  apply Measure.continuousOn_quantile_of_strictMonoOn _ ordConnected_Ici
    (strictMonoOn_cdf_halfStudentTMeasure hν hs)
  intro u hu
  exact (quantile_halfStudentTMeasure_pos hν hs hu).le

/-- Half-Student t quantiles tend to zero as the probability level tends to zero from above. At
invalid parameters they are constantly zero. -/
theorem tendsto_quantile_halfStudentTMeasure_nhdsGT_zero (ν s : ℝ) :
    Tendsto (fun u ↦ ((halfStudentTMeasure ν s).quantile u : EReal)) (𝓝[>] 0) (𝓝 0) := by
  by_cases h : 0 < ν ∧ 0 < s
  swap
  · simp [halfStudentTMeasure_of_not_pos h]
  obtain ⟨hν, hs⟩ := h
  let _ := isProbabilityMeasure_halfStudentTMeasure hν hs
  exact Measure.tendsto_quantile_nhdsGT_zero_of_ae_le_of_cdf_pos (halfStudentTMeasure ν s) (c := 0)
    ((ae_pos_halfStudentTMeasure ν s).mono fun _ h ↦ h.le) fun x hx ↦
      (cdf_nonneg _ 0).trans_lt
        (strictMonoOn_cdf_halfStudentTMeasure hν hs self_mem_Ici hx.le hx)

/-- Half-Student t quantiles tend to infinity as the probability level tends to one from below. -/
theorem tendsto_quantile_halfStudentTMeasure_nhdsLT_one (hν : 0 < ν) (hs : 0 < s) :
    Tendsto (fun u ↦ ((halfStudentTMeasure ν s).quantile u : EReal)) (𝓝[<] 1) (𝓝 ⊤) := by
  rw [EReal.tendsto_coe_nhds_top_iff]
  have harg : Tendsto (fun u : ℝ ↦ (1 + u) / 2) (𝓝[<] 1) (𝓝[<] 1) := by
    apply tendsto_nhdsWithin_iff.2
    constructor
    · have hfun : Continuous (fun u : ℝ ↦ (1 + u) / 2) := by fun_prop
      simpa using (hfun.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      simp only [mem_Iio] at *
      linarith
  have hlim := ((EReal.tendsto_coe_nhds_top_iff.1
    (tendsto_quantile_studentTMeasure_nhdsLT_one hν)).comp harg).const_mul_atTop hs
  apply hlim.congr'
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu
  exact (quantile_halfStudentTMeasure hs hu).symm

end TauCeti.Probability
