/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Quantile

/-!
# Upper quantile integrals and stop-loss transforms

For a probability measure `μ` on `ℝ` with finite first moment, this file relates two
descriptions of its right tail: the *upper quantile integrals* `p ↦ ∫ u in Ioo p 1, μ.quantile u`
for levels `p ∈ [0, 1]`, and the *stop-loss transform* `t ↦ ∫ x, (x - t)⁺ ∂μ` for thresholds
`t ∈ ℝ`. Each determines the other, as a Legendre transform:

* for every level `p ∈ [0, 1]` and threshold `t`,
  `∫ u in Ioo p 1, μ.quantile u ≤ (1 - p) t + ∫ (x - t)⁺ dμ`, since `x ≤ t + (x - t)⁺`
  and `(x - t)⁺ ≥ 0`;
* for a level `0 < p < 1` equality holds at the threshold `t = μ.quantile p`, so the upper
  quantile integral is the least value of `t ↦ (1 - p) t + ∫ (x - t)⁺ dμ`;
* for a threshold `t`, equality holds at the level `p = cdf μ t`, so the stop-loss transform is
  the greatest value of `p ↦ ∫ u in Ioo p 1, μ.quantile u - (1 - p) t` over `[0, 1]`.

All three come from inverse transform sampling, which writes `∫ (x - t)⁺ dμ` as
`∫ u in Ioo 0 1, (μ.quantile u - t)⁺`, together with the monotonicity of the quantile function:
when `μ.quantile u ≤ t` for the levels `u ≤ p` and `t ≤ μ.quantile u` for the levels `u > p`, the
integrand vanishes below `p` and drops its positive part above `p`.

These identities turn comparisons of stop-loss transforms into comparisons of upper quantile
integrals and back; they are how the increasing convex order is read off quantile functions.

## Main statements

* `MeasureTheory.Measure.setIntegral_quantile_le_mul_add_integral_max_sub_zero`: the upper
  quantile integral at `p` is at most `(1 - p) t + ∫ (x - t)⁺ dμ` for every `t`.
* `MeasureTheory.Measure.setIntegral_quantile_eq_mul_quantile_add_integral_max_sub_zero`: equality
  at `t = μ.quantile p`.
* `MeasureTheory.Measure.integral_max_sub_zero_eq_setIntegral_quantile_sub`: the stop-loss
  transform at `t` is `∫ u in Ioo (cdf μ t) 1, μ.quantile u - (1 - cdf μ t) t`.
* `MeasureTheory.Measure.setIntegral_quantile_add_setIntegral_quantile_eq_integral`: the lower
  quantile integral `∫ u in Ioo 0 p, μ.quantile u` and the upper one at the same level add up to
  the mean, so for laws with equal means comparing either one compares the other.

## References

* M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer, 2007, proof of
  Theorem 4.A.3, p. 183.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace MeasureTheory.Measure

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p t : ℝ}

/-- The upper quantile integral at a level `p ∈ [0, 1]` against the stop-loss transform at a
threshold `t` that separates the quantiles below `p` from those above it. -/
private theorem setIntegral_quantile_eq_of_forall (hμ : Integrable id μ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hle : ∀ u ∈ Ioo 0 1, u ≤ p → μ.quantile u ≤ t)
    (hge : ∀ u ∈ Ioo p 1, t ≤ μ.quantile u) :
    ∫ u in Ioo p 1, μ.quantile u = (1 - p) * t + ∫ x, max (x - t) 0 ∂μ := by
  have hint : IntegrableOn μ.quantile (Ioo p 1) :=
    ((integrableOn_quantile_iff μ).2 hμ).mono_set (Ioo_subset_Ioo_left hp0)
  -- Below `p` the integrand `(μ.quantile u - t)⁺` vanishes, above `p` it is `μ.quantile u - t`.
  have hsplit : ∫ u in Ioo 0 1, max (μ.quantile u - t) 0 =
      ∫ u in Ioo p 1, max (μ.quantile u - t) 0 :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
      (Ioo_subset_Ioo_left hp0) fun u ⟨hu, hup⟩ ↦
        max_eq_right (sub_nonpos.2 (hle u hu (not_lt.1 fun h ↦ hup ⟨h, hu.2⟩)))
  have habove : ∫ u in Ioo p 1, max (μ.quantile u - t) 0 = ∫ u in Ioo p 1, (μ.quantile u - t) :=
    setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ max_eq_left (sub_nonneg.2 (hge u hu))
  rw [← setIntegral_comp_quantile_eq_integral μ (f := fun x ↦ max (x - t) 0) (by fun_prop),
    hsplit, habove, integral_sub hint (integrableOn_const (by simp)), setIntegral_const,
    Real.volume_real_Ioo_of_le hp1, smul_eq_mul]
  ring

/-- The upper quantile integral of a law with finite first moment is bounded by the stop-loss
transform: for a level `p ∈ [0, 1]` and every threshold `t`,
`∫ u in Ioo p 1, μ.quantile u ≤ (1 - p) t + ∫ (x - t)⁺ dμ`. -/
theorem setIntegral_quantile_le_mul_add_integral_max_sub_zero (hμ : Integrable id μ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    ∫ u in Ioo p 1, μ.quantile u ≤ (1 - p) * t + ∫ x, max (x - t) 0 ∂μ := by
  have hsub : Ioo p 1 ⊆ Ioo 0 1 := Ioo_subset_Ioo_left hp0
  have hint : IntegrableOn μ.quantile (Ioo 0 1) := (integrableOn_quantile_iff μ).2 hμ
  have hsubt : IntegrableOn (fun u ↦ μ.quantile u - t) (Ioo 0 1) :=
    hint.sub (integrableOn_const (by simp))
  have hpos : IntegrableOn (fun u ↦ max (μ.quantile u - t) 0) (Ioo 0 1) :=
    hsubt.sup (integrable_zero _ _ _)
  calc ∫ u in Ioo p 1, μ.quantile u
      = (1 - p) * t + ∫ u in Ioo p 1, (μ.quantile u - t) := by
        rw [integral_sub (hint.mono_set hsub) (integrableOn_const (by simp)), setIntegral_const,
          Real.volume_real_Ioo_of_le hp1, smul_eq_mul]
        ring
    _ ≤ (1 - p) * t + ∫ u in Ioo p 1, max (μ.quantile u - t) 0 :=
        (add_le_add_iff_left _).2 (setIntegral_mono_on (hsubt.mono_set hsub)
          (hpos.mono_set hsub) measurableSet_Ioo fun _ _ ↦ le_max_left _ _)
    _ ≤ (1 - p) * t + ∫ u in Ioo 0 1, max (μ.quantile u - t) 0 :=
        (add_le_add_iff_left _).2 (setIntegral_mono_set hpos
          (ae_of_all _ fun _ ↦ le_max_right _ _) (Filter.Eventually.of_forall hsub))
    _ = (1 - p) * t + ∫ x, max (x - t) 0 ∂μ := by
        rw [setIntegral_comp_quantile_eq_integral μ (f := fun x ↦ max (x - t) 0) (by fun_prop)]

omit [IsProbabilityMeasure μ] in
/-- At a level `0 < p < 1` the bound
`MeasureTheory.Measure.setIntegral_quantile_le_mul_add_integral_max_sub_zero` is attained at the
threshold `t = μ.quantile p`: the upper quantile integral is
`(1 - p) μ.quantile p + ∫ (x - μ.quantile p)⁺ dμ`. Both sides vanish for the zero measure. -/
theorem setIntegral_quantile_eq_mul_quantile_add_integral_max_sub_zero
    [IsZeroOrProbabilityMeasure μ] (hμ : Integrable id μ) (hp : p ∈ Ioo 0 1) :
    ∫ u in Ioo p 1, μ.quantile u =
      (1 - p) * μ.quantile p + ∫ x, max (x - μ.quantile p) 0 ∂μ := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | _
  · simp
  exact setIntegral_quantile_eq_of_forall hμ hp.1.le hp.2.le
    (fun _ hu hup ↦ monotoneOn_quantile μ hu hp hup)
    (fun _ hu ↦ monotoneOn_quantile μ hp ⟨hp.1.trans hu.1, hu.2⟩ hu.1.le)

omit [IsProbabilityMeasure μ] in
/-- **Lower and upper quantile integrals add up to the mean.** For a law with finite first moment
and every level `p`, `(∫ u in Ioo 0 p, μ.quantile u) + ∫ u in Ioo p 1, μ.quantile u = ∫ x dμ`. The
levels outside `(0, 1)` contribute nothing, since there the quantile function takes the value `0`
except at the single level `1`. -/
theorem setIntegral_quantile_add_setIntegral_quantile_eq_integral [IsZeroOrProbabilityMeasure μ]
    (hμ : Integrable id μ) (p : ℝ) :
    (∫ u in Ioo 0 p, μ.quantile u) + ∫ u in Ioo p 1, μ.quantile u = ∫ x, x ∂μ := by
  have hint : IntegrableOn μ.quantile (Ioo 0 1) := (integrableOn_quantile_iff μ).2 hμ
  rw [← setIntegral_quantile_eq_integral μ]
  rcases le_or_gt p 0 with hp0 | hp0
  · -- No level lies in `Ioo 0 p`, and the quantile function vanishes on `Ioc p 0`.
    rw [Ioo_eq_empty (not_lt.2 hp0), setIntegral_empty, zero_add]
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
      (Ioo_subset_Ioo_left hp0) fun u hu ↦
        μ.quantile_of_nonpos (not_lt.1 fun h ↦ hu.2 ⟨h, hu.1.2⟩)
  rcases le_or_gt 1 p with hp1 | hp1
  · -- No level lies in `Ioo p 1`, and the quantile function vanishes on `Ioo 1 p`.
    rw [Ioo_eq_empty (not_lt.2 hp1), setIntegral_empty, add_zero]
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioo.nullMeasurableSet
      (Ioo_subset_Ioo_right hp1) ?_
    filter_upwards [volume.ae_ne (1 : ℝ)] with u hu1 hu
    exact μ.quantile_of_one_lt (lt_of_le_of_ne (not_lt.1 fun h ↦ hu.2 ⟨hu.1.1, h⟩) hu1.symm)
  · -- Split `Ioo 0 1` at `p`; the level `p` itself is a null set.
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← Ioc_union_Ioo_eq_Ioo hp0.le hp1,
      setIntegral_union (Ioc_disjoint_Ioi_same.mono_right Ioo_subset_Ioi_self) measurableSet_Ioo
        (hint.mono_set (Ioc_subset_Ioo_right hp1)) (hint.mono_set (Ioo_subset_Ioo_left hp0.le))]

/-- The stop-loss transform of a law with finite first moment at a threshold `t` is the upper
quantile integral at the level `p = cdf μ t`, less `(1 - p) t`. -/
theorem integral_max_sub_zero_eq_setIntegral_quantile_sub (hμ : Integrable id μ) (t : ℝ) :
    ∫ x, max (x - t) 0 ∂μ =
      (∫ u in Ioo (cdf μ t) 1, μ.quantile u) - (1 - cdf μ t) * t := by
  rw [setIntegral_quantile_eq_of_forall hμ (cdf_nonneg μ t) (cdf_le_one μ t)
    (fun u hu hut ↦ (quantile_le_iff μ hu.1 hu.2).2 hut)
    (fun u hu ↦ ((lt_quantile_iff μ ((cdf_nonneg μ t).trans_lt hu.1) hu.2).2 hu.1).le)]
  ring

end MeasureTheory.Measure
