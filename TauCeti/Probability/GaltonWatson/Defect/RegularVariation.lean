/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Probability.GaltonWatson.Defect.Basic
public import TauCeti.Analysis.Asymptotics.RegularVariation.Karamata
public import TauCeti.Analysis.SpecificLimits.GeometricSubsequence
import TauCeti.Topology.Order.Monotone.JointContinuity
import TauCeti.Topology.Algebra.Order.Field
/-!
# Regular variation of the generating-function defect
Let `f = pgf id ν` and let the defect be `D u = f (1 - u) - (1 - u)`. For a probability offspring
law whose defect `D` is regularly varying at `0` with index `α > 1`, the law is critical and
`t ↦ D (t⁻¹)` is regularly varying; a fixed-scale defect limit along a divergent norming gives this
regular variation, and `∫ 1 / D` has the Karamata asymptotic. -/
public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology BoundedContinuousFunction
open TauCeti.Probability
namespace MeasureTheory.Measure
private noncomputable def pgfDefectInvKernel (ν : Measure ℕ) (t : ℝ) : ℝ :=
  (Ici (1 : ℝ)).piecewise (fun t => ((t ^ 2) * ν.pgfDefect t⁻¹)⁻¹) (fun _ => 1) t
end MeasureTheory.Measure
namespace TauCeti.Probability
open MeasureTheory.Measure
/-- If `ν.pgfDefect` is regularly varying at `0`, then `ν ≠ δ₁`. -/
theorem measure_singleton_one_ne_one_of_tendsto_pgfDefect_mul_div {ν : Measure ℕ}
  [IsProbabilityMeasure ν] {α : ℝ} (hDvar : ∀ c : ℝ, 0 < c → Tendsto (fun u : ℝ => ν.pgfDefect (c *
  u) / ν.pgfDefect u) (𝓝[>] (0 : ℝ)) (𝓝 (c ^ α))) : ν {1} ≠ 1 := by
  intro h1; have hDzero (u : ℝ) : ν.pgfDefect u = 0 :=
    pgfDefect_eq_zero_of_measure_singleton_eq_one h1 u
  have hlim := hDvar 1 one_pos; simp only [one_mul, hDzero, zero_div, Real.one_rpow] at hlim
  have hconst : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_const_nhds
  have huniq : (0 : ℝ) = 1 := tendsto_nhds_unique hconst hlim; norm_num at huniq
private theorem tendsto_pgfDefect_two_mul_div_of_offspringMean_lt_one {ν : Measure ℕ}
    [IsProbabilityMeasure ν] (hlt : ν.offspringMean < 1) :
    Tendsto (fun u : ℝ => ν.pgfDefect (2 * u) / ν.pgfDefect u) (𝓝[>] (0 : ℝ)) (𝓝 2) := by
  have htop : ν.offspringMean ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hlt.le
  have hm_lt : ν.offspringMean.toReal < 1 := by
    rw [← ENNReal.toReal_one]; exact (ENNReal.toReal_lt_toReal htop ENNReal.one_ne_top).2 hlt
  have hm_ne : (1 : ℝ) - ν.offspringMean.toReal ≠ 0 := by linarith
  have hlim := tendsto_pgfDefect_div_nhdsGT_zero htop
  have h2u : Tendsto (fun u : ℝ => 2 * u) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) :=
    TauCeti.tendsto_const_mul_nhdsGT_zero two_pos
  have hD2 : Tendsto (fun u : ℝ => ν.pgfDefect (2 * u) / (2 * u))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 - ν.offspringMean.toReal)) := by exact (hlim.comp h2u).congr fun u => rfl
  have hval : (1 - ν.offspringMean.toReal) * 2 / (1 - ν.offspringMean.toReal) = 2 := by
    field_simp [hm_ne]
  have hratio : Tendsto (fun u : ℝ => (ν.pgfDefect (2 * u) / (2 * u) * 2) / (ν.pgfDefect u / u))
      (𝓝[>] (0 : ℝ)) (𝓝 2) := by
    have h := (hD2.mul_const 2).div hlim hm_ne; rw [hval] at h; exact h.congr fun u => rfl
  refine hratio.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hlim.eventually_ne hm_ne] with u hu hne
  have hu' : u ≠ 0 := ne_of_gt hu; have hDu : ν.pgfDefect u ≠ 0 := fun h0 => hne (by simp [h0])
  have h2u' : 2 * u ≠ 0 := by positivity
  field_simp [hu', hDu, h2u']
private theorem eventually_pgfDefect_two_mul_div_le_two_of_one_lt_offspringMean {ν : Measure ℕ}
    [IsProbabilityMeasure ν] (hgt : 1 < ν.offspringMean) :
    ∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ), ν.pgfDefect (2 * u) / ν.pgfDefect u ≤ 2 := by
  have hneg := eventually_pgfDefect_neg_of_one_lt_offspringMean hgt
  filter_upwards [self_mem_nhdsWithin, hneg, eventually_nhdsWithin_of_eventually_nhds
      (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with u hu hDneg hu_half
  have hu_pos : (0 : ℝ) < u := hu
  have hD2u_ge := ν.mul_pgfDefect_le (c := 2) (by norm_num) hu_pos (by linarith)
  exact (div_le_iff_of_neg hDneg).2 hD2u_ge
/-- Regular variation of the defect with index `α > 1` forces the offspring law to be critical. -/
theorem offspringMean_eq_one_of_tendsto_pgfDefect_mul_div {ν : Measure ℕ} [IsProbabilityMeasure ν]
  {α : ℝ} (hα : 1 < α) (hDvar : ∀ c : ℝ, 0 < c → Tendsto (fun u : ℝ => ν.pgfDefect (c * u) /
  ν.pgfDefect u) (𝓝[>] (0 : ℝ)) (𝓝 (c ^ α))) : ν.offspringMean = 1 := by
  have hlt_exp : (2 : ℝ) < (2 : ℝ) ^ α := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hα
  by_contra hcrit; rcases lt_or_gt_of_ne hcrit with hlt | hgt
  · have hratio_final := tendsto_pgfDefect_two_mul_div_of_offspringMean_lt_one hlt
    have heq : (2 : ℝ) ^ α = 2 := tendsto_nhds_unique (hDvar 2 two_pos) hratio_final; linarith
  · have hle := eventually_pgfDefect_two_mul_div_le_two_of_one_lt_offspringMean hgt
    have hgt_ev : ∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ), (2 : ℝ) < ν.pgfDefect (2 * u) / ν.pgfDefect u :=
      (hDvar 2 two_pos).eventually (Ioi_mem_nhds hlt_exp)
    obtain ⟨u, hle_u, hgt_u⟩ := (hle.and hgt_ev).exists; linarith
/-- If the defect is regularly varying of index `α` at `0`, then for `x > 0` the ratio
`D (x t)⁻¹ / D t⁻¹` tends to `x ^ (-α)` as `t → ∞`. -/
private theorem tendsto_pgfDefect_inv_ratio {ν : Measure ℕ} {α x : ℝ} (hx : 0 < x)
    (hDvar : ∀ c : ℝ, 0 < c → Tendsto (fun u : ℝ => ν.pgfDefect (c * u) / ν.pgfDefect u)
      (𝓝[>] (0 : ℝ)) (𝓝 (c ^ α))) :
    Tendsto (fun t : ℝ => ν.pgfDefect (t * x)⁻¹ / ν.pgfDefect t⁻¹) atTop (𝓝 (x ^ (-α))) := by
  have hcomp := (hDvar x⁻¹ (inv_pos.mpr hx)).comp tendsto_inv_atTop_nhdsGT_zero
  have hpow : (x⁻¹) ^ α = x ^ (-α) := by rw [Real.inv_rpow hx.le, ← Real.rpow_neg hx.le]
  rw [hpow] at hcomp
  refine hcomp.congr' ?_
  filter_upwards with t; simp only [Function.comp_apply]
  congr 1; field_simp [hx.ne']
/-- If `ν.pgfDefect` is regularly varying of index `α` at `0` and `ν.offspringMean ≤ 1`, then
`t ↦ ν.pgfDefect t⁻¹` is regularly varying of index `-α`. -/
theorem isRegularlyVarying_pgfDefect_inv {ν : Measure ℕ} [IsProbabilityMeasure ν] {α : ℝ}
    (hmean : ν.offspringMean ≤ 1)
    (hDvar : ∀ c : ℝ, 0 < c → Tendsto (fun u : ℝ => ν.pgfDefect (c * u) / ν.pgfDefect u)
      (𝓝[>] (0 : ℝ)) (𝓝 (c ^ α))) : IsRegularlyVarying (-α) (fun t : ℝ => ν.pgfDefect t⁻¹) := by
  have h1 := measure_singleton_one_ne_one_of_tendsto_pgfDefect_mul_div hDvar; refine ⟨?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have htpos : 0 < t := lt_of_lt_of_le one_pos ht
    exact ν.pgfDefect_pos hmean h1 ⟨inv_pos.mpr htpos, inv_le_one_of_one_le₀ ht⟩
  · intro x hx
    exact tendsto_pgfDefect_inv_ratio hx hDvar
private theorem continuousOn_pgfDefect_inv {ν : Measure ℕ} [IsProbabilityMeasure ν] :
    ContinuousOn (fun t : ℝ => ν.pgfDefect t⁻¹) (Set.Ici (1 : ℝ)) := by
  have hinv_cont : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Ici (1 : ℝ)) := by
    refine continuousOn_inv₀.mono ?_; intro t ht
    have htpos : 0 < t := lt_of_lt_of_le one_pos ht; simp [htpos.ne']
  refine (ν.continuousOn_pgfDefect).comp hinv_cont ?_; intro t ht
  have htpos : 0 < t := lt_of_lt_of_le one_pos ht
  exact ⟨inv_nonneg.mpr htpos.le, inv_le_one_of_one_le₀ ht⟩
private theorem pgfDefectInvKernel_of_one_le (ν : Measure ℕ) {t : ℝ} (ht : 1 ≤ t) :
    pgfDefectInvKernel ν t = ((t ^ 2) * ν.pgfDefect t⁻¹)⁻¹ := by
  simp [pgfDefectInvKernel, Set.piecewise, ht]
private theorem isRegularlyVarying_pgfDefectInvKernel {ν : Measure ℕ} [IsProbabilityMeasure ν]
    {α : ℝ} (hmean : ν.offspringMean ≤ 1)
    (hDvar : ∀ c : ℝ, 0 < c → Tendsto (fun u : ℝ => ν.pgfDefect (c * u) / ν.pgfDefect u)
      (𝓝[>] (0 : ℝ)) (𝓝 (c ^ α))) : IsRegularlyVarying (α - 2) (pgfDefectInvKernel ν) := by
  have hD : IsRegularlyVarying (-α) (fun t : ℝ => ν.pgfDefect t⁻¹) :=
    isRegularlyVarying_pgfDefect_inv hmean hDvar
  have hmul : IsRegularlyVarying (2 + -α) (fun t : ℝ => t ^ (2 : ℝ) * ν.pgfDefect t⁻¹) :=
    (isRegularlyVarying_rpow (2 : ℝ)).mul hD
  have hinv := hmul.inv
  have hidx : -(2 + -α) = α - 2 := by ring
  rw [hidx] at hinv; refine hinv.congr ?_; filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  rw [pgfDefectInvKernel_of_one_le ν ht, Real.rpow_two]
private theorem tendsto_integral_pgfDefectInvKernel_mul {ν : Measure ℕ} [IsProbabilityMeasure ν] {α
  : ℝ} (hα : 1 < α) (hDvar : ∀ c : ℝ, 0 < c → Tendsto (fun u : ℝ => ν.pgfDefect (c * u) /
  ν.pgfDefect u) (𝓝[>] (0 : ℝ)) (𝓝 (c ^ α))) : Tendsto (fun t : ℝ => (∫ s in (1 : ℝ)..t,
  pgfDefectInvKernel ν s) * ((α - 1) * t * ν.pgfDefect t⁻¹)) atTop (𝓝 1) := by
  have hmean : ν.offspringMean ≤ 1 :=
    (offspringMean_eq_one_of_tendsto_pgfDefect_mul_div hα hDvar).le
  have h1 := measure_singleton_one_ne_one_of_tendsto_pgfDefect_mul_div hDvar
  -- Stage 1: regularity, continuity and local integrability of pgfDefectInvKernel on [1, ∞).
  have hUvar : IsRegularlyVarying (α - 2) (pgfDefectInvKernel ν) :=
    isRegularlyVarying_pgfDefectInvKernel hmean hDvar
  have hUform : ∀ t : ℝ, 1 ≤ t → pgfDefectInvKernel ν t = ((t ^ 2) * ν.pgfDefect t⁻¹)⁻¹ :=
    fun t ht => pgfDefectInvKernel_of_one_le ν ht
  have hDcontInv : ContinuousOn (fun t : ℝ => ν.pgfDefect t⁻¹) (Ici (1 : ℝ)) :=
    continuousOn_pgfDefect_inv (ν := ν)
  have hgcont : ContinuousOn (fun t : ℝ => t ^ 2 * ν.pgfDefect t⁻¹) (Ici (1 : ℝ)) := by
    exact (continuous_pow 2).continuousOn.mul hDcontInv
  have hfcont : ContinuousOn (fun t : ℝ => ((t ^ 2) * ν.pgfDefect t⁻¹)⁻¹) (Ici (1 : ℝ)) := by
    refine hgcont.inv₀ ?_; intro t ht
    have htpos : 0 < t := lt_of_lt_of_le one_pos ht; have hDpos : 0 < ν.pgfDefect t⁻¹ :=
      ν.pgfDefect_pos hmean h1 ⟨inv_pos.mpr htpos, inv_le_one_of_one_le₀ ht⟩
    exact (mul_pos (sq_pos_of_pos htpos) hDpos).ne'
  have hUmeas : Measurable (pgfDefectInvKernel ν) :=
    hfcont.measurable_piecewise continuousOn_const measurableSet_Ici
  have hUcont : ContinuousOn (pgfDefectInvKernel ν) (Ici (1 : ℝ)) :=
    hfcont.congr fun t ht => hUform t ht
  have hint : ∀ x : ℝ, IntegrableOn (pgfDefectInvKernel ν) (Ioc (1 : ℝ) x) := fun x =>
    (hUcont.mono (show Icc (1 : ℝ) x ⊆ Ici (1 : ℝ) from fun _ ht => ht.1)).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  -- Stage 2: Karamata's theorem gives the integral asymptotic of `pgfDefectInvKernel`.
  have hρ : -1 ≤ α - 2 := by linarith
  have hK := hUvar.tendsto_mul_div_integral (c := (1 : ℝ)) hUmeas hint hρ
  have hKloc : α - 2 + 1 = α - 1 := by ring
  rw [hKloc] at hK; have hKinv := hK.inv₀ (by linarith : α - 1 ≠ 0)
  -- Stage 3: invert the asymptotic and rewrite it in terms of the defect.
  have hratio_event : ∀ᶠ t : ℝ in atTop,
    (t * pgfDefectInvKernel ν t / ∫ s in (1 : ℝ)..t, pgfDefectInvKernel ν s)⁻¹
    = (∫ s in (1 : ℝ)..t, pgfDefectInvKernel ν s) * (t * ν.pgfDefect t⁻¹) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have htpos : 0 < t := lt_of_lt_of_le one_pos ht; have hDpos : 0 < ν.pgfDefect t⁻¹ :=
      ν.pgfDefect_pos hmean h1 ⟨inv_pos.mpr htpos, inv_le_one_of_one_le₀ ht⟩
    rw [hUform t ht]
    have hprod : t * ((t ^ 2) * ν.pgfDefect t⁻¹)⁻¹ = (t * ν.pgfDefect t⁻¹)⁻¹ := by
      field_simp [htpos.ne', hDpos.ne']
    rw [hprod, inv_div, div_eq_mul_inv, inv_inv]
  have hKprod : Tendsto (fun t : ℝ => (∫ s in (1 : ℝ)..t, pgfDefectInvKernel ν s) *
      (t * ν.pgfDefect t⁻¹)) atTop (𝓝 ((α - 1)⁻¹)) := by
    refine hKinv.congr' ?_; filter_upwards [hratio_event] with t ht; exact ht
  have hmul := hKprod.const_mul (α - 1)
  have hval : (α - 1) * (α - 1)⁻¹ = 1 := mul_inv_cancel₀ (by linarith : α - 1 ≠ 0)
  rw [hval] at hmul; refine hmul.congr' ?_; filter_upwards with t; ring
private theorem integral_pgfDefectInvKernel_eq_integral_inv_pgfDefect {ν : Measure ℕ} {t : ℝ} (ht :
  1 ≤ t) : (∫ s in (1 : ℝ)..t, pgfDefectInvKernel ν s) = ∫ u in t⁻¹..1, (ν.pgfDefect u)⁻¹ := by
  let f : ℝ → ℝ := fun s => s⁻¹; let f' : ℝ → ℝ := fun s => -(s ^ 2)⁻¹
  let g : ℝ → ℝ := fun u => (ν.pgfDefect u)⁻¹
  have hf : ContinuousOn f (uIcc 1 t) := by
    rw [uIcc_of_le ht]; refine continuousOn_inv₀.mono ?_; intro s hs
    have hspos : 0 < s := lt_of_lt_of_le one_pos hs.1; simp [hspos.ne']
  have hff' : ∀ x ∈ Ioo (min (1 : ℝ) t) (max (1 : ℝ) t), HasDerivAt f (f' x) x := by
    intro x hx; rw [min_eq_left ht, max_eq_right ht] at hx
    have hxpos : 0 < x := lt_trans zero_lt_one hx.1
    simpa only [f, f'] using hasDerivAt_inv hxpos.ne'
  have hf' : ∀ x ∈ Ioo (min (1 : ℝ) t) (max (1 : ℝ) t), f' x ≤ 0 := by
    intro x _hx; simp only [f']; exact neg_nonpos.mpr (inv_nonneg.mpr (sq_nonneg x))
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (a := (1 : ℝ)) (b := t) (f := f) (f' := f') (g := g) hf hff' hf'
  have hL : (∫ x in (1 : ℝ)..t, (g ∘ f) x * f' x) =
      -(∫ x in (1 : ℝ)..t, pgfDefectInvKernel ν x) := by
    rw [← intervalIntegral.integral_neg]; apply intervalIntegral.integral_congr; intro x hx
    have hx1 : 1 ≤ x := (uIcc_of_le ht ▸ hx).1
    have hUformx : pgfDefectInvKernel ν x = ((x ^ 2) * ν.pgfDefect x⁻¹)⁻¹ :=
      pgfDefectInvKernel_of_one_le ν hx1
    simp only [Function.comp_apply, f, f', g, hUformx]; rw [mul_inv]; ring
  have hR : (∫ u in f 1..f t, g u) = -(∫ u in t⁻¹..1, g u) := by
    simp only [f, inv_one]; exact intervalIntegral.integral_symm (t⁻¹) 1
  rw [hL, hR] at hsub; exact neg_inj.mp hsub
/-- If `α > 1` and `D` is regularly varying of index `α` at `0`, then
`(∫ u in s..1, (ν.pgfDefect u)⁻¹) * ((α - 1) * D s / s) → 1` as `s → 0⁺`. -/
theorem tendsto_integral_inv_pgfDefect_mul {ν : Measure ℕ} [IsProbabilityMeasure ν] {α : ℝ} (hα : 1
  < α) (hDvar : ∀ c : ℝ, 0 < c → Tendsto (fun u : ℝ => ν.pgfDefect (c * u) / ν.pgfDefect u) (𝓝[>] (0
  : ℝ)) (𝓝 (c ^ α))) : Tendsto (fun s : ℝ => (∫ u in s..(1 : ℝ), (ν.pgfDefect u)⁻¹) * ((α - 1) *
  ν.pgfDefect s / s)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hU := tendsto_integral_pgfDefectInvKernel_mul hα hDvar
  have hcomp := hU.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)); have hev : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
      (∫ x in (1 : ℝ)..s⁻¹, pgfDefectInvKernel ν x) * ((α - 1) * s⁻¹ * ν.pgfDefect (s⁻¹)⁻¹) =
        (∫ u in s..(1 : ℝ), (ν.pgfDefect u)⁻¹) * ((α - 1) * ν.pgfDefect s / s) := by
    have hle_ev : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), s ≤ 1 :=
      eventually_nhdsWithin_of_eventually_nhds (Iic_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    filter_upwards [self_mem_nhdsWithin, hle_ev] with s hs hle; have hspos : 0 < s := hs
    have hs1 : s ≤ 1 := hle; have hsinv1 : 1 ≤ s⁻¹ := (one_le_inv₀ hspos).2 hs1
    have hsub := integral_pgfDefectInvKernel_eq_integral_inv_pgfDefect (ν := ν) hsinv1; rw [hsub]
    have hinv_inv : (s⁻¹)⁻¹ = s := inv_inv s; rw [hinv_inv]; field_simp [hspos.ne']
  refine hcomp.congr' ?_; exact hev.mono fun s hs => hs
/-- If `D = ν.pgfDefect` is regularly varying of index `α` at `0`, and `u → 0⁺` with
`v / u → c > 0`, then `D (v j) / D (u j) → c ^ α`. -/
theorem tendsto_pgfDefect_div_of_tendsto_div {ν : Measure ℕ} [IsProbabilityMeasure ν] {α :
  ℝ} (hDvar : ∀ c : ℝ, 0 < c → Tendsto (fun u : ℝ => ν.pgfDefect (c *
  u) / ν.pgfDefect u) (𝓝[>] (0 : ℝ)) (𝓝 (c ^ α))) {ι : Type*} {l : Filter ι} {u v : ι → ℝ} (hu :
  Tendsto u l (𝓝[>] (0 : ℝ))) {c : ℝ} (hv_ratio : Tendsto (fun j : ι => v j / u j) l (𝓝 c)) (hc : 0
  < c) : Tendsto (fun j : ι => ν.pgfDefect (v j) / ν.pgfDefect (u j)) l (𝓝 (c ^ α)) := by
  have hf : Tendsto (fun j : ι => (u j)⁻¹) l atTop := hu.inv_tendsto_nhdsGT_zero
  have hgf : Tendsto (fun j : ι => (v j)⁻¹ / (u j)⁻¹) l (𝓝 c⁻¹) := by
    refine (hv_ratio.inv₀ hc.ne').congr fun j => ?_
    rw [inv_div, div_eq_mul_inv, div_eq_mul_inv, inv_inv]; ring
  have hval : (c⁻¹) ^ (-α) = c ^ α := by rw [Real.inv_rpow hc.le, Real.rpow_neg hc.le, inv_inv]
  by_cases hmean : ν.offspringMean ≤ 1
  · have hlim := (isRegularlyVarying_pgfDefect_inv hmean hDvar).tendsto_comp_div_of_tendsto_div
      ⟨1, (continuousOn_pgfDefect_inv (ν := ν)).domRestrict.measurable⟩ (inv_pos.mpr hc) hf hgf
    rw [hval] at hlim; refine hlim.congr fun j => by simp only [inv_inv]
  · have hgt : 1 < ν.offspringMean := lt_of_not_ge hmean
    let U : ℝ → ℝ := fun t => -ν.pgfDefect t⁻¹
    have hU : IsRegularlyVarying (-α) U := by
      have hneg := eventually_pgfDefect_neg_of_one_lt_offspringMean hgt
      refine ⟨by
        filter_upwards [tendsto_inv_atTop_nhdsGT_zero.eventually hneg] with t ht
        exact neg_pos.mpr ht, fun x hx => ?_⟩
      refine (tendsto_pgfDefect_inv_ratio hx hDvar).congr fun t => ?_
      dsimp only [U]; rw [neg_div_neg_eq]
    have hlim := hU.tendsto_comp_div_of_tendsto_div
      ⟨1, (continuousOn_pgfDefect_inv (ν := ν)).neg.domRestrict.measurable⟩ (inv_pos.mpr hc) hf hgf
    rw [hval] at hlim; refine hlim.congr fun j => ?_
    simpa only [U, inv_inv] using neg_div_neg_eq (ν.pgfDefect (v j)) (ν.pgfDefect (u j))
private theorem monotoneOn_pgfDefect_mul {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hmean : ν.offspringMean ≤ 1) {c s : ℝ} (hc : 0 < c) (hs0 : 0 ≤ s) (hs : 2 * c * s ≤ 1) :
    MonotoneOn (fun w : ℝ => ν.pgfDefect (w * s)) (Set.Ioo (c / 2) (2 * c)) := by
  have hmem : ∀ w ∈ Set.Ioo (c / 2) (2 * c), w * s ∈ Set.Icc (0 : ℝ) 1 := by
    intro w hw; refine ⟨mul_nonneg (by linarith [hw.1]) hs0, ?_⟩
    calc w * s ≤ (2 * c) * s := by gcongr; exact hw.2.le
      _ ≤ 1 := hs
  intro y hy z hz hyz
  exact ν.monotoneOn_pgfDefect hmean (hmem y hy) (hmem z hz) (mul_le_mul_of_nonneg_right hyz hs0)
private theorem tendsto_natCast_mul_pgfDefect_succ {ν : Measure ℕ} {α : ℝ}
  {B : ℕ → ℝ} (hDlim : ∀ y : ℝ, 0 < y → Tendsto (fun n : ℕ => (n : ℝ) * ν.pgfDefect (y / B n)) atTop
  (𝓝 (y ^ α))) : Tendsto (fun n : ℕ => (n : ℝ) * ν.pgfDefect (1 / B (n + 1))) atTop (𝓝 1) := by
  have hD1 : Tendsto (fun n : ℕ => (n : ℝ) * ν.pgfDefect (1 / B n)) atTop (𝓝 1) := by
    simpa using hDlim 1 one_pos
  have hD1s : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * ν.pgfDefect (1 / B (n + 1)))
      atTop (𝓝 1) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      hD1.comp (tendsto_add_atTop_nat 1)
  have h := (tendsto_natCast_div_add_atTop (1 : ℝ)).mul hD1s
  rw [mul_one] at h; refine h.congr' (Eventually.of_forall fun n => ?_)
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [Nat.cast_add, Nat.cast_one]; field_simp [hn]
private theorem offspringMean_le_one_of_tendsto_natCast_mul_pgfDefect {ν : Measure ℕ}
    [IsProbabilityMeasure ν] {α : ℝ} {B : ℕ → ℝ} (hBtop : Tendsto B atTop atTop) (hDlim : ∀ y : ℝ,
    0 < y → Tendsto (fun n : ℕ => (n : ℝ) * ν.pgfDefect (y / B n)) atTop (𝓝 (y ^ α))) :
    ν.offspringMean ≤ 1 := by
  by_contra hnot; have hgt : 1 < ν.offspringMean := lt_of_not_ge hnot
  have hneg := eventually_pgfDefect_neg_of_one_lt_offspringMean hgt
  have hneg_n : ∀ᶠ n : ℕ in atTop, (n : ℝ) * ν.pgfDefect (1 / B n) ≤ 0 := by
    have hcomp : ∀ᶠ n : ℕ in atTop, ν.pgfDefect ((B n)⁻¹) < 0 :=
      (tendsto_inv_atTop_nhdsGT_zero.comp hBtop).eventually hneg
    filter_upwards [hcomp] with n hn
    have hD : ν.pgfDefect (1 / B n) < 0 := by simpa only [one_div] using hn
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hD.le
  have hpos_n : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) * ν.pgfDefect (1 / B n) := by
    have h1 := hDlim 1 one_pos
    rw [Real.one_rpow] at h1; exact h1.eventually (Ioi_mem_nhds zero_lt_one)
  obtain ⟨n, hn1, hn2⟩ := (hpos_n.and hneg_n).exists; linarith
private theorem tendsto_natCast_mul_pgfDefect_of_scale {ν : Measure ℕ} [IsProbabilityMeasure ν] {α :
  ℝ} {B : ℕ → ℝ} (hDlim : ∀ y : ℝ, 0 < y → Tendsto (fun n : ℕ => (n : ℝ) * ν.pgfDefect (y / B n))
  atTop (𝓝 (y ^ α))) (hBtop : Tendsto B atTop atTop) {u : ℕ → ℝ} {nidx : ℕ → ℕ}
  (hn : Tendsto nidx atTop atTop) {c : ℝ} (hc : 0 < c) (hy : Tendsto (fun k => B (nidx k) * u k)
  atTop (𝓝 c)) : Tendsto (fun k => (nidx k : ℝ) * ν.pgfDefect (u k)) atTop (𝓝 (c ^ α)) := by
  have hmean := offspringMean_le_one_of_tendsto_natCast_mul_pgfDefect hBtop hDlim
  let f : ℝ → ℕ → ℝ := fun y n => (n : ℝ) * ν.pgfDefect (y / B n)
  have hmono : ∀ᶠ n : ℕ in atTop, MonotoneOn (fun y : ℝ => f y n) (Set.Ioo (c / 2) (2 * c)) := by
    filter_upwards [hBtop.eventually_gt_atTop (2 * c)] with n hnB
    have hBn : 0 < B n := by linarith
    have h2c : 2 * c * (B n)⁻¹ ≤ 1 := by rw [mul_inv_le_iff₀ hBn]; linarith
    have h := monotoneOn_pgfDefect_mul hmean hc (inv_nonneg.mpr hBn.le) h2c; intro y hy z hz hyz
    have h' : ν.pgfDefect (y / B n) ≤ ν.pgfDefect (z / B n) := by
      simpa only [div_eq_mul_inv] using h hy hz hyz
    exact mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg n)
  have hcomp := TauCeti.tendsto_comp_nhds_of_monotoneOn (t := c) (g := fun s : ℝ => s ^ α)
    (F := f) (I := Set.Ioo (c / 2) (2 * c)) (Ioo_mem_nhds (by linarith) (by linarith)) hmono
    (Real.continuousAt_rpow_const c α (Or.inl hc.ne'))
    ((eventually_gt_nhds hc).mono fun s hs => by dsimp only [f]; exact hDlim s hs) hy hn
  refine hcomp.congr' ?_; filter_upwards [(hBtop.comp hn).eventually_gt_atTop 0] with k hBk
  have hBk' : 0 < B (nidx k) := by simpa only [Function.comp_apply] using hBk
  simp only [f]
  have harg : B (nidx k) * u k / B (nidx k) = u k := by field_simp [hBk'.ne']
  rw [harg]
private theorem pgfDefect_div_bounds_of_mem_Ioc {ν : Measure ℕ} [IsProbabilityMeasure ν] {u v : ℝ}
  (hu : u ∈ Ioc (0 : ℝ) 1) (hv : v ∈ Ioc (0 : ℝ) 1) (hDv : 0 < ν.pgfDefect v) : min (1 : ℝ)
  (ν.pgfDefect u / ν.pgfDefect v) ≤ u / v ∧
      u / v ≤ max (1 : ℝ) (ν.pgfDefect u / ν.pgfDefect v) := by
  have hu_pos : 0 < u := hu.1; have hv_pos : 0 < v := hv.1
  by_cases huv : u ≤ v
  · have h := ν.monotoneOn_pgfDefect_div hu hv huv
    simp only at h
    rw [div_le_div_iff₀ hu_pos hv_pos] at h
    have hle : ν.pgfDefect u / ν.pgfDefect v ≤ u / v :=
      (div_le_div_iff₀ hDv hv_pos).2 (by simpa only [mul_comm] using h)
    exact ⟨le_trans (min_le_right _ _) hle, le_trans ((div_le_one hv_pos).2 huv) (le_max_left _ _)⟩
  · have hvu : v < u := lt_of_not_ge huv
    have h := ν.monotoneOn_pgfDefect_div hv hu hvu.le
    simp only at h
    rw [div_le_div_iff₀ hv_pos hu_pos] at h
    have hle : u / v ≤ ν.pgfDefect u / ν.pgfDefect v :=
      (div_le_div_iff₀ hv_pos hDv).2 (by simpa only [mul_comm] using h)
    exact ⟨le_trans (min_le_left _ _) ((one_le_div hv_pos).2 hvu.le),
      le_trans hle (le_max_right _ _)⟩
private theorem tendsto_succ_div_of_tendsto_natCast_mul_pgfDefect {ν : Measure ℕ}
  [IsProbabilityMeasure ν] {α : ℝ} {B : ℕ → ℝ} (hBtop : Tendsto B atTop atTop) (hDlim : ∀ y : ℝ, 0 <
  y → Tendsto (fun n : ℕ => (n : ℝ) * ν.pgfDefect (y / B n)) atTop (𝓝 (y ^ α))) : Tendsto (fun n : ℕ
  => B (n + 1) / B n) atTop (𝓝 1) := by
  -- Stage 1: the defect ratio at consecutive reciprocal normings tends to `1`.
  have hD1 : Tendsto (fun n : ℕ => (n : ℝ) * ν.pgfDefect (1 / B n)) atTop (𝓝 1) := by
    simpa using hDlim 1 one_pos
  have hDsucc := tendsto_natCast_mul_pgfDefect_succ hDlim
  have hratio : Tendsto (fun n : ℕ => ν.pgfDefect (1 / B n) /
      ν.pgfDefect (1 / B (n + 1))) atTop (𝓝 1) := by
    have h := hD1.div hDsucc one_ne_zero; rw [div_one] at h
    refine h.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hn)
    simp only [Pi.div_apply]; field_simp [hnR]
  have hB1 : ∀ᶠ n : ℕ in atTop, 1 < B n := hBtop.eventually_gt_atTop 1
  have hB1s : ∀ᶠ n : ℕ in atTop, 1 < B (n + 1) :=
    (hBtop.comp (tendsto_add_atTop_nat 1)).eventually_gt_atTop 1
  have hDpos : ∀ᶠ n : ℕ in atTop,
      0 < ν.pgfDefect (1 / B n) ∧ 0 < ν.pgfDefect (1 / B (n + 1)) := by
    have h1 := hD1.eventually (Ioi_mem_nhds zero_lt_one)
    have h2 := hDsucc.eventually (Ioi_mem_nhds zero_lt_one); filter_upwards [h1, h2] with n hn1 hn2
    exact ⟨pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg n),
      pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg n)⟩
  -- Stage 2: monotonicity of `D u / u` compares the reciprocal normings with their defect ratio.
  have hbounds : ∀ᶠ n : ℕ in atTop, min (1 : ℝ) (ν.pgfDefect (1 / B n) / ν.pgfDefect (1 / B (n +
    1))) ≤ B (n + 1) / B n ∧ B (n + 1) / B n ≤ max (1 : ℝ) (ν.pgfDefect (1 / B n) /
        ν.pgfDefect (1 / B (n + 1))) := by
    filter_upwards [hB1, hB1s, hDpos] with n hBn hBsn hDn
    have hBnpos : 0 < B n := by linarith
    have hBsnon : 0 < B (n + 1) := by linarith
    have hu : (1 : ℝ) / B n ∈ Ioc (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩; rw [div_le_one hBnpos]; exact hBn.le
    have hv : (1 : ℝ) / B (n + 1) ∈ Ioc (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩; rw [div_le_one hBsnon]; exact hBsn.le
    have hratio_eq : (1 / B n) / (1 / B (n + 1)) = B (n + 1) / B n := by
      field_simp [hBnpos.ne', hBsnon.ne']
    have h := pgfDefect_div_bounds_of_mem_Ioc (ν := ν) hu hv hDn.2
    simpa only [hratio_eq] using h
  have hmin : Tendsto (fun n : ℕ => min (1 : ℝ) (ν.pgfDefect (1 / B n) /
      ν.pgfDefect (1 / B (n + 1)))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).min hratio
  have hmax : Tendsto (fun n : ℕ => max (1 : ℝ) (ν.pgfDefect (1 / B n) /
      ν.pgfDefect (1 / B (n + 1)))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).max hratio
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin hmax
    (hbounds.mono fun _ h => h.1) (hbounds.mono fun _ h => h.2)
/-- If `B n → ∞` and `n * ν.pgfDefect (y / B n) → y ^ α` for every `y > 0`, then `D = ν.pgfDefect`
is regularly varying of index `α`: `D (c * u) / D u → c ^ α` for every `c > 0`. -/
theorem _root_.Filter.Tendsto.pgfDefect_mul_div_nhdsGT_zero {ν : Measure ℕ} [IsProbabilityMeasure ν]
  {α : ℝ} {B : ℕ → ℝ} (hBtop : Tendsto B atTop atTop) (hDlim : ∀ y : ℝ, 0 < y → Tendsto (fun n : ℕ
  => (n : ℝ) * ν.pgfDefect (y / B n)) atTop (𝓝 (y ^ α))) {c : ℝ} (hc : 0 < c) : Tendsto (fun u : ℝ
  => ν.pgfDefect (c * u) / ν.pgfDefect u) (𝓝[>] (0 : ℝ)) (𝓝 (c ^ α)) := by
  have hBratio := tendsto_succ_div_of_tendsto_natCast_mul_pgfDefect hBtop hDlim
  refine tendsto_iff_seq_tendsto.2 fun t ht => ?_
  have hBunb : ¬ BddAbove (Set.range B) := not_bddAbove_of_tendsto_atTop hBtop
  obtain ⟨nidx, hnidx_tendsto, hy_norm⟩ :=
    TauCeti.exists_tendsto_atTop_tendsto_mul_nhds_one hBunb hBratio ht
  have hDu : Tendsto (fun j : ℕ => (nidx j : ℝ) * ν.pgfDefect (t j)) atTop (𝓝 1) := by
    simpa using tendsto_natCast_mul_pgfDefect_of_scale hDlim hBtop hnidx_tendsto one_pos hy_norm
  have hratio : Tendsto (fun j : ℕ => (c * t j) / t j) atTop (𝓝 c) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ht.eventually self_mem_nhdsWithin] with j hj; field_simp [hj.ne']
  have hy_v : Tendsto (fun j : ℕ => B (nidx j) * (c * t j)) atTop (𝓝 c) := by
    have h := hy_norm.mul hratio; rw [one_mul] at h
    refine h.congr' ?_; filter_upwards [ht.eventually self_mem_nhdsWithin] with j hj
    have hj_ne := hj.ne'; field_simp [hj_ne]
  have hDv : Tendsto (fun j : ℕ => (nidx j : ℝ) * ν.pgfDefect (c * t j)) atTop
      (𝓝 (c ^ α)) := tendsto_natCast_mul_pgfDefect_of_scale hDlim hBtop hnidx_tendsto hc hy_v
  have hratio_aux : Tendsto (fun j : ℕ => ((nidx j : ℝ) * ν.pgfDefect (c * t j)) /
      ((nidx j : ℝ) * ν.pgfDefect (t j))) atTop (𝓝 (c ^ α)) := by
    have h := hDv.div hDu one_ne_zero; rw [div_one] at h
    exact h.congr fun j => by simp only [Pi.div_apply]
  refine hratio_aux.congr' ?_; filter_upwards [hnidx_tendsto.eventually_gt_atTop 0] with j hnj
  have hnz : (nidx j : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hnj)
  exact mul_div_mul_left _ _ hnz
end TauCeti.Probability
