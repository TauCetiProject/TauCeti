/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Probability.GaltonWatson.Defect
public import TauCeti.Probability.GaltonWatson.Survival.Ratio
public import TauCeti.Analysis.Asymptotics.RegularVariation.Karamata
public import TauCeti.Analysis.SpecificLimits.GeometricSubsequence
import TauCeti.Analysis.SpecificLimits.Averaging
import TauCeti.Topology.Order.Monotone.JointContinuity
/-!
# Slack's survival estimate
For an offspring law whose defect `D u = f (1 - u) - (1 - u)` is regularly varying at `0` with index
`α > 1`, the law is critical and `s j = 1 - f^[j] 0` satisfies `j * D (s j) / s j → 1 / (α - 1)`.
A sufficient criterion for regular variation of `D` is the fixed-scale defect limit along a
divergent norming sequence (`Filter.Tendsto.pgfDefect_mul_div_nhdsGT_zero`, whose consecutive
norming ratio is derived from the limit); `Survival/Stable.lean` uses it to apply Slack's estimate.
## References
* R. S. Slack, *A branching process with mean one and possibly infinite variance*, Z.
  Wahrscheinlichkeitstheorie verw. Gebiete 9 (1968), 139–145. The proof here is independent, by
  comparison with `∫ du / D u` and Karamata's theorem.
* I. Kortchemski, *random-trees-lean* v1.0.1, github.com/igor-kortchemski/random-trees-lean, and *A
  simple proof of Duquesne's theorem on contour processes of conditioned Galton–Watson trees*,
  Séminaire de Probabilités XLV (2013), 537–558; earlier Lean formalization; the proof here is
  independent. -/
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
  intro h1
  have hpgf : pgf id ν = id := funext (pgf_apply_eq_self_of_measure_singleton_eq_one h1)
  have hDzero (u : ℝ) : ν.pgfDefect u = 0 := by
    rw [MeasureTheory.Measure.pgfDefect_def, hpgf]; simp only [id_eq, sub_self]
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
  have h2u : Tendsto (fun u : ℝ => 2 * u) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := (tendsto_const_nhds (x := (2 : ℝ))).mul
        (tendsto_id : Tendsto (fun u : ℝ => u) (𝓝 0) (𝓝 0))
      have hc : Tendsto (fun u : ℝ => 2 * u) (𝓝 0) (𝓝 0) := by simpa using h
      exact hc.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact mul_pos two_pos hu
  have hD2 : Tendsto (fun u : ℝ => ν.pgfDefect (2 * u) / (2 * u))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 - ν.offspringMean.toReal)) := by exact (hlim.comp h2u).congr fun u => rfl
  have hval : (1 - ν.offspringMean.toReal) * 2 / (1 - ν.offspringMean.toReal) = 2 := by
    field_simp [hm_ne]
  have hratio : Tendsto (fun u : ℝ => (ν.pgfDefect (2 * u) / (2 * u) * 2) / (ν.pgfDefect u / u))
      (𝓝[>] (0 : ℝ)) (𝓝 2) := by
    have h := (hD2.mul_const 2).div hlim hm_ne; rw [hval] at h
    exact h.congr fun u => rfl
  refine hratio.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hlim.eventually_ne hm_ne] with u hu hne
  have hu' : u ≠ 0 := ne_of_gt hu
  have hDu : ν.pgfDefect u ≠ 0 := fun h0 => hne (by simp [h0])
  have h2u' : 2 * u ≠ 0 := by positivity
  field_simp [hu', hDu, h2u']
private theorem eventually_pgfDefect_two_mul_div_le_two_of_one_lt_offspringMean {ν : Measure ℕ}
    [IsProbabilityMeasure ν] (hgt : 1 < ν.offspringMean) :
    ∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ), ν.pgfDefect (2 * u) / ν.pgfDefect u ≤ 2 := by
  have hneg := eventually_pgfDefect_neg_of_one_lt_offspringMean hgt
  filter_upwards [self_mem_nhdsWithin, hneg, eventually_nhdsWithin_of_eventually_nhds
      (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with u hu hDneg hu_half
  have hu_pos : (0 : ℝ) < u := hu
  have h2u_pos : (0 : ℝ) < 2 * u := by positivity
  have hmono := ν.monotoneOn_pgfDefect_div ⟨hu_pos, by linarith⟩
    ⟨h2u_pos, by linarith⟩ (by linarith)
  have hcross := (div_le_div_iff₀ hu_pos h2u_pos).1 hmono
  have hD2u_ge : 2 * ν.pgfDefect u ≤ ν.pgfDefect (2 * u) := by
    have h' : (2 * ν.pgfDefect u) * u ≤ ν.pgfDefect (2 * u) * u := by
      calc (2 * ν.pgfDefect u) * u = ν.pgfDefect u * (2 * u) := by ring
        _ ≤ ν.pgfDefect (2 * u) * u := hcross
    exact le_of_mul_le_mul_right h' hu_pos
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
    have hcomp := (hDvar x⁻¹ (inv_pos.mpr hx)).comp tendsto_inv_atTop_nhdsGT_zero
    have hpow : (x⁻¹) ^ α = x ^ (-α) := by rw [Real.inv_rpow hx.le, ← Real.rpow_neg hx.le]
    rw [hpow] at hcomp; refine hcomp.congr' ?_
    filter_upwards with t; simp only [Function.comp_apply]
    congr 1; field_simp [hx.ne']
private theorem continuousOn_pgfDefect_inv {ν : Measure ℕ} [IsProbabilityMeasure ν] :
    ContinuousOn (fun t : ℝ => ν.pgfDefect t⁻¹) (Set.Ici (1 : ℝ)) := by
  have hinv_cont : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Ici (1 : ℝ)) := by
    refine continuousOn_inv₀.mono ?_
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le one_pos ht; simp [htpos.ne']
  refine (ν.continuousOn_pgfDefect).comp hinv_cont ?_
  intro t ht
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
    refine hgcont.inv₀ ?_
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le one_pos ht
    have hDpos : 0 < ν.pgfDefect t⁻¹ :=
      ν.pgfDefect_pos hmean h1 ⟨inv_pos.mpr htpos, inv_le_one_of_one_le₀ ht⟩
    exact (mul_pos (sq_pos_of_pos htpos) hDpos).ne'
  have hUmeas : Measurable (pgfDefectInvKernel ν) :=
    hfcont.measurable_piecewise continuousOn_const measurableSet_Ici
  have hUcont : ContinuousOn (pgfDefectInvKernel ν) (Ici (1 : ℝ)) :=
    hfcont.congr fun t ht => hUform t ht
  have hint : ∀ x : ℝ, IntegrableOn (pgfDefectInvKernel ν) (Ioc (1 : ℝ) x) := fun x =>
    (hUcont.mono (show Icc (1 : ℝ) x ⊆ Ici (1 : ℝ) from fun _ ht => ht.1)).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  -- Stage 2: Karamata asymptotic for the tail integral of the regularly varying function.
  have hρ : -1 ≤ α - 2 := by linarith
  have hK := hUvar.tendsto_mul_div_integral (c := (1 : ℝ)) hUmeas hint hρ
  have hKloc : α - 2 + 1 = α - 1 := by ring
  rw [hKloc] at hK
  have hKinv := hK.inv₀ (by linarith : α - 1 ≠ 0)
  -- Stage 3: invert the asymptotic and rewrite it in terms of the defect.
  have hratio_event : ∀ᶠ t : ℝ in atTop,
    (t * pgfDefectInvKernel ν t / ∫ s in (1 : ℝ)..t, pgfDefectInvKernel ν s)⁻¹
    = (∫ s in (1 : ℝ)..t, pgfDefectInvKernel ν s) * (t * ν.pgfDefect t⁻¹) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have htpos : 0 < t := lt_of_lt_of_le one_pos ht
    have hDpos : 0 < ν.pgfDefect t⁻¹ :=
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
    rw [uIcc_of_le ht]; refine continuousOn_inv₀.mono ?_
    intro s hs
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
    rw [← intervalIntegral.integral_neg]; apply intervalIntegral.integral_congr
    intro x hx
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
  have hcomp := hU.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  have hev : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
      (∫ x in (1 : ℝ)..s⁻¹, pgfDefectInvKernel ν x) * ((α - 1) * s⁻¹ * ν.pgfDefect (s⁻¹)⁻¹) =
        (∫ u in s..(1 : ℝ), (ν.pgfDefect u)⁻¹) * ((α - 1) * ν.pgfDefect s / s) := by
    have hle_ev : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), s ≤ 1 :=
      eventually_nhdsWithin_of_eventually_nhds (Iic_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    filter_upwards [self_mem_nhdsWithin, hle_ev] with s hs hle
    have hspos : 0 < s := hs
    have hs1 : s ≤ 1 := hle
    have hsinv1 : 1 ≤ s⁻¹ := (one_le_inv₀ hspos).2 hs1
    have hsub := integral_pgfDefectInvKernel_eq_integral_inv_pgfDefect (ν := ν) hsinv1; rw [hsub]
    have hinv_inv : (s⁻¹)⁻¹ = s := inv_inv s; rw [hinv_inv]
    field_simp [hspos.ne']
  refine hcomp.congr' ?_; exact hev.mono fun s hs => hs
private theorem intervalIntegral_inv_pgfDefect_bounds {ν : Measure ℕ} [IsProbabilityMeasure ν]
  (hmean : ν.offspringMean ≤ 1) (h1 : ν {1} ≠ 1) {a b : ℝ} (ha : 0 < a) (hb : b ≤ 1) (hab : a < b)
  (hlen : b - a = ν.pgfDefect b) : 1 ≤ ∫ u in a..b, (ν.pgfDefect u)⁻¹ ∧ (∫ u in a..b, (ν.pgfDefect
  u)⁻¹) ≤ ν.pgfDefect b / ν.pgfDefect a := by
  have hle : a ≤ b := hab.le
  have hmem_a : a ∈ Icc (0 : ℝ) 1 := ⟨ha.le, le_trans hle hb⟩
  have hmem_b : b ∈ Icc (0 : ℝ) 1 := ⟨ha.le.trans hle, hb⟩
  have hmono := ν.monotoneOn_pgfDefect hmean
  have hDapos : 0 < ν.pgfDefect a := ν.pgfDefect_pos hmean h1 ⟨ha, hmem_a.2⟩
  have hDbpos : 0 < ν.pgfDefect b := ν.pgfDefect_pos hmean h1 ⟨ha.trans hab, hmem_b.2⟩
  have hii : IntervalIntegrable (fun u : ℝ => (ν.pgfDefect u)⁻¹) volume a b :=
    intervalIntegrable_inv_pgfDefect hmean ha hb hle
  have hlow_pt : ∀ u ∈ Icc a b, (ν.pgfDefect b)⁻¹ ≤ (ν.pgfDefect u)⁻¹ := by
    intro u hu
    have hmem_u : u ∈ Icc (0 : ℝ) 1 := ⟨ha.le.trans hu.1, hu.2.trans hb⟩
    have hDupos : 0 < ν.pgfDefect u := ν.pgfDefect_pos hmean h1 ⟨ha.trans_le hu.1, hmem_u.2⟩
    exact inv_anti₀ hDupos (hmono hmem_u hmem_b hu.2)
  have hup_pt : ∀ u ∈ Icc a b, (ν.pgfDefect u)⁻¹ ≤ (ν.pgfDefect a)⁻¹ := by
    intro u hu
    have hmem_u : u ∈ Icc (0 : ℝ) 1 := ⟨ha.le.trans hu.1, hu.2.trans hb⟩
    exact inv_anti₀ hDapos (hmono hmem_a hmem_u hu.1)
  have hlow_int := intervalIntegral.integral_mono_on hle
    (intervalIntegrable_const (c := (ν.pgfDefect b)⁻¹)) hii hlow_pt
  have hup_int := intervalIntegral.integral_mono_on hle hii
    (intervalIntegrable_const (c := (ν.pgfDefect a)⁻¹)) hup_pt
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hlow_int hup_int; refine ⟨?_, ?_⟩
  · rw [hlen, mul_inv_cancel₀ hDbpos.ne'] at hlow_int
    exact hlow_int
  · rw [hlen] at hup_int
    rw [div_eq_mul_inv]; exact hup_int
private theorem tendsto_pgfDefect_div_of_tendsto_div {ν : Measure ℕ} [IsProbabilityMeasure ν] {α :
  ℝ} (hmean : ν.offspringMean ≤ 1) (hDvar : ∀ c : ℝ, 0 < c → Tendsto (fun u : ℝ => ν.pgfDefect (c *
  u) / ν.pgfDefect u) (𝓝[>] (0 : ℝ)) (𝓝 (c ^ α))) {ι : Type*} {l : Filter ι} {u v : ι → ℝ} (hu :
  Tendsto u l (𝓝[>] (0 : ℝ))) {c : ℝ} (hv_ratio : Tendsto (fun j : ι => v j / u j) l (𝓝 c)) (hc : 0
  < c) : Tendsto (fun j : ι => ν.pgfDefect (v j) / ν.pgfDefect (u j)) l (𝓝 (c ^ α)) := by
  let U : ℝ → ℝ := fun t => ν.pgfDefect t⁻¹
  have hU : IsRegularlyVarying (-α) U := isRegularlyVarying_pgfDefect_inv hmean hDvar
  have hmeas : ∃ b : ℝ, Measurable fun t : Ici b => U t :=
    ⟨1, (continuousOn_pgfDefect_inv (ν := ν)).domRestrict.measurable⟩
  have hf : Tendsto (fun j : ι => (u j)⁻¹) l atTop := hu.inv_tendsto_nhdsGT_zero
  have hgf : Tendsto (fun j : ι => (v j)⁻¹ / (u j)⁻¹) l (𝓝 c⁻¹) := by
    refine (hv_ratio.inv₀ hc.ne').congr fun j => ?_
    rw [inv_div, div_eq_mul_inv, div_eq_mul_inv, inv_inv]; ring
  have hlim := hU.tendsto_comp_div_of_tendsto_div hmeas (inv_pos.mpr hc) hf hgf
  have hval : (c⁻¹) ^ (-α) = c ^ α := by rw [Real.inv_rpow hc.le, Real.rpow_neg hc.le, inv_inv]
  rw [hval] at hlim; refine hlim.congr fun j => ?_; simp only [U, inv_inv]
private theorem monotoneOn_pgfDefect_mul {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hmean : ν.offspringMean ≤ 1) {c s : ℝ} (hc : 0 < c) (hs0 : 0 ≤ s) (hs : 2 * c * s ≤ 1) :
    MonotoneOn (fun w : ℝ => ν.pgfDefect (w * s)) (Set.Ioo (c / 2) (2 * c)) := by
  have hmem : ∀ w ∈ Set.Ioo (c / 2) (2 * c), w * s ∈ Set.Icc (0 : ℝ) 1 := by
    intro w hw; refine ⟨mul_nonneg (by linarith [hw.1]) hs0, ?_⟩
    calc w * s ≤ (2 * c) * s := by gcongr; exact hw.2.le
      _ ≤ 1 := hs
  intro y hy z hz hyz
  exact ν.monotoneOn_pgfDefect hmean (hmem y hy) (hmem z hz) (mul_le_mul_of_nonneg_right hyz hs0)
private theorem tendsto_natCast_mul_pgfDefect_of_scale {ν : Measure ℕ} [IsProbabilityMeasure ν] {α :
  ℝ} {B : ℕ → ℝ} (hmean : ν.offspringMean ≤ 1) (hDlim : ∀ y : ℝ, 0 < y → Tendsto (fun n : ℕ => (n :
  ℝ) * ν.pgfDefect (y / B n)) atTop (𝓝 (y ^ α))) (hBtop : Tendsto B atTop atTop) {u : ℕ → ℝ} {nidx :
  ℕ → ℕ} (hn : Tendsto nidx atTop atTop) {c : ℝ} (hc : 0 < c) (hy : Tendsto (fun k => B (nidx k) * u
  k) atTop (𝓝 c)) : Tendsto (fun k => (nidx k : ℝ) * ν.pgfDefect (u k)) atTop (𝓝 (c ^ α)) := by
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
private theorem one_le_of_tendsto_natCast_mul_pgfDefect {ν : Measure ℕ} [IsProbabilityMeasure ν] {α
  : ℝ} {B : ℕ → ℝ} (hBtop : Tendsto B atTop atTop) (hDlim : ∀ y : ℝ, 0 < y → Tendsto (fun n : ℕ =>
  (n : ℝ) * ν.pgfDefect (y / B n)) atTop (𝓝 (y ^ α))) : 1 ≤ α := by
  have hmono := ν.monotoneOn_pgfDefect_div
  have hD1 : Tendsto (fun n : ℕ => (n : ℝ) * ν.pgfDefect (1 / B n)) atTop (𝓝 1) := by
    simpa using hDlim 1 one_pos
  have hD2 : Tendsto (fun n : ℕ => (n : ℝ) * ν.pgfDefect (2 / B n)) atTop (𝓝 (2 ^ α)) :=
    hDlim 2 two_pos
  have hineq : ∀ᶠ n : ℕ in atTop,
      2 * ((n : ℝ) * ν.pgfDefect (1 / B n)) ≤ (n : ℝ) * ν.pgfDefect (2 / B n) := by
    filter_upwards [hBtop.eventually_ge_atTop 2] with n hBn
    have hBpos : 0 < B n := by linarith
    have hu_pos : 0 < 1 / B n := by positivity
    have hu_le : 1 / B n ≤ 1 := by rw [div_le_one hBpos]; linarith
    have h2u_mem : 2 / B n ∈ Ioc (0 : ℝ) 1 := by
      constructor
      · positivity
      · rw [div_le_one hBpos]; linarith
    have h2u_eq : 2 / B n = 2 * (1 / B n) := by ring
    have h := hmono ⟨hu_pos, hu_le⟩ h2u_mem (by rw [h2u_eq]; linarith)
    rw [h2u_eq] at h
    have hcross := (div_le_div_iff₀ hu_pos (by positivity : 0 < 2 * (1 / B n))).1 h
    have h' : (2 * ν.pgfDefect (1 / B n)) * (1 / B n) ≤ ν.pgfDefect (2 / B n) * (1 / B n) := by
      calc (2 * ν.pgfDefect (1 / B n)) * (1 / B n)
          = ν.pgfDefect (1 / B n) * (2 * (1 / B n)) := by ring
        _ ≤ ν.pgfDefect (2 * (1 / B n)) * (1 / B n) := hcross
        _ = ν.pgfDefect (2 / B n) * (1 / B n) := by rw [← h2u_eq]
    have h'2 : 2 * ν.pgfDefect (1 / B n) ≤ ν.pgfDefect (2 / B n) := le_of_mul_le_mul_right h' hu_pos
    simpa only [mul_left_comm, mul_assoc] using
      mul_le_mul_of_nonneg_left h'2 (Nat.cast_nonneg (α := ℝ) n)
  have h2le : (2 : ℝ) ≤ 2 ^ α := by
    have hl : Tendsto (fun n : ℕ => 2 * ((n : ℝ) * ν.pgfDefect (1 / B n))) atTop (𝓝 2) := by
      simpa using hD1.const_mul 2
    simpa using le_of_tendsto_of_tendsto hl hD2 hineq
  have hpow : (2 : ℝ) ^ (1 : ℝ) ≤ 2 ^ α := by simpa using h2le
  exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).1 hpow
private theorem pgfDefect_le_of_monotoneOn_pgfDefect_div {ν : Measure ℕ} [IsProbabilityMeasure ν] {u
  v : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (hv0 : 0 < v) (hv1 : v ≤ 1) (huv : u ≤ v) (hDupos : 0 <
  ν.pgfDefect u) : ν.pgfDefect u ≤ ν.pgfDefect v := by
  have hmon := ν.monotoneOn_pgfDefect_div ⟨hu0, hu1⟩ ⟨hv0, hv1⟩ huv
  have hratio_pos : 0 < ν.pgfDefect u / u := div_pos hDupos hu0
  calc ν.pgfDefect u = u * (ν.pgfDefect u / u) := by field_simp [hu0.ne']
    _ ≤ v * (ν.pgfDefect u / u) := mul_le_mul_of_nonneg_right huv hratio_pos.le
    _ ≤ v * (ν.pgfDefect v / v) := mul_le_mul_of_nonneg_left hmon hv0.le
    _ = ν.pgfDefect v := by field_simp [hv0.ne']
private theorem eventually_lt_succ_div_of_tendsto_natCast_mul_pgfDefect {ν : Measure ℕ}
  [IsProbabilityMeasure ν] {α : ℝ} {B : ℕ → ℝ} (hBtop : Tendsto B atTop atTop) (hDlim : ∀ y : ℝ, 0 <
  y → Tendsto (fun n : ℕ => (n : ℝ) * ν.pgfDefect (y / B n)) atTop (𝓝 (y ^ α))) (hα1 : 1 ≤ α) {a :
  ℝ} (ha0 : 0 < a) (ha1 : a < 1) : ∀ᶠ n : ℕ in atTop, a < B (n + 1) / B n := by
  by_contra hnot; rw [Filter.not_eventually] at hnot; simp only [not_lt] at hnot
  set y : ℝ := 1 / a with hy_def
  have hy : 1 < y := one_lt_one_div ha0 ha1
  have hypow : 1 < y ^ α := Real.one_lt_rpow hy (by linarith)
  set r : ℝ := (1 + y ^ α) / 2 with hr_def
  have hr1 : 1 < r := by rw [hr_def]; linarith
  have hry : r < y ^ α := by rw [hr_def]; linarith
  have hD1p := tendsto_natCast_mul_pgfDefect_succ hDlim
  have hlimY : Tendsto (fun n : ℕ => (n : ℝ) * ν.pgfDefect (y / B n)) atTop (𝓝 (y ^ α)) :=
    hDlim y (by positivity)
  have hEv : ∀ᶠ n : ℕ in atTop, y ≤ B n ∧ 1 ≤ B (n + 1) ∧ 0 < n ∧
      (n : ℝ) * ν.pgfDefect (1 / B (n + 1)) < r ∧ r < (n : ℝ) * ν.pgfDefect (y / B n) := by
    filter_upwards [hBtop.eventually_ge_atTop y, hD1p.eventually (Iio_mem_nhds hr1),
      (hBtop.comp (tendsto_add_atTop_nat 1)).eventually_ge_atTop 1, eventually_gt_atTop 0,
      hlimY.eventually (Ioi_mem_nhds hry)] with n hBy hlt hB1 hn hgt
    exact ⟨hBy, hB1, hn, hlt, hgt⟩
  obtain ⟨n, hle, hBy, hB1, hn, hlt, hgt⟩ := (hnot.and_eventually hEv).exists
  have hBn : 0 < B n := lt_of_lt_of_le (lt_trans zero_lt_one hy) hBy
  have hBsucc : 0 < B (n + 1) := by linarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hmul : B (n + 1) ≤ a * B n := (div_le_iff₀ hBn).1 hle
  have hu_pos : 0 < 1 / B (n + 1) := by positivity
  have hu_le : 1 / B (n + 1) ≤ 1 := by rw [div_le_one hBsucc]; linarith
  have hv_pos : 0 < y / B n := by positivity
  have hv_le : y / B n ≤ 1 := by rw [div_le_one hBn]; exact hBy
  have huv : y / B n ≤ 1 / B (n + 1) := by
    have hyeq : y / B n = 1 / (a * B n) := by rw [hy_def]; field_simp [ha0.ne']
    rw [hyeq]; exact (one_div_le_one_div (by positivity) hBsucc).2 hmul
  have hDv_pos : 0 < ν.pgfDefect (y / B n) :=
    pos_of_mul_pos_right (lt_trans (lt_trans zero_lt_one hr1) hgt) hnpos.le
  have hDu_ge := pgfDefect_le_of_monotoneOn_pgfDefect_div hv_pos hv_le hu_pos hu_le huv hDv_pos
  have := mul_le_mul_of_nonneg_left hDu_ge hnpos.le
  linarith
private theorem eventually_succ_div_lt_of_tendsto_natCast_mul_pgfDefect {ν : Measure ℕ}
  [IsProbabilityMeasure ν] {α : ℝ} {B : ℕ → ℝ} (hBtop : Tendsto B atTop atTop) (hDlim : ∀ y : ℝ, 0 <
  y → Tendsto (fun n : ℕ => (n : ℝ) * ν.pgfDefect (y / B n)) atTop (𝓝 (y ^ α))) (hα1 : 1 ≤ α) {b :
  ℝ} (hb : 1 < b) : ∀ᶠ n : ℕ in atTop, B (n + 1) / B n < b := by
  by_contra hnot; rw [Filter.not_eventually] at hnot; simp only [not_lt] at hnot
  set y : ℝ := 1 / b with hy_def
  have hb0 : 0 < b := by linarith
  have hy0 : 0 < y := by positivity
  have hy1 : y < 1 := by rw [hy_def, div_lt_one hb0]; linarith
  have hypow : y ^ α < 1 := Real.rpow_lt_one hy0.le hy1 (by linarith)
  set r : ℝ := (1 + y ^ α) / 2 with hr_def
  have hr1 : r < 1 := by rw [hr_def]; linarith
  have hry : y ^ α < r := by rw [hr_def]; linarith
  have hrpos : 0 < r := by rw [hr_def]; linarith [Real.rpow_pos_of_pos hy0 α]
  have hD1p := tendsto_natCast_mul_pgfDefect_succ hDlim
  have hlimY : Tendsto (fun n : ℕ => (n : ℝ) * ν.pgfDefect (y / B n)) atTop (𝓝 (y ^ α)) :=
    hDlim y (by positivity)
  have hEv : ∀ᶠ n : ℕ in atTop, 1 ≤ B n ∧ 1 ≤ B (n + 1) ∧ 0 < n ∧
      r < (n : ℝ) * ν.pgfDefect (1 / B (n + 1)) ∧ (n : ℝ) * ν.pgfDefect (y / B n) < r := by
    filter_upwards [hBtop.eventually_ge_atTop 1, hD1p.eventually (Ioi_mem_nhds hr1),
      (hBtop.comp (tendsto_add_atTop_nat 1)).eventually_ge_atTop 1, eventually_gt_atTop 0,
      hlimY.eventually (Iio_mem_nhds hry)] with n hBn hgt hB1 hn hlt
    exact ⟨hBn, hB1, hn, hgt, hlt⟩
  obtain ⟨n, hge, hBn1, hB1, hn, hgt, hlt⟩ := (hnot.and_eventually hEv).exists
  have hBn : 0 < B n := by linarith
  have hBsucc : 0 < B (n + 1) := by linarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hmul : b * B n ≤ B (n + 1) := (le_div_iff₀ hBn).1 hge
  have hu_pos : 0 < 1 / B (n + 1) := by positivity
  have hu_le : 1 / B (n + 1) ≤ 1 := by rw [div_le_one hBsucc]; linarith
  have hv_pos : 0 < y / B n := by positivity
  have hv_le : y / B n ≤ 1 := by rw [div_le_one hBn]; linarith
  have huv : 1 / B (n + 1) ≤ y / B n := by
    have hyeq : y / B n = 1 / (b * B n) := by rw [hy_def]; field_simp [hb0.ne']
    rw [hyeq]; exact (one_div_le_one_div hBsucc (by positivity)).2 hmul
  have hDupos : 0 < ν.pgfDefect (1 / B (n + 1)) :=
    pos_of_mul_pos_right (lt_trans hrpos hgt) hnpos.le
  have hDu_le := pgfDefect_le_of_monotoneOn_pgfDefect_div hu_pos hu_le hv_pos hv_le huv hDupos
  have := mul_le_mul_of_nonneg_left hDu_le hnpos.le
  linarith
private theorem tendsto_succ_div_of_tendsto_natCast_mul_pgfDefect {ν : Measure ℕ}
  [IsProbabilityMeasure ν] {α : ℝ} {B : ℕ → ℝ} (hBtop : Tendsto B atTop atTop) (hDlim : ∀ y : ℝ, 0 <
  y → Tendsto (fun n : ℕ => (n : ℝ) * ν.pgfDefect (y / B n)) atTop (𝓝 (y ^ α))) : Tendsto (fun n : ℕ
  => B (n + 1) / B n) atTop (𝓝 1) := by
  have hα1 := one_le_of_tendsto_natCast_mul_pgfDefect hBtop hDlim
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · rcases le_or_gt a 0 with ha0 | ha0
    · filter_upwards [hBtop.eventually_gt_atTop 0,
        (hBtop.comp (tendsto_add_atTop_nat 1)).eventually_gt_atTop 0] with n hn hn1
      have : 0 < B (n + 1) / B n := div_pos hn1 hn
      linarith
    · exact eventually_lt_succ_div_of_tendsto_natCast_mul_pgfDefect hBtop hDlim hα1 ha0 ha
  · exact eventually_succ_div_lt_of_tendsto_natCast_mul_pgfDefect hBtop hDlim hα1 hb
/-- for every `c > 0`. -/
theorem _root_.Filter.Tendsto.pgfDefect_mul_div_nhdsGT_zero {ν : Measure ℕ} [IsProbabilityMeasure ν]
  {α : ℝ} {B : ℕ → ℝ} (hBtop : Tendsto B atTop atTop) (hDlim : ∀ y : ℝ, 0 < y → Tendsto (fun n : ℕ
  => (n : ℝ) * ν.pgfDefect (y / B n)) atTop (𝓝 (y ^ α))) {c : ℝ} (hc : 0 < c) : Tendsto (fun u : ℝ
  => ν.pgfDefect (c * u) / ν.pgfDefect u) (𝓝[>] (0 : ℝ)) (𝓝 (c ^ α)) := by
  have hBratio := tendsto_succ_div_of_tendsto_natCast_mul_pgfDefect hBtop hDlim
  -- The positive limits `y ^ α` force `ν.offspringMean ≤ 1`.
  have hm : ν.offspringMean ≤ 1 := by
    by_contra hnot
    have hgt : 1 < ν.offspringMean := lt_of_not_ge hnot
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
  refine tendsto_iff_seq_tendsto.2 fun t ht => ?_
  have hBunb : ¬ BddAbove (Set.range B) := not_bddAbove_of_tendsto_atTop hBtop
  obtain ⟨nidx, hnidx_tendsto, hy_norm⟩ :=
    TauCeti.exists_tendsto_atTop_tendsto_mul_nhds_one hBunb hBratio ht
  have hDu : Tendsto (fun j : ℕ => (nidx j : ℝ) * ν.pgfDefect (t j)) atTop (𝓝 1) := by
    simpa using tendsto_natCast_mul_pgfDefect_of_scale hm hDlim hBtop hnidx_tendsto one_pos hy_norm
  have hratio : Tendsto (fun j : ℕ => (c * t j) / t j) atTop (𝓝 c) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ht.eventually self_mem_nhdsWithin] with j hj; field_simp [hj.ne']
  have hy_v : Tendsto (fun j : ℕ => B (nidx j) * (c * t j)) atTop (𝓝 c) := by
    have h := hy_norm.mul hratio; rw [one_mul] at h
    refine h.congr' ?_; filter_upwards [ht.eventually self_mem_nhdsWithin] with j hj
    have hj_ne := hj.ne'
    field_simp [hj_ne]
  have hDv : Tendsto (fun j : ℕ => (nidx j : ℝ) * ν.pgfDefect (c * t j)) atTop
      (𝓝 (c ^ α)) := tendsto_natCast_mul_pgfDefect_of_scale hm hDlim hBtop hnidx_tendsto hc hy_v
  have hratio_aux : Tendsto (fun j : ℕ => ((nidx j : ℝ) * ν.pgfDefect (c * t j)) /
      ((nidx j : ℝ) * ν.pgfDefect (t j))) atTop (𝓝 (c ^ α)) := by
    have h := hDv.div hDu one_ne_zero; rw [div_one] at h
    exact h.congr fun j => by simp only [Pi.div_apply]
  refine hratio_aux.congr' ?_; filter_upwards [hnidx_tendsto.eventually_gt_atTop 0] with j hnj
  have hnz : (nidx j : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hnj)
  exact mul_div_mul_left _ _ hnz
private theorem integral_inv_pgfDefect_increment_bounds {ν : Measure ℕ} [IsProbabilityMeasure ν]
  (hmean : ν.offspringMean ≤ 1) (h1 : ν {1} ≠ 1) {s : ℕ → ℝ} (hs_pos : ∀ j, 0 < s j) (hs_le_one : ∀
  j, s j ≤ 1) (hrec : ∀ j, s (j + 1) = s j - ν.pgfDefect (s j)) (j : ℕ) (hlt : s (j + 1) < s j) : 1
  ≤ ∫ u in s (j + 1)..s j, (ν.pgfDefect u)⁻¹ ∧ (∫ u in s (j + 1)..s j, (ν.pgfDefect u)⁻¹) ≤
  ν.pgfDefect (s j) / ν.pgfDefect (s (j + 1)) := by
  have hlen : s j - s (j + 1) = ν.pgfDefect (s j) := by have h := hrec j; linarith
  exact intervalIntegral_inv_pgfDefect_bounds hmean h1 (hs_pos (j + 1)) (hs_le_one j) hlt hlen
private theorem tendsto_integral_inv_pgfDefect_div_natCast {ν : Measure ℕ} [IsProbabilityMeasure ν]
  {α : ℝ} (hα : 1 < α) (hDvar : ∀ c : ℝ, 0 < c → Tendsto (fun u : ℝ => ν.pgfDefect (c * u) /
  ν.pgfDefect u) (𝓝[>] (0 : ℝ)) (𝓝 (c ^ α))) : Tendsto (fun k : ℕ => (∫ u in (1 - (pgf id ν)^[k]
  0)..(1 : ℝ), (ν.pgfDefect u)⁻¹) / (k : ℝ)) atTop (𝓝 1) := by
  -- Stage 1: monotonicity and recurrence of the survival sequence `s j = 1 - f^[j] 0`.
  have hcrit : ν.offspringMean = 1 := offspringMean_eq_one_of_tendsto_pgfDefect_mul_div hα hDvar
  have h1 := measure_singleton_one_ne_one_of_tendsto_pgfDefect_mul_div hDvar
  let s : ℕ → ℝ := fun j : ℕ => 1 - (pgf id ν)^[j] 0
  have hs_pos (j : ℕ) : 0 < s j := by
    simpa only [s] using one_sub_iterate_pgf_zero_pos (by simp [hcrit]) j
  have hs_le_one (j : ℕ) : s j ≤ 1 := by
    simpa only [s] using one_sub_iterate_pgf_zero_le_one (ν := ν) j
  have hrec (j : ℕ) : s (j + 1) = s j - ν.pgfDefect (s j) := by
    simpa only [s] using ν.one_sub_iterate_pgf_zero_succ j
  have hs_next_lt (j : ℕ) : s (j + 1) < s j := by
    simpa only [s] using one_sub_iterate_pgf_zero_succ_lt (by simp [hcrit]) hcrit.le h1 j
  have hs_nhds : Tendsto s atTop (𝓝[>] (0 : ℝ)) := by
    simpa only [s] using tendsto_one_sub_iterate_pgf_zero_nhdsGT_zero (by simp [hcrit]) hcrit.le h1
  -- Stage 2: bounds on the increments of the integral `F`.
  let F : ℝ → ℝ := fun r => ∫ u in r..(1 : ℝ), (ν.pgfDefect u)⁻¹
  have hinc_bound (j : ℕ) : 1 ≤ F (s (j + 1)) - F (s j) ∧
      F (s (j + 1)) - F (s j) ≤ ν.pgfDefect (s j) / ν.pgfDefect (s (j + 1)) := by
    have hlt := hs_next_lt j
    have hii1 := intervalIntegrable_inv_pgfDefect hcrit.le (hs_pos (j + 1)) (hs_le_one j) hlt.le
    have hii2 := intervalIntegrable_inv_pgfDefect hcrit.le (hs_pos j)
      (le_refl (1 : ℝ)) (hs_le_one j)
    have hsplit : F (s (j + 1)) - F (s j) = ∫ u in s (j + 1)..s j, (ν.pgfDefect u)⁻¹ := by
      dsimp only [F]
      have hadd := intervalIntegral.integral_add_adjacent_intervals hii1 hii2
      linarith
    rw [hsplit]
    exact integral_inv_pgfDefect_increment_bounds hcrit.le h1 hs_pos hs_le_one hrec j (hs_next_lt j)
  -- Stage 3: the defect ratio tends to `1`, so the increments tend to `1`.
  have hratio_a :
      Tendsto (fun j : ℕ => ν.pgfDefect (s (j + 1)) / ν.pgfDefect (s j)) atTop (𝓝 1) := by
    have hs_ratio : Tendsto (fun j : ℕ => s (j + 1) / s j) atTop (𝓝 1) := by
      have h := tendsto_one_sub_iterate_pgf_zero_succ_div hcrit.le
      rw [hcrit, ENNReal.toReal_one] at h; simpa only [s] using h
    have h := tendsto_pgfDefect_div_of_tendsto_div hcrit.le hDvar hs_nhds
      hs_ratio one_pos
    simpa only [Real.one_rpow] using h
  have hinc_tendsto : Tendsto (fun j : ℕ => F (s (j + 1)) - F (s j)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun j : ℕ => ν.pgfDefect (s j) / ν.pgfDefect (s (j + 1))) atTop (𝓝 1) := by
      have h := hratio_a.inv₀ (by norm_num : (1 : ℝ) ≠ 0); rw [inv_one] at h
      refine h.congr fun j => ?_; rw [inv_div]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (1 : ℝ)))
      hinv (Eventually.of_forall fun j => (hinc_bound j).1)
      (Eventually.of_forall fun j => (hinc_bound j).2)
  -- Stage 4: averaging the increments gives `F (s k) / k → 1`.
  have hFoverk : Tendsto (fun k : ℕ => F (s k) / (k : ℝ)) atTop (𝓝 1) := by
    have h := TauCeti.tendsto_div_natCast_of_succ_eq_one_sub_div_mul_add
      (u := fun k => F (s k)) (a := fun k => F (s (k + 1)) - F (s k)) (S := fun _ => 0)
      (b := 0) (c := 1) (θ := 0) (by norm_num) hinc_tendsto (by simp)
      (Eventually.of_forall fun k => by ring)
    simpa only [zero_div, add_zero, div_one] using h
  simpa only [s, F] using hFoverk
/-- **Slack's estimate:** if `D` is regularly varying of index `α > 1` at `0`, and
`s j = 1 - f^[j] 0`, then `j * D (s j) / s j → 1 / (α - 1)`. -/
theorem tendsto_natCast_mul_pgfDefect_one_sub_iterate_pgf_zero_div {ν : Measure ℕ}
  [IsProbabilityMeasure ν] {α : ℝ} (hα : 1 < α) (hDvar : ∀ c : ℝ, 0 < c → Tendsto (fun u : ℝ =>
  ν.pgfDefect (c * u) / ν.pgfDefect u) (𝓝[>] (0 : ℝ)) (𝓝 (c ^ α))) : Tendsto (fun j : ℕ => (j : ℝ) *
  ν.pgfDefect (1 - (pgf id ν)^[j] 0) / (1 - (pgf id ν)^[j] 0)) atTop (𝓝 (1 / (α - 1))) := by
  have hcrit : ν.offspringMean = 1 := offspringMean_eq_one_of_tendsto_pgfDefect_mul_div hα hDvar
  have h1 := measure_singleton_one_ne_one_of_tendsto_pgfDefect_mul_div hDvar
  let s : ℕ → ℝ := fun j : ℕ => 1 - (pgf id ν)^[j] 0
  have hs_pos (j : ℕ) : 0 < s j := by
    simpa only [s] using one_sub_iterate_pgf_zero_pos (by simp [hcrit]) j
  have hs_nhds : Tendsto s atTop (𝓝[>] (0 : ℝ)) := by
    simpa only [s] using tendsto_one_sub_iterate_pgf_zero_nhdsGT_zero (by simp [hcrit]) hcrit.le h1
  let F : ℝ → ℝ := fun r => ∫ u in r..(1 : ℝ), (ν.pgfDefect u)⁻¹
  have hFk : Tendsto (fun j : ℕ => F (s j) * ((α - 1) * ν.pgfDefect (s j) / s j)) atTop (𝓝 1) :=
    (tendsto_integral_inv_pgfDefect_mul hα hDvar).comp hs_nhds
  have hFoverk : Tendsto (fun k : ℕ => F (s k) / (k : ℝ)) atTop (𝓝 1) := by
    simpa only [s, F] using tendsto_integral_inv_pgfDefect_div_natCast hα hDvar
  have hquot := hFk.div hFoverk one_ne_zero
  have hquot1 : Tendsto (fun k : ℕ => (F (s k) * ((α - 1) * ν.pgfDefect (s k) / s k)) / (F (s k) /
    (k : ℝ))) atTop (𝓝 1) := by
    have h := hquot; rw [div_one] at h
    exact h.congr fun k => by simp only [Pi.div_apply]
  have hkD_aux : Tendsto (fun k : ℕ => (k : ℝ) * (α - 1) * ν.pgfDefect (s k) / s k) atTop
      (𝓝 1) := by
    refine hquot1.congr' ?_; filter_upwards [eventually_gt_atTop 0,
      hFoverk.eventually_ne (by norm_num : (1 : ℝ) ≠ 0)] with k hk hFratio
    have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hk)
    have hFne : F (s k) ≠ 0 := (div_ne_zero_iff.mp hFratio).1
    have hskne : s k ≠ 0 := (hs_pos k).ne'; field_simp [hkR, hFne, hskne]
  have hmul := hkD_aux.const_mul ((α - 1)⁻¹)
  have hval : (α - 1)⁻¹ * 1 = (α - 1)⁻¹ := mul_one _
  rw [hval] at hmul
  have hfinal : Tendsto (fun j : ℕ => (j : ℝ) * ν.pgfDefect (s j) / s j) atTop (𝓝 ((α - 1)⁻¹)) := by
    refine hmul.congr' ?_; filter_upwards with k
    have hαne : (α - 1) ≠ 0 := by linarith
    have hskne : s k ≠ 0 := (hs_pos k).ne'; field_simp [hαne, hskne]
  simpa only [s, one_div] using hfinal
end TauCeti.Probability
