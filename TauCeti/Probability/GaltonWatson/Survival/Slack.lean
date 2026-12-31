/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Probability.GaltonWatson.Defect
public import TauCeti.Probability.GaltonWatson.Survival.Ratio
public import TauCeti.Analysis.Asymptotics.RegularVariation.Karamata
public import TauCeti.Analysis.SpecificLimits.ConsecutiveRatio
public import TauCeti.Topology.Order.Monotone.JointContinuity
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
/-!
# Slack's survival estimate
For an offspring law with mean at most one and defect `D u = f (1 - u) - (1 - u)` regularly
varying at `0` with index `α > 1`, `s j = 1 - f^[j] 0` satisfies `j * D (s j) / s j → 1 / (α - 1)`.
## References
* R. S. Slack, *A branching process with mean one and possibly infinite variance*,
  Z. Wahrscheinlichkeitstheorie verw. Gebiete 9 (1968), 139–145. The proof here is independent,
  by comparison with `∫ du / D u` and Karamata's theorem.
* I. Kortchemski, *random-trees-lean* v1.0.1, github.com/igor-kortchemski/random-trees-lean, and
  *A simple proof of Duquesne's theorem on contour processes of conditioned Galton–Watson trees*,
  Séminaire de Probabilités XLV (2013), 537–558; earlier work here, proof independent. -/
public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology BoundedContinuousFunction
open TauCeti.Probability
namespace MeasureTheory.Measure
private def pgfDefectExt (ν : Measure ℕ) (u : ℝ) : ℝ :=
  (Icc (0 : ℝ) 1).piecewise (ν.pgfDefect) (fun _ => 0) u
@[simp] private theorem pgfDefectExt_def (ν : Measure ℕ) (u : ℝ) :
    pgfDefectExt ν u = if u ∈ Icc (0 : ℝ) 1 then ν.pgfDefect u else 0 := by
  by_cases h : u ∈ Icc (0 : ℝ) 1 <;> simp [pgfDefectExt, Set.piecewise, h]
private noncomputable def pgfDefectInvKernel (ν : Measure ℕ) (t : ℝ) : ℝ :=
  if 1 ≤ t then ((t ^ 2) * pgfDefectExt ν t⁻¹)⁻¹ else 1
@[simp] private theorem pgfDefectInvKernel_of_lt_one (ν : Measure ℕ) {t : ℝ} (ht : t < 1) :
    pgfDefectInvKernel ν t = 1 := by simp [pgfDefectInvKernel, not_le.mpr ht]
end MeasureTheory.Measure
namespace TauCeti.Probability
open MeasureTheory.Measure
/-- If `ν.pgfDefect` is regularly varying at `0`, then `ν ≠ δ₁`. -/
theorem measure_singleton_one_ne_one_of_tendsto_pgfDefect_mul_div {ν : Measure ℕ}
    [IsProbabilityMeasure ν] {α : ℝ}
    (hDvar : ∀ c : ℝ, 0 < c → Tendsto (fun u : ℝ => ν.pgfDefect (c * u) / ν.pgfDefect u)
      (𝓝[>] (0 : ℝ)) (𝓝 (c ^ α))) : ν {1} ≠ 1 := by
  intro h1
  have hpgf : pgf id ν = id := funext (pgf_apply_eq_self_of_measure_singleton_eq_one h1)
  have hDzero (u : ℝ) : ν.pgfDefect u = 0 := by
    rw [MeasureTheory.Measure.pgfDefect_def, hpgf]
    simp only [id_eq, sub_self]
  have hlim := hDvar 1 one_pos
  simp only [one_mul, hDzero, zero_div, Real.one_rpow] at hlim
  have hconst : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_const_nhds
  have huniq : (0 : ℝ) = 1 := tendsto_nhds_unique hconst hlim
  norm_num at huniq
/-- If `ν.pgfDefect` is regularly varying of index `α` at `0` and `ν.offspringMean ≤ 1`, then
`t ↦ ν.pgfDefect t⁻¹` is regularly varying of index `-α`. -/
theorem isRegularlyVarying_pgfDefect_inv {ν : Measure ℕ} [IsProbabilityMeasure ν] {α : ℝ}
    (hmean : ν.offspringMean ≤ 1)
    (hDvar : ∀ c : ℝ, 0 < c → Tendsto (fun u : ℝ => ν.pgfDefect (c * u) / ν.pgfDefect u)
      (𝓝[>] (0 : ℝ)) (𝓝 (c ^ α))) : IsRegularlyVarying (-α) (fun t : ℝ => ν.pgfDefect t⁻¹) := by
  have h1 := measure_singleton_one_ne_one_of_tendsto_pgfDefect_mul_div hDvar
  refine ⟨?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have htpos : 0 < t := lt_of_lt_of_le one_pos ht
    exact ν.pgfDefect_pos hmean h1 ⟨inv_pos.mpr htpos, inv_le_one_of_one_le₀ ht⟩
  · intro x hx
    have hcomp := (hDvar x⁻¹ (inv_pos.mpr hx)).comp tendsto_inv_atTop_nhdsGT_zero
    have hpow : (x⁻¹) ^ α = x ^ (-α) := by
      rw [Real.inv_rpow hx.le, ← Real.rpow_neg hx.le]
    rw [hpow] at hcomp
    refine hcomp.congr' ?_
    filter_upwards with t
    simp only [Function.comp_apply]
    congr 1
    field_simp [hx.ne']
private theorem continuousOn_pgfDefect_inv {ν : Measure ℕ} [IsProbabilityMeasure ν] :
    ContinuousOn (fun t : ℝ => ν.pgfDefect t⁻¹) (Set.Ici (1 : ℝ)) := by
  have hinv_cont : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Ici (1 : ℝ)) := by
    refine continuousOn_inv₀.mono ?_
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le one_pos ht
    simp [htpos.ne']
  refine (ν.continuousOn_pgfDefect).comp hinv_cont ?_
  intro t ht
  have htpos : 0 < t := lt_of_lt_of_le one_pos ht
  exact ⟨inv_nonneg.mpr htpos.le, inv_le_one_of_one_le₀ ht⟩
/-- For an offspring law with mean at most one and `ν ≠ δ₁`, the reciprocal defect is interval
integrable on `[a, b] ⊆ (0, 1]`. -/
theorem intervalIntegrable_inv_pgfDefect {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hmean : ν.offspringMean ≤ 1) (h1 : ν {1} ≠ 1) {a b : ℝ}
    (ha : 0 < a) (hb : b ≤ 1) (hab : a ≤ b) :
    IntervalIntegrable (fun u : ℝ => (ν.pgfDefect u)⁻¹) volume a b := by
  have hcontD : ContinuousOn (ν.pgfDefect) (Icc a b) := by
    refine (ν.continuousOn_pgfDefect).mono ?_
    intro u hu
    exact ⟨le_trans ha.le hu.1, le_trans hu.2 hb⟩
  have hcontInv : ContinuousOn (fun u : ℝ => (ν.pgfDefect u)⁻¹) (Icc a b) := hcontD.inv₀ fun u hu =>
      (ν.pgfDefect_pos hmean h1 ⟨ha.trans_le hu.1, le_trans hu.2 hb⟩).ne'
  have hcontInv' : ContinuousOn (fun u : ℝ => (ν.pgfDefect u)⁻¹) (uIcc a b) := by
    rwa [uIcc_of_le hab]
  exact hcontInv'.intervalIntegrable
private theorem measurable_pgfDefectInvKernel {ν : Measure ℕ} [IsFiniteMeasure ν] :
    Measurable (pgfDefectInvKernel ν) := by
  have hDmeas : Measurable (pgfDefectExt ν) := by
    unfold pgfDefectExt
    exact (ν.continuousOn_pgfDefect).measurable_piecewise continuousOn_const measurableSet_Icc
  have hbase_meas : Measurable (fun t : ℝ => ((t ^ 2) * pgfDefectExt ν t⁻¹)⁻¹) := by
    have hpow : Measurable (fun t : ℝ => t ^ 2) := measurable_id.pow_const 2
    have hmul : Measurable (fun t : ℝ => (t ^ 2) * pgfDefectExt ν t⁻¹) :=
      hpow.mul (hDmeas.comp measurable_inv)
    exact measurable_inv.comp hmul
  unfold pgfDefectInvKernel
  exact Measurable.ite (show MeasurableSet {t : ℝ | 1 ≤ t} from measurableSet_Ici) hbase_meas
    measurable_const
private theorem pgfDefectInvKernel_of_one_le (ν : Measure ℕ) {t : ℝ} (ht : 1 ≤ t) :
    pgfDefectInvKernel ν t = ((t ^ 2) * ν.pgfDefect t⁻¹)⁻¹ := by
  have htpos : 0 < t := lt_of_lt_of_le one_pos ht
  have hinvpos : 0 < t⁻¹ := inv_pos.mpr htpos
  have hinvle : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
  unfold pgfDefectInvKernel
  simp [ht, pgfDefectExt, Set.piecewise, Set.mem_Icc, hinvpos.le, hinvle]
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
  rw [hidx] at hinv
  refine hinv.congr ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  rw [pgfDefectInvKernel_of_one_le ν ht, Real.rpow_two]
private theorem tendsto_integral_pgfDefectInvKernel_mul {ν : Measure ℕ} [IsProbabilityMeasure ν]
    {α : ℝ} (hα : 1 < α) (hmean : ν.offspringMean ≤ 1)
    (hDvar : ∀ c : ℝ, 0 < c → Tendsto (fun u : ℝ => ν.pgfDefect (c * u) / ν.pgfDefect u)
      (𝓝[>] (0 : ℝ)) (𝓝 (c ^ α))) : Tendsto (fun t : ℝ => (∫ s in (1 : ℝ)..t,
        pgfDefectInvKernel ν s) * ((α - 1) * t * ν.pgfDefect t⁻¹)) atTop (𝓝 1) := by
  have h1 := measure_singleton_one_ne_one_of_tendsto_pgfDefect_mul_div hDvar
  -- Stage 1: regularity, continuity and local integrability of pgfDefectInvKernel on [1, ∞).
  have hUmeas : Measurable (pgfDefectInvKernel ν) := measurable_pgfDefectInvKernel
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
    refine hKinv.congr' ?_
    filter_upwards [hratio_event] with t ht
    exact ht
  have hmul := hKprod.const_mul (α - 1)
  have hval : (α - 1) * (α - 1)⁻¹ = 1 := mul_inv_cancel₀ (by linarith : α - 1 ≠ 0)
  rw [hval] at hmul
  refine hmul.congr' ?_
  filter_upwards with t
  ring
private theorem integral_pgfDefectInvKernel_eq_integral_inv_pgfDefect {ν : Measure ℕ}
    [IsProbabilityMeasure ν] (hmean : ν.offspringMean ≤ 1) (h1 : ν {1} ≠ 1) {t : ℝ} (ht : 1 ≤ t) :
    (∫ s in (1 : ℝ)..t, pgfDefectInvKernel ν s) = ∫ u in t⁻¹..1, (ν.pgfDefect u)⁻¹ := by
  let f : ℝ → ℝ := fun s => s⁻¹
  let f' : ℝ → ℝ := fun s => -(s ^ 2)⁻¹
  let g : ℝ → ℝ := fun u => (ν.pgfDefect u)⁻¹
  have hf : ContinuousOn f (uIcc 1 t) := by
    rw [uIcc_of_le ht]
    refine continuousOn_inv₀.mono ?_
    intro s hs
    have hspos : 0 < s := lt_of_lt_of_le one_pos hs.1
    simp [hspos.ne']
  have hff' : ∀ x ∈ Ioo (min (1 : ℝ) t) (max (1 : ℝ) t), HasDerivAt f (f' x) x := by
    intro x hx
    rw [min_eq_left ht, max_eq_right ht] at hx
    have hxpos : 0 < x := lt_trans zero_lt_one hx.1
    simpa only [f, f'] using hasDerivAt_inv hxpos.ne'
  have hf' : ∀ x ∈ Ioo (min (1 : ℝ) t) (max (1 : ℝ) t), f' x ≤ 0 := by
    intro x _hx
    simp only [f']
    exact neg_nonpos.mpr (inv_nonneg.mpr (sq_nonneg x))
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (a := (1 : ℝ)) (b := t) (f := f) (f' := f') (g := g) hf hff' hf'
  have hL : (∫ x in (1 : ℝ)..t, (g ∘ f) x * f' x) =
      -(∫ x in (1 : ℝ)..t, pgfDefectInvKernel ν x) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro x hx
    have hx1 : 1 ≤ x := (uIcc_of_le ht ▸ hx).1
    have hxpos : 0 < x := lt_of_lt_of_le one_pos hx1
    have hDpos : 0 < ν.pgfDefect x⁻¹ :=
      ν.pgfDefect_pos hmean h1 ⟨inv_pos.mpr hxpos, inv_le_one_of_one_le₀ hx1⟩
    have hUformx : pgfDefectInvKernel ν x = ((x ^ 2) * ν.pgfDefect x⁻¹)⁻¹ :=
      pgfDefectInvKernel_of_one_le ν hx1
    simp only [Function.comp_apply, f, f', g, hUformx]
    field_simp [hxpos.ne', hDpos.ne']
  have hR : (∫ u in f 1..f t, g u) = -(∫ u in t⁻¹..1, g u) := by
    simp only [f, inv_one]
    exact intervalIntegral.integral_symm (t⁻¹) 1
  rw [hL, hR] at hsub
  exact neg_inj.mp hsub
/-- If `α > 1`, `ν.offspringMean ≤ 1` and `D` is regularly varying of index `α` at `0`, then
`(∫ u in s..1, (ν.pgfDefect u)⁻¹) * ((α - 1) * D s / s) → 1` as `s → 0⁺`. -/
theorem tendsto_integral_inv_pgfDefect_mul {ν : Measure ℕ} [IsProbabilityMeasure ν] {α : ℝ}
    (hα : 1 < α) (hmean : ν.offspringMean ≤ 1)
    (hDvar : ∀ c : ℝ, 0 < c → Tendsto (fun u : ℝ => ν.pgfDefect (c * u) / ν.pgfDefect u)
      (𝓝[>] (0 : ℝ)) (𝓝 (c ^ α))) :
    Tendsto (fun s : ℝ => (∫ u in s..(1 : ℝ), (ν.pgfDefect u)⁻¹) * ((α - 1) * ν.pgfDefect s / s))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have h1 := measure_singleton_one_ne_one_of_tendsto_pgfDefect_mul_div hDvar
  have hU := tendsto_integral_pgfDefectInvKernel_mul hα hmean hDvar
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
    have hsub := integral_pgfDefectInvKernel_eq_integral_inv_pgfDefect hmean h1 hsinv1
    rw [hsub]
    have hinv_inv : (s⁻¹)⁻¹ = s := inv_inv s
    rw [hinv_inv]
    field_simp [hspos.ne']
  refine hcomp.congr' ?_
  exact hev.mono fun s hs => hs
private theorem intervalIntegral_inv_pgfDefect_bounds {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hmean : ν.offspringMean ≤ 1) (h1 : ν {1} ≠ 1) {a b : ℝ}
    (ha : 0 < a) (hb : b ≤ 1) (hab : a < b) (hlen : b - a = ν.pgfDefect b) :
    1 ≤ ∫ u in a..b, (ν.pgfDefect u)⁻¹ ∧
      (∫ u in a..b, (ν.pgfDefect u)⁻¹) ≤ ν.pgfDefect b / ν.pgfDefect a := by
  have hle : a ≤ b := hab.le
  have hmem_a : a ∈ Icc (0 : ℝ) 1 := ⟨ha.le, le_trans hle hb⟩
  have hmem_b : b ∈ Icc (0 : ℝ) 1 := ⟨ha.le.trans hle, hb⟩
  have hmono := ν.monotoneOn_pgfDefect hmean
  have hDapos : 0 < ν.pgfDefect a := ν.pgfDefect_pos hmean h1 ⟨ha, hmem_a.2⟩
  have hDbpos : 0 < ν.pgfDefect b := ν.pgfDefect_pos hmean h1 ⟨ha.trans hab, hmem_b.2⟩
  have hii : IntervalIntegrable (fun u : ℝ => (ν.pgfDefect u)⁻¹) volume a b :=
    intervalIntegrable_inv_pgfDefect hmean h1 ha hb hle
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
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hlow_int hup_int
  refine ⟨?_, ?_⟩
  · rw [hlen, mul_inv_cancel₀ hDbpos.ne'] at hlow_int
    exact hlow_int
  · rw [hlen] at hup_int
    rw [div_eq_mul_inv]
    exact hup_int
private theorem tendsto_pgfDefect_div_of_tendsto_div {ν : Measure ℕ} [IsProbabilityMeasure ν]
    {α : ℝ} (hmean : ν.offspringMean ≤ 1)
    (hDvar : ∀ c : ℝ, 0 < c → Tendsto (fun u : ℝ => ν.pgfDefect (c * u) / ν.pgfDefect u)
      (𝓝[>] (0 : ℝ)) (𝓝 (c ^ α))) {ι : Type*} {l : Filter ι}
    {u v : ι → ℝ} (hu : Tendsto u l (𝓝[>] (0 : ℝ)))
    {c : ℝ} (hv_ratio : Tendsto (fun j : ι => v j / u j) l (𝓝 c)) (hc : 0 < c) :
    Tendsto (fun j : ι => ν.pgfDefect (v j) / ν.pgfDefect (u j)) l (𝓝 (c ^ α)) := by
  let U : ℝ → ℝ := fun t => ν.pgfDefect t⁻¹
  have hU : IsRegularlyVarying (-α) U := isRegularlyVarying_pgfDefect_inv hmean hDvar
  have hmeas : ∃ b : ℝ, Measurable fun t : Ici b => U t :=
    ⟨1, (continuousOn_pgfDefect_inv (ν := ν)).domRestrict.measurable⟩
  have hf : Tendsto (fun j : ι => (u j)⁻¹) l atTop := hu.inv_tendsto_nhdsGT_zero
  have hgf : Tendsto (fun j : ι => (v j)⁻¹ / (u j)⁻¹) l (𝓝 c⁻¹) := by
    refine (hv_ratio.inv₀ hc.ne').congr fun j => ?_
    rw [inv_div, div_eq_mul_inv, div_eq_mul_inv, inv_inv]
    ring
  have hlim := hU.tendsto_comp_div_of_tendsto_div hmeas (inv_pos.mpr hc) hf hgf
  have hval : (c⁻¹) ^ (-α) = c ^ α := by
    rw [Real.inv_rpow hc.le, Real.rpow_neg hc.le, inv_inv]
  rw [hval] at hlim
  refine hlim.congr fun j => ?_
  simp only [U, inv_inv]
private theorem monotoneOn_pgfDefect_mul {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hmean : ν.offspringMean ≤ 1) {c s : ℝ} (hc : 0 < c) (hs0 : 0 ≤ s) (hs : 2 * c * s ≤ 1) :
    MonotoneOn (fun w : ℝ => ν.pgfDefect (w * s)) (Set.Ioo (c / 2) (2 * c)) := by
  have hmem : ∀ w ∈ Set.Ioo (c / 2) (2 * c), w * s ∈ Set.Icc (0 : ℝ) 1 := by
    intro w hw
    refine ⟨mul_nonneg (by linarith [hw.1]) hs0, ?_⟩
    calc w * s ≤ (2 * c) * s := by gcongr; exact hw.2.le
      _ ≤ 1 := hs
  intro y hy z hz hyz
  exact ν.monotoneOn_pgfDefect hmean (hmem y hy) (hmem z hz)
    (mul_le_mul_of_nonneg_right hyz hs0)
private theorem tendsto_natCast_mul_pgfDefect_of_scale {ν : Measure ℕ} [IsProbabilityMeasure ν]
    {α : ℝ} {B : ℕ → ℝ} (hmean : ν.offspringMean ≤ 1)
    (hDlim : ∀ y : ℝ, 0 < y → Tendsto (fun n : ℕ => (n : ℝ) * ν.pgfDefect (y / B n)) atTop
      (𝓝 (y ^ α))) (hBtop : Tendsto B atTop atTop) {u : ℕ → ℝ} {nidx : ℕ → ℕ}
    (hn : Tendsto nidx atTop atTop) {c : ℝ} (hc : 0 < c)
    (hy : Tendsto (fun k => B (nidx k) * u k) atTop (𝓝 c)) :
    Tendsto (fun k => (nidx k : ℝ) * ν.pgfDefect (u k)) atTop (𝓝 (c ^ α)) := by
  let f : ℝ → ℕ → ℝ := fun y n => (n : ℝ) * ν.pgfDefect (y / B n)
  let g : ℝ → ℝ := fun y => y ^ α
  have hmono : ∀ᶠ n : ℕ in atTop, MonotoneOn (fun y : ℝ => f y n) (Set.Ioo (c / 2) (2 * c)) := by
    filter_upwards [hBtop.eventually_gt_atTop (2 * c)] with n hnB
    have hBn : 0 < B n := by linarith
    have h := monotoneOn_pgfDefect_mul hmean hc (inv_nonneg.mpr hBn.le) (by
      rw [mul_inv_le_iff₀ hBn]
      linarith)
    intro y hy z hz hyz
    have h' : ν.pgfDefect (y / B n) ≤ ν.pgfDefect (z / B n) := by
      simpa only [div_eq_mul_inv] using h hy hz hyz
    exact mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg n)
  have hg : ContinuousAt g c := by
    dsimp only [g]
    exact Real.continuousAt_rpow_const c α (Or.inl hc.ne')
  have hI : Set.Ioo (c / 2) (2 * c) ∈ 𝓝 c := Ioo_mem_nhds (by linarith) (by linarith)
  have hpoint : ∀ᶠ s : ℝ in 𝓝 c, Tendsto (f s) atTop (𝓝 (g s)) := by
    filter_upwards [eventually_gt_nhds hc] with s hs
    exact hDlim s hs
  have hcomp := TauCeti.tendsto_comp_nhds_of_monotoneOn
    (I := Set.Ioo (c / 2) (2 * c)) (F := f) (g := g)
    (x := fun k => B (nidx k) * u k) (nidx := nidx) hI hmono hg hpoint hy hn
  refine hcomp.congr' ?_
  filter_upwards [(hBtop.comp hn).eventually_gt_atTop 0] with k hBk
  have hBk' : 0 < B (nidx k) := by simpa only [Function.comp_apply] using hBk
  simp only [f]
  have harg : B (nidx k) * u k / B (nidx k) = u k := by field_simp [hBk'.ne']
  rw [harg]
/-- If `ν.offspringMean ≤ 1`, `B n → ∞`, `B (n + 1) / B n → 1`, and
`n D (y / B n) → y ^ α` for every `y > 0`, then `D (c u) / D u → c ^ α` at `0⁺` for every
`c > 0`. -/
theorem tendsto_pgfDefect_mul_div_nhdsGT_zero {ν : Measure ℕ} [IsProbabilityMeasure ν] {α : ℝ}
    {B : ℕ → ℝ} (hmean : ν.offspringMean ≤ 1) (hBtop : Tendsto B atTop atTop)
    (hBratio : Tendsto (fun n : ℕ => B (n + 1) / B n) atTop (𝓝 1))
    (hDlim : ∀ y : ℝ, 0 < y → Tendsto (fun n : ℕ => (n : ℝ) * ν.pgfDefect (y / B n)) atTop
      (𝓝 (y ^ α))) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun u : ℝ => ν.pgfDefect (c * u) / ν.pgfDefect u) (𝓝[>] (0 : ℝ)) (𝓝 (c ^ α)) := by
  refine tendsto_iff_seq_tendsto.2 fun t ht => ?_
  obtain ⟨nidx, hnidx_tendsto, hy_norm⟩ :=
    TauCeti.exists_tendsto_atTop_tendsto_mul_nhds_one hBtop hBratio ht
  have hDu_norm : Tendsto (fun j : ℕ => (nidx j : ℝ) * ν.pgfDefect (t j)) atTop
      (𝓝 (1 ^ α)) :=
    tendsto_natCast_mul_pgfDefect_of_scale hmean hDlim hBtop hnidx_tendsto one_pos hy_norm
  have hDu : Tendsto (fun j : ℕ => (nidx j : ℝ) * ν.pgfDefect (t j)) atTop (𝓝 1) := by
    simpa using hDu_norm
  have hratio : Tendsto (fun j : ℕ => (c * t j) / t j) atTop (𝓝 c) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ht.eventually self_mem_nhdsWithin] with j hj
    field_simp [hj.ne']
  have hy_v : Tendsto (fun j : ℕ => B (nidx j) * (c * t j)) atTop (𝓝 c) := by
    have h := hy_norm.mul hratio
    rw [one_mul] at h
    refine h.congr' ?_
    filter_upwards [ht.eventually self_mem_nhdsWithin] with j hj
    have hj_ne := hj.ne'
    field_simp [hj_ne]
  have hDv : Tendsto (fun j : ℕ => (nidx j : ℝ) * ν.pgfDefect (c * t j)) atTop
      (𝓝 (c ^ α)) := tendsto_natCast_mul_pgfDefect_of_scale hmean hDlim hBtop hnidx_tendsto hc hy_v
  have hratio_aux : Tendsto (fun j : ℕ => ((nidx j : ℝ) * ν.pgfDefect (c * t j)) /
      ((nidx j : ℝ) * ν.pgfDefect (t j))) atTop (𝓝 (c ^ α)) := by
    have h := hDv.div hDu one_ne_zero
    rw [div_one] at h
    exact h.congr fun j => by simp only [Pi.div_apply]
  refine hratio_aux.congr' ?_
  filter_upwards [hnidx_tendsto.eventually_gt_atTop 0] with j hnj
  have hnz : (nidx j : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hnj)
  exact mul_div_mul_left _ _ hnz
private theorem tendsto_pgfDefect_succ_div_of_subcritical {ν : Measure ℕ}
    [IsProbabilityMeasure ν] {α : ℝ} (hmean : ν.offspringMean ≤ 1)
    (h0 : ν.offspringMean ≠ 0) (hne1 : ν.offspringMean ≠ 1)
    (hDvar : ∀ c : ℝ, 0 < c → Tendsto (fun u : ℝ => ν.pgfDefect (c * u) / ν.pgfDefect u)
      (𝓝[>] (0 : ℝ)) (𝓝 (c ^ α))) : (Tendsto (fun j : ℕ => ν.pgfDefect (1 - (pgf id ν)^[j + 1] 0) /
        ν.pgfDefect (1 - (pgf id ν)^[j] 0)) atTop (𝓝 ν.offspringMean.toReal)) ∧
      Tendsto (fun j : ℕ => ν.pgfDefect (1 - (pgf id ν)^[j + 1] 0) /
        ν.pgfDefect (1 - (pgf id ν)^[j] 0)) atTop (𝓝 (ν.offspringMean.toReal ^ α)) := by
  have htop : ν.offspringMean ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hmean
  let m : ℝ := ν.offspringMean.toReal
  have hmpos : 0 < m := ENNReal.toReal_pos h0 htop
  have hmle : m ≤ 1 := (ENNReal.toReal_le_toReal htop ENNReal.one_ne_top).2 hmean
  have hmne : m ≠ 1 := fun hm1 => hne1 <| by
    rw [← ENNReal.ofReal_toReal htop, show ν.offspringMean.toReal = 1 from hm1]; norm_num
  have hm1 : m < 1 := lt_of_le_of_ne hmle hmne
  have h1 := measure_singleton_one_ne_one_of_tendsto_pgfDefect_mul_div hDvar
  let s : ℕ → ℝ := fun j : ℕ => 1 - (pgf id ν)^[j] 0
  have hs_pos (j : ℕ) : 0 < s j := by
    simpa only [s] using one_sub_iterate_pgf_zero_pos h0 j
  have hrec (j : ℕ) : s (j + 1) = s j - ν.pgfDefect (s j) := by
    simpa only [s] using one_sub_iterate_pgf_zero_succ ν j
  have hs_nhds : Tendsto s atTop (𝓝[>] (0 : ℝ)) := tendsto_nhdsWithin_iff.2
    ⟨by simpa only [s] using tendsto_one_sub_iterate_pgf_zero (ν := ν) hmean h1, .of_forall hs_pos⟩
  have hr : Tendsto (fun j : ℕ => s (j + 1) / s j) atTop (𝓝 m) := by
    simpa only [s, m] using tendsto_one_sub_iterate_pgf_zero_succ_div hmean
  have hDratio : Tendsto (fun j : ℕ => (s (j + 1) / s j) *
      ((1 - s (j + 2) / s (j + 1)) / (1 - s (j + 1) / s j))) atTop (𝓝 m) := by
    have hrshift : Tendsto (fun j : ℕ => s (j + 2) / s (j + 1)) atTop (𝓝 m) := by
      simpa only [Function.comp_def] using hr.comp (tendsto_add_atTop_nat 1)
    have h1m : (1 : ℝ) - m ≠ 0 := by linarith
    have h := hr.mul (((tendsto_const_nhds (x := (1 : ℝ))).sub hrshift).div
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hr) h1m)
    rwa [show m * ((1 - m) / (1 - m)) = m by field_simp [h1m]] at h
  have hD_m : Tendsto (fun j : ℕ => ν.pgfDefect (s (j + 1)) / ν.pgfDefect (s j))
      atTop (𝓝 m) := by
    refine hDratio.congr' ?_
    filter_upwards with j
    have hd1 : ν.pgfDefect (s j) = s j - s (j + 1) := by linarith [hrec j]
    have hd2 : ν.pgfDefect (s (j + 1)) = s (j + 1) - s (j + 2) := by
      linarith [hrec (j + 1)]
    rw [hd1, hd2]
    field_simp [(hs_pos j).ne', (hs_pos (j + 1)).ne']
  have hD_rpow : Tendsto (fun j : ℕ => ν.pgfDefect (s (j + 1)) / ν.pgfDefect (s j))
      atTop (𝓝 (m ^ α)) := tendsto_pgfDefect_div_of_tendsto_div hmean hDvar hs_nhds hr hmpos
  refine ⟨?_, ?_⟩
  · simpa only [s, m] using hD_m
  · simpa only [s, m] using hD_rpow
/-- Regular variation of the defect with index `α > 1` forces a subcritical or critical
offspring law to be critical. -/
theorem offspringMean_eq_one_of_tendsto_pgfDefect_mul_div {ν : Measure ℕ}
    [IsProbabilityMeasure ν] {α : ℝ} (hα : 1 < α) (hmean : ν.offspringMean ≤ 1)
    (hDvar : ∀ c : ℝ, 0 < c → Tendsto (fun u : ℝ => ν.pgfDefect (c * u) / ν.pgfDefect u)
      (𝓝[>] (0 : ℝ)) (𝓝 (c ^ α))) : ν.offspringMean = 1 := by
  by_contra hcrit
  have htop : ν.offspringMean ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hmean
  by_cases h0 : ν.offspringMean = 0
  · -- Mean zero: `D u = u`, so `D (2 u) / D u = 1` contradicts `2 ^ α > 2`.
    have hD : ∀ u : ℝ, ν.pgfDefect u = u := fun u => by
      simp [MeasureTheory.Measure.pgfDefect_def, Measure.eq_dirac_zero_of_offspringMean_eq_zero h0]
    have hlim : Tendsto (fun _ : ℝ => (2 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 ((2 : ℝ) ^ α)) := by
      refine (hDvar 2 two_pos).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      rw [hD (2 * u), hD u]; field_simp [ne_of_gt hu]
    have heq : (2 : ℝ) = (2 : ℝ) ^ α := tendsto_nhds_unique tendsto_const_nhds hlim
    have hlt : (2 : ℝ) < (2 : ℝ) ^ α := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hα
    linarith
  · -- Subcritical `0 < m < 1`: `D (s (j + 1)) / D (s j)` tends both to `m ^ α` and to `m`,
    -- contradicting `m ^ α < m`.
    let m : ℝ := ν.offspringMean.toReal
    have hmpos : 0 < m := ENNReal.toReal_pos h0 htop
    have hmle : m ≤ 1 := (ENNReal.toReal_le_toReal htop ENNReal.one_ne_top).2 hmean
    have hmne : m ≠ 1 := fun hm1 => hcrit <| by
      rw [← ENNReal.ofReal_toReal htop, show ν.offspringMean.toReal = 1 from hm1]; norm_num
    have hm1 : m < 1 := lt_of_le_of_ne hmle hmne
    obtain ⟨hD_m, hD_rpow⟩ := tendsto_pgfDefect_succ_div_of_subcritical hmean h0 hcrit hDvar
    have hlt : m ^ α < m := by
      simpa only [Real.rpow_one] using
        Real.rpow_lt_rpow_of_exponent_gt hmpos hm1 hα
    linarith [tendsto_nhds_unique hD_rpow hD_m]
private theorem tendsto_integral_inv_pgfDefect_div_natCast {ν : Measure ℕ}
    [IsProbabilityMeasure ν] {α : ℝ} (hα : 1 < α) (hmean : ν.offspringMean ≤ 1)
    (hDvar : ∀ c : ℝ, 0 < c → Tendsto (fun u : ℝ => ν.pgfDefect (c * u) / ν.pgfDefect u)
      (𝓝[>] (0 : ℝ)) (𝓝 (c ^ α))) : Tendsto (fun k : ℕ => (∫ u in (1 - (pgf id ν)^[k] 0)..(1 : ℝ),
      (ν.pgfDefect u)⁻¹) / (k : ℝ)) atTop (𝓝 1) := by
  have hcrit : ν.offspringMean = 1 :=
    offspringMean_eq_one_of_tendsto_pgfDefect_mul_div hα hmean hDvar
  have h1 := measure_singleton_one_ne_one_of_tendsto_pgfDefect_mul_div hDvar
  let s : ℕ → ℝ := fun j : ℕ => 1 - (pgf id ν)^[j] 0
  have hs_pos (j : ℕ) : 0 < s j := by
    simpa only [s] using one_sub_iterate_pgf_zero_pos (by simp [hcrit]) j
  have hs_le_one (j : ℕ) : s j ≤ 1 := by
    simpa only [s] using one_sub_iterate_pgf_zero_le_one (ν := ν) j
  have hrec (j : ℕ) : s (j + 1) = s j - ν.pgfDefect (s j) := by
    simpa only [s] using one_sub_iterate_pgf_zero_succ ν j
  have hs_next_lt (j : ℕ) : s (j + 1) < s j := by
    have hDpos := ν.pgfDefect_pos hcrit.le h1 ⟨hs_pos j, hs_le_one j⟩
    rw [hrec j]
    linarith
  have hs_nhds : Tendsto s atTop (𝓝[>] (0 : ℝ)) := tendsto_nhdsWithin_iff.2
    ⟨by simpa only [s] using tendsto_one_sub_iterate_pgf_zero (ν := ν) hcrit.le h1,
      .of_forall hs_pos⟩
  let F : ℝ → ℝ := fun r => ∫ u in r..(1 : ℝ), (ν.pgfDefect u)⁻¹
  have hinc_bound (j : ℕ) : 1 ≤ F (s (j + 1)) - F (s j) ∧
      F (s (j + 1)) - F (s j) ≤ ν.pgfDefect (s j) / ν.pgfDefect (s (j + 1)) := by
    have hlt := hs_next_lt j
    have hii1 := intervalIntegrable_inv_pgfDefect hcrit.le h1 (hs_pos (j + 1))
      (hs_le_one j) hlt.le
    have hii2 := intervalIntegrable_inv_pgfDefect hcrit.le h1 (hs_pos j)
      (le_refl (1 : ℝ)) (hs_le_one j)
    have hsplit : F (s (j + 1)) - F (s j) = ∫ u in s (j + 1)..s j, (ν.pgfDefect u)⁻¹ := by
      dsimp only [F]
      have hadd := intervalIntegral.integral_add_adjacent_intervals hii1 hii2
      linarith
    have hlen : s j - s (j + 1) = ν.pgfDefect (s j) := by
      have h := hrec j
      linarith
    have hb := intervalIntegral_inv_pgfDefect_bounds hcrit.le h1 (hs_pos (j + 1))
      (hs_le_one j) hlt hlen
    rw [hsplit]
    exact hb
  have hratio_a :
      Tendsto (fun j : ℕ => ν.pgfDefect (s (j + 1)) / ν.pgfDefect (s j)) atTop (𝓝 1) := by
    have hs_ratio : Tendsto (fun j : ℕ => s (j + 1) / s j) atTop (𝓝 1) := by
      have h := tendsto_one_sub_iterate_pgf_zero_succ_div hcrit.le
      rw [hcrit, ENNReal.toReal_one] at h
      simpa only [s] using h
    have h := tendsto_pgfDefect_div_of_tendsto_div hcrit.le hDvar hs_nhds
      hs_ratio one_pos
    simpa only [Real.one_rpow] using h
  let a : ℕ → ℝ := fun j => F (s (j + 1)) - F (s j)
  have ha_tendsto : Tendsto a atTop (𝓝 1) := by
    have hinv : Tendsto (fun j : ℕ => ν.pgfDefect (s j) / ν.pgfDefect (s (j + 1))) atTop
        (𝓝 1) := by
      have h := hratio_a.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
      rw [inv_one] at h
      refine h.congr fun j => ?_
      rw [inv_div]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (1 : ℝ)))
      hinv (Eventually.of_forall fun j => (hinc_bound j).1)
      (Eventually.of_forall fun j => (hinc_bound j).2)
  have hces : Tendsto (fun k : ℕ => (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, a j) atTop (𝓝 1) :=
    ha_tendsto.cesaro
  have hsum (k : ℕ) : ∑ j ∈ Finset.range k, a j = F (s k) := by
    have h := Finset.sum_range_sub (fun j => F (s j)) k
    have hs0 : s 0 = 1 := by simp [s]
    have hF1 : F 1 = 0 := by simp [F]
    dsimp only [a]
    rw [h, hs0, hF1, sub_zero]
  have hFoverk : Tendsto (fun k : ℕ => F (s k) / (k : ℝ)) atTop (𝓝 1) := by
    refine hces.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hk)
    rw [← hsum k]
    field_simp [hkR]
  simpa only [s, F] using hFoverk
/-- **Slack's estimate:** if `ν.offspringMean ≤ 1`, `D` is regularly varying of index `α > 1` at
`0`, and `s j = 1 - f^[j] 0`, then `j * D (s j) / s j → 1 / (α - 1)`. -/
theorem tendsto_natCast_mul_pgfDefect_one_sub_iterate_pgf_zero_div {ν : Measure ℕ}
    [IsProbabilityMeasure ν] {α : ℝ} (hα : 1 < α) (hmean : ν.offspringMean ≤ 1)
    (hDvar : ∀ c : ℝ, 0 < c → Tendsto (fun u : ℝ => ν.pgfDefect (c * u) / ν.pgfDefect u)
      (𝓝[>] (0 : ℝ)) (𝓝 (c ^ α))) :
    Tendsto (fun j : ℕ => (j : ℝ) * ν.pgfDefect (1 - (pgf id ν)^[j] 0) /
      (1 - (pgf id ν)^[j] 0)) atTop (𝓝 (1 / (α - 1))) := by
  have hcrit : ν.offspringMean = 1 :=
    offspringMean_eq_one_of_tendsto_pgfDefect_mul_div hα hmean hDvar
  have h1 := measure_singleton_one_ne_one_of_tendsto_pgfDefect_mul_div hDvar
  let s : ℕ → ℝ := fun j : ℕ => 1 - (pgf id ν)^[j] 0
  have hcrit0 : ν.offspringMean ≠ 0 := by simp [hcrit]
  have hs_pos (j : ℕ) : 0 < s j := by
    simpa only [s] using one_sub_iterate_pgf_zero_pos hcrit0 j
  have hs_tendsto0 : Tendsto s atTop (𝓝 0) := by
    simpa only [s] using tendsto_one_sub_iterate_pgf_zero (ν := ν) hcrit.le h1
  have hs_nhds : Tendsto s atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hs_tendsto0, Eventually.of_forall hs_pos⟩
  let F : ℝ → ℝ := fun r => ∫ u in r..(1 : ℝ), (ν.pgfDefect u)⁻¹
  -- Stage 1: the integral `F` is asymptotically `s j / D (s j)`.
  have hFk : Tendsto (fun j : ℕ => F (s j) * ((α - 1) * ν.pgfDefect (s j) / s j)) atTop (𝓝 1) :=
    (tendsto_integral_inv_pgfDefect_mul hα hcrit.le hDvar).comp hs_nhds
  -- Stage 2: the average integral `F (s k) / k` tends to `1` (Cesàro step).
  have hFoverk : Tendsto (fun k : ℕ => F (s k) / (k : ℝ)) atTop (𝓝 1) := by
    simpa only [s, F] using tendsto_integral_inv_pgfDefect_div_natCast hα hmean hDvar
  -- Stage 3: inversion of the asymptotic integral identifies Slack's limit.
  have hquot := hFk.div hFoverk one_ne_zero
  have hquot1 : Tendsto (fun k : ℕ => (F (s k) * ((α - 1) * ν.pgfDefect (s k) / s k)) / (F (s k) /
    (k : ℝ))) atTop (𝓝 1) := by
    have h := hquot
    rw [div_one] at h
    exact h.congr fun k => by simp only [Pi.div_apply]
  have hkD_aux : Tendsto (fun k : ℕ => (k : ℝ) * (α - 1) * ν.pgfDefect (s k) / s k) atTop
      (𝓝 1) := by
    refine hquot1.congr' ?_
    filter_upwards [eventually_gt_atTop 0,
      hFoverk.eventually_ne (by norm_num : (1 : ℝ) ≠ 0)] with k hk hFratio
    have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hk)
    have hFne : F (s k) ≠ 0 := (div_ne_zero_iff.mp hFratio).1
    have hskne : s k ≠ 0 := (hs_pos k).ne'
    field_simp [hkR, hFne, hskne]
  have hmul := hkD_aux.const_mul ((α - 1)⁻¹)
  have hval : (α - 1)⁻¹ * 1 = (α - 1)⁻¹ := mul_one _
  rw [hval] at hmul
  have hfinal : Tendsto (fun j : ℕ => (j : ℝ) * ν.pgfDefect (s j) / s j) atTop (𝓝 ((α - 1)⁻¹)) := by
    refine hmul.congr' ?_
    filter_upwards with k
    have hαne : (α - 1) ≠ 0 := by linarith
    have hskne : s k ≠ 0 := (hs_pos k).ne'
    field_simp [hαne, hskne]
  simpa only [s, one_div] using hfinal
end TauCeti.Probability
