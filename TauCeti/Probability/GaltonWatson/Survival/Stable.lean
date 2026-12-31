/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Probability.GaltonWatson.Defect
public import TauCeti.Probability.GaltonWatson.Survival.ExtinctionDefect
public import TauCeti.Probability.GaltonWatson.OffspringSum.Stable
public import TauCeti.Probability.GaltonWatson.Survival.Ratio
public import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Moments
public import TauCeti.Topology.Order.Monotone.JointContinuity
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import TauCeti.Analysis.Asymptotics.RegularVariation.Norming
public import TauCeti.Analysis.Asymptotics.RegularVariation.Karamata
/-!
# Extinction at the stable scale
Let `ν` be an offspring law on `ℕ` whose Łukasiewicz walk has the spectrally positive
`α`-stable limit `S₀(α, 1, s_α, m_α)` with Laplace exponent `λ ^ α`, for `1 < α < 2`, along a
positive norming `B`, and let `s k = 1 - f^[k] 0` be the generation-`k` survival probability, where
`f` is the offspring generating function. The stable limit forces `ν` to be critical. This file
proves that at the time scale `k n ∼ δ n / B n`, `B n * s (k n)` tends to
`((α - 1) δ) ^ (-1 / (α - 1))`. Duquesne and Le Gall, Theorem 2.3.2, give the extinction
condition (2.28); only the route from the stable limit to the defect asymptotics differs: the
defect `D u = f (1 - u) - (1 - u)` satisfies `n D (y / B n) → y ^ α`, is compared with `∫ du / D u`
by Karamata's theorem, and `s k - s (k + 1) = D (s k)` identifies the iterate scale. The final
step is Slack's classical survival estimate.
## Main result
* `TauCeti.Probability.tendsto_mul_one_sub_pgf_iterate`: if `k n * B n / n → δ > 0`, then
  `B n * (1 - f^[k n] 0) → ((α - 1) δ) ^ (-1 / (α - 1))`.
## References
* T. Duquesne and J.-F. Le Gall, *Random trees, Lévy processes and spatial branching processes*,
  Astérisque 281, Société Mathématique de France, 2002, Theorem 2.3.2 and condition (2.28), p. 53.
* R. S. Slack, *A branching process with mean one and possibly infinite variance*,
  Z. Wahrscheinlichkeitstheorie verw. Gebiete 9 (1968), 139–145.
* I. Kortchemski, *A simple proof of Duquesne's theorem on contour processes of conditioned
  Galton–Watson trees*, Séminaire de Probabilités XLV (2013), pp. 537–558.
* I. Kortchemski, *random-trees-lean* v1.0.1,
  github.com/igor-kortchemski/random-trees-lean, `BGW.StableTrees`, in particular
  `Survival.tendsto_realGF_expansion` and `Survival.tendsto_survivalProb_scaled`; the proofs in
  this file are independent of that formalization.
-/
public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology BoundedContinuousFunction
namespace TauCeti.Probability
private theorem tendsto_natCast_mul_pgfDefect_of_scale {ν : Measure ℕ} [IsProbabilityMeasure ν] {α :
  ℝ} {B : ℕ → ℝ} (hcrit : ν.offspringMean = 1) (hDlim : ∀ y : ℝ, 0 < y → Tendsto (fun n : ℕ => (n :
  ℝ) * ν.pgfDefect (y / B n)) atTop (𝓝 (y ^ α))) (hBtop : Tendsto B atTop atTop) {u : ℕ → ℝ} {nidx :
  ℕ → ℕ} (hn : Tendsto nidx atTop atTop)
  {c : ℝ} (hc : 0 < c) (hy : Tendsto (fun k => B (nidx k) * u k) atTop (𝓝 c)) : Tendsto (fun
  k => (nidx k : ℝ) * ν.pgfDefect (u k)) atTop (𝓝 (c ^ α)) := by
  let f : ℝ → ℕ → ℝ := fun y n => (n : ℝ) * ν.pgfDefect (y / B n)
  let g : ℝ → ℝ := fun y => y ^ α
  let I : Set ℝ := Set.Ioo (c / 2) (2 * c)
  have hI : I ∈ 𝓝 c := Ioo_mem_nhds (by linarith) (by linarith)
  have hmono : ∀ᶠ n : ℕ in atTop, MonotoneOn (fun y : ℝ => f y n) I := by
    filter_upwards [hBtop.eventually_gt_atTop (2 * c)] with n hnB
    intro y hy z hz hyz
    have hBn : 0 < B n := by linarith
    have hy_mem : y / B n ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (by linarith [hy.1]) hBn.le, ?_⟩
      rw [div_le_one hBn]; linarith [hy.2]
    have hz_mem : z / B n ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (by linarith [hz.1]) hBn.le, ?_⟩
      rw [div_le_one hBn]; linarith [hz.2]
    have h := ν.monotoneOn_pgfDefect hcrit.le hy_mem hz_mem
      (div_le_div_of_nonneg_right hyz hBn.le)
    exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)
  have hg : ContinuousAt g c := by
    dsimp only [g]
    exact Real.continuousAt_rpow_const c α (Or.inl hc.ne')
  have hlt : ∃ᶠ y in 𝓝[<] c, Tendsto (f y) atTop (𝓝 (g y)) := by
    have hpos : ∀ᶠ y in 𝓝[<] c, 0 < y :=
      (eventually_gt_nhds hc).filter_mono nhdsWithin_le_nhds
    exact (hpos.mono fun y hy => hDlim y hy).frequently
  have hgt : ∃ᶠ y in 𝓝[>] c, Tendsto (f y) atTop (𝓝 (g y)) := by
    have hpos : ∀ᶠ y in 𝓝[>] c, 0 < y :=
      (eventually_gt_nhds hc).filter_mono nhdsWithin_le_nhds
    exact (hpos.mono fun y hy => hDlim y hy).frequently
  have hjoint := TauCeti.tendsto_uncurry_nhds_prod_of_monotoneOn (f := f) (g := g)
    (I := I) hI hmono hg hlt hgt
  have hcomp := hjoint.comp (hy.prodMk hn)
  refine hcomp.congr' ?_
  filter_upwards [(hBtop.comp hn).eventually_gt_atTop 0] with k hBk
  have hBk' : 0 < B (nidx k) := by simpa only [Function.comp_apply] using hBk
  simp only [Function.comp_apply, Function.uncurry, f]
  have harg : B (nidx k) * u k / B (nidx k) = u k := by field_simp [hBk'.ne']
  rw [harg]
private theorem pgfDefect_ratio_tendsto_of_ratio {ν : Measure ℕ} [IsProbabilityMeasure ν] {α : ℝ}
    {B : ℕ → ℝ} (hcrit : ν.offspringMean = 1)
    (hBtop : Tendsto B atTop atTop)
    (hBratio : Tendsto (fun n : ℕ => B (n + 1) / B n) atTop (𝓝 1))
    (hDlim : ∀ y : ℝ, 0 < y → Tendsto (fun n : ℕ => (n : ℝ) * ν.pgfDefect (y / B n)) atTop
      (𝓝 (y ^ α))) {u v : ℕ → ℝ} (hu_pos : ∀ j : ℕ, 0 < u j)
    (hu_tendsto0 : Tendsto u atTop (𝓝 0)) {c : ℝ} (hv_ratio : Tendsto (fun j : ℕ => v j / u j)
      atTop (𝓝 c)) (hc : 0 < c) :
    Tendsto (fun j : ℕ => ν.pgfDefect (v j) / ν.pgfDefect (u j)) atTop (𝓝 (c ^ α)) := by
  have hu : Tendsto u atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hu_tendsto0, Eventually.of_forall hu_pos⟩
  obtain ⟨nidx, hnidx_tendsto, hy_norm⟩ :=
    TauCeti.exists_tendsto_atTop_tendsto_mul_nhds_one hBtop hBratio hu
  have hDu_norm : Tendsto (fun j : ℕ => (nidx j : ℝ) * ν.pgfDefect (u j)) atTop (𝓝 (1 ^ α)) :=
    tendsto_natCast_mul_pgfDefect_of_scale hcrit hDlim hBtop hnidx_tendsto one_pos hy_norm
  have hDu : Tendsto (fun j : ℕ => (nidx j : ℝ) * ν.pgfDefect (u j)) atTop (𝓝 1) := by
    simpa using hDu_norm
  have hy_v : Tendsto (fun j : ℕ => B (nidx j) * v j) atTop (𝓝 c) := by
    have h := hy_norm.mul hv_ratio
    rw [one_mul] at h
    refine h.congr' ?_
    filter_upwards with j
    have hu_ne := (hu_pos j).ne'
    field_simp [hu_ne]
  have hDv : Tendsto (fun j : ℕ => (nidx j : ℝ) * ν.pgfDefect (v j)) atTop (𝓝 (c ^ α)) :=
    tendsto_natCast_mul_pgfDefect_of_scale hcrit hDlim hBtop hnidx_tendsto hc hy_v
  have hratio_aux : Tendsto (fun j : ℕ => ((nidx j : ℝ) * ν.pgfDefect (v j)) / ((nidx j : ℝ) *
    ν.pgfDefect (u j))) atTop (𝓝 (c ^ α)) := by
    have h := hDv.div hDu one_ne_zero
    rw [div_one] at h
    exact h.congr fun j => by simp only [Pi.div_apply]
  refine hratio_aux.congr' ?_
  filter_upwards [hnidx_tendsto.eventually_gt_atTop 0] with j hnj
  have hnz : (nidx j : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hnj)
  exact mul_div_mul_left _ _ hnz
/-- The defect is regularly varying at `0`: `D (c u) / D u → c ^ α` for every `c > 0`. -/
theorem pgfDefect_tendsto_div_zero {ν : Measure ℕ} [IsProbabilityMeasure ν] {α : ℝ} {B : ℕ →
  ℝ} (hcrit : ν.offspringMean = 1)
  (hBtop : Tendsto B atTop atTop)
  (hBratio : Tendsto (fun n : ℕ => B (n + 1) / B n) atTop (𝓝 1))
  (hDlim : ∀ y : ℝ, 0 < y → Tendsto (fun n : ℕ => (n : ℝ) * ν.pgfDefect (y / B n)) atTop (𝓝 (y ^
  α))) {c : ℝ} (hc : 0 < c) : Tendsto (fun u : ℝ => ν.pgfDefect (c * u) / ν.pgfDefect u) (𝓝[>] (0 :
  ℝ)) (𝓝 (c ^ α)) := by
  classical
  refine tendsto_iff_seq_tendsto.2 fun t ht => ?_
  have ht0 : Tendsto t atTop (𝓝 0) := ht.mono_right nhdsWithin_le_nhds
  have ht_pos : ∀ᶠ j : ℕ in atTop, 0 < t j := ht.eventually self_mem_nhdsWithin
  let u : ℕ → ℝ := fun j => if 0 < t j then t j else 1
  have hu_pos : ∀ j : ℕ, 0 < u j := by
    intro j; unfold u; split_ifs with hj
    · exact hj
    · norm_num
  have hu_tendsto0 : Tendsto u atTop (𝓝 0) := by
    refine ht0.congr' ?_
    filter_upwards [ht_pos] with j hj; simp [u, hj]
  have hratio : Tendsto (fun j : ℕ => (c * u j) / u j) atTop (𝓝 c) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards with j
    field_simp [(hu_pos j).ne']
  have h := pgfDefect_ratio_tendsto_of_ratio hcrit hBtop hBratio hDlim hu_pos hu_tendsto0
    (v := fun j => c * u j) hratio hc
  refine h.congr' ?_
  filter_upwards [ht_pos] with j htj
  simp [u, htj]
private noncomputable def pgfIterateSurvival (ν : Measure ℕ) (j : ℕ) : ℝ :=
  1 - (pgf id ν)^[j] 0
private theorem pgfIterateSurvival_le_one {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hcrit0 : ν.offspringMean ≠ 0) (j : ℕ) : pgfIterateSurvival ν j ≤ 1 := by
  have hmem := iterate_pgf_zero_mem_Ico (ν := ν) hcrit0 j
  dsimp only [pgfIterateSurvival]; linarith [hmem.1]
private theorem pgfIterateSurvival_tendsto_zero {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hcrit : ν.offspringMean = 1) (h1 : ν {1} ≠ 1) :
    Tendsto (pgfIterateSurvival ν) atTop (𝓝 0) := by
  have hcrit0 : ν.offspringMean ≠ 0 := by simp [hcrit]
  have hs_iter_one := tendsto_nhds_of_tendsto_nhdsWithin
    (tendsto_iterate_pgf_zero_nhdsLT_one hcrit0 hcrit.le h1)
  have h : Tendsto (fun j : ℕ => 1 - (pgf id ν)^[j] 0) atTop (𝓝 (1 - 1)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub hs_iter_one
  rw [sub_self] at h
  unfold pgfIterateSurvival
  exact h
private theorem intervalIntegrable_inv_pgfDefect {ν : Measure ℕ} [IsProbabilityMeasure ν] (hcrit :
  ν.offspringMean ≤ 1) (h1 : ν {1} ≠ 1) {a b : ℝ} (ha : 0 < a) (hb : b ≤ 1) (hab : a ≤ b) :
  IntervalIntegrable (fun u : ℝ => (ν.pgfDefect u)⁻¹) volume a b := by
  have hcontD : ContinuousOn (ν.pgfDefect) (Icc a b) := by
    refine (ν.continuousOn_pgfDefect).mono ?_
    intro u hu; exact ⟨le_trans ha.le hu.1, le_trans hu.2 hb⟩
  have hcontInv : ContinuousOn (fun u : ℝ => (ν.pgfDefect u)⁻¹) (Icc a b) :=
    hcontD.inv₀ fun u hu =>
      (ν.pgfDefect_pos hcrit h1 ⟨ha.trans_le hu.1, le_trans hu.2 hb⟩).ne'
  have hcontInv' : ContinuousOn (fun u : ℝ => (ν.pgfDefect u)⁻¹) (uIcc a b) := by
    rwa [uIcc_of_le hab]
  exact hcontInv'.intervalIntegrable
private def pgfDefectExt (ν : Measure ℕ) (u : ℝ) : ℝ :=
  (Icc (0 : ℝ) 1).piecewise (ν.pgfDefect) (fun _ => 0) u
private noncomputable def pgfDefectU (ν : Measure ℕ) (t : ℝ) : ℝ :=
  if 1 ≤ t then ((t ^ 2) * pgfDefectExt ν t⁻¹)⁻¹ else 1
private theorem pgfDefectU_measurable {ν : Measure ℕ} [IsFiniteMeasure ν] :
    Measurable (pgfDefectU ν) := by
  have hDmeas : Measurable (pgfDefectExt ν) := by
    unfold pgfDefectExt; exact (ν.continuousOn_pgfDefect).measurable_piecewise continuousOn_const
      measurableSet_Icc
  have hbase_meas : Measurable (fun t : ℝ => ((t ^ 2) * pgfDefectExt ν t⁻¹)⁻¹) := by
    have hpow : Measurable (fun t : ℝ => t ^ 2) := measurable_id.pow_const 2
    have hmul : Measurable (fun t : ℝ => (t ^ 2) * pgfDefectExt ν t⁻¹) :=
      hpow.mul (hDmeas.comp measurable_inv)
    exact measurable_inv.comp hmul
  unfold pgfDefectU
  exact Measurable.ite (show MeasurableSet {t : ℝ | 1 ≤ t} from measurableSet_Ici) hbase_meas
    measurable_const
private theorem pgfDefectU_of_one_le (ν : Measure ℕ) {t : ℝ} (ht : 1 ≤ t) :
    pgfDefectU ν t = ((t ^ 2) * ν.pgfDefect t⁻¹)⁻¹ := by
  have htpos : 0 < t := lt_of_lt_of_le one_pos ht
  have hinvpos : 0 < t⁻¹ := inv_pos.mpr htpos
  have hinvle : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
  unfold pgfDefectU
  simp [ht, pgfDefectExt, Set.piecewise, Set.mem_Icc, hinvpos.le, hinvle]
private theorem pgfDefectU_regularlyVarying {ν : Measure ℕ} [IsProbabilityMeasure ν] {α : ℝ}
  (hcrit : ν.offspringMean = 1) (h1 : ν {1} ≠ 1) (hDvar : ∀ c : ℝ, 0 < c → Tendsto (fun
  u : ℝ => ν.pgfDefect (c * u) / ν.pgfDefect u) (𝓝[>] (0 : ℝ)) (𝓝 (c ^ α))) :
  IsRegularlyVarying (α - 2) (pgfDefectU ν) := by
  have hUform : ∀ t : ℝ, 1 ≤ t → pgfDefectU ν t = ((t ^ 2) * ν.pgfDefect t⁻¹)⁻¹ :=
    fun t ht => pgfDefectU_of_one_le ν ht
  refine ⟨?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have htpos : 0 < t := lt_of_lt_of_le one_pos ht
    have hinvpos : 0 < t⁻¹ := inv_pos.mpr htpos
    have hinvle : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
    have hDpos : 0 < ν.pgfDefect t⁻¹ :=
      ν.pgfDefect_pos hcrit.le h1 ⟨hinvpos, hinvle⟩
    rw [hUform t ht]; exact inv_pos.mpr (mul_pos (sq_pos_of_pos htpos) hDpos)
  · -- Stage 2: compute the ratio using the assumed regular variation of the defect.
    intro c hc
    have hc_ne : c ≠ 0 := hc.ne'
    have hsubst_tendsto : Tendsto (fun t : ℝ => (t * c)⁻¹) atTop (𝓝[>] (0 : ℝ)) := by
      have hmul_top : Tendsto (fun t : ℝ => t * c) atTop atTop :=
        tendsto_id.atTop_mul_const hc
      have hzero : Tendsto (fun t : ℝ => (t * c)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hmul_top
      have hpos : ∀ᶠ t : ℝ in atTop, 0 < (t * c)⁻¹ := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; exact inv_pos.mpr (mul_pos ht hc)
      exact tendsto_nhdsWithin_iff.2 ⟨hzero, hpos⟩
    have hvar_c := (hDvar c hc).comp hsubst_tendsto
    have hvar_comp : Tendsto (fun t : ℝ => ν.pgfDefect (c * (t * c)⁻¹) / ν.pgfDefect ((t * c)⁻¹))
      atTop (𝓝 (c ^ α)) := by
      refine hvar_c.congr' ?_
      filter_upwards with t; simp only [Function.comp_def]
    have hratio_eq : ∀ᶠ t : ℝ in atTop, pgfDefectU ν (t * c) / pgfDefectU ν t = (1 / c ^ 2) *
      (ν.pgfDefect (c * (t * c)⁻¹) / ν.pgfDefect ((t * c)⁻¹)) := by
      filter_upwards [eventually_ge_atTop (max (1 : ℝ) (1 / c))] with t ht; have ht1 : 1 ≤ t :=
        le_trans (le_max_left _ _) ht
      have htc : 1 ≤ t * c := by
        have h1c : 1 / c ≤ t := le_trans (le_max_right _ _) ht
        have := mul_le_mul_of_nonneg_right h1c hc.le
        have hcc : (1 / c) * c = 1 := by field_simp [hc_ne]
        linarith
      have htpos : 0 < t := lt_of_lt_of_le one_pos ht1
      have htcpos : 0 < t * c := mul_pos htpos hc
      rw [hUform (t * c) htc, hUform t ht1]
      have hEq1 : ν.pgfDefect (c * (t * c)⁻¹) = ν.pgfDefect t⁻¹ := by
        congr 1
        field_simp [hc_ne, htpos.ne']
      have hDp1 : ν.pgfDefect t⁻¹ ≠ 0 :=
        (ν.pgfDefect_pos hcrit.le h1 ⟨inv_pos.mpr htpos, inv_le_one_of_one_le₀ ht1⟩).ne'
      have hDp2 : ν.pgfDefect ((t * c)⁻¹) ≠ 0 :=
        (ν.pgfDefect_pos hcrit.le h1 ⟨inv_pos.mpr htcpos, inv_le_one_of_one_le₀ htc⟩).ne'
      rw [hEq1]; field_simp [hc_ne, htcpos.ne', htpos.ne', hDp1, hDp2]
    have hlim_comp : Tendsto (fun t : ℝ => (1 / c ^ 2) * (ν.pgfDefect (c * (t * c)⁻¹) /
      ν.pgfDefect ((t * c)⁻¹))) atTop (𝓝 (c ^ (α - 2))) := by
      have h := hvar_comp.const_mul (1 / c ^ 2)
      have hpow : (1 / c ^ 2) * c ^ α = c ^ (α - 2) := by
        rw [Real.rpow_sub hc α (2 : ℝ), Real.rpow_two]; field_simp [pow_ne_zero 2 hc.ne']
      rwa [hpow] at h
    exact hlim_comp.congr' (hratio_eq.mono fun t ht => ht.symm)
private theorem pgfDefectU_integral_tendsto {ν : Measure ℕ} [IsProbabilityMeasure ν] {α : ℝ}
  (hα : 1 < α) (hcrit : ν.offspringMean = 1) (h1 : ν {1} ≠ 1)
  (hDvar : ∀ c : ℝ, 0 < c → Tendsto (fun u : ℝ => ν.pgfDefect (c * u) / ν.pgfDefect u)
    (𝓝[>] (0 : ℝ)) (𝓝 (c ^ α))) : Tendsto (fun t : ℝ => (∫ s in (1 : ℝ)..t, pgfDefectU ν s) *
    ((α - 1) * t * ν.pgfDefect t⁻¹)) atTop (𝓝 1) := by
  have hUmeas : Measurable (pgfDefectU ν) := pgfDefectU_measurable
  have hUvar : IsRegularlyVarying (α - 2) (pgfDefectU ν) :=
    pgfDefectU_regularlyVarying hcrit h1 hDvar
  have hUform : ∀ t : ℝ, 1 ≤ t → pgfDefectU ν t = ((t ^ 2) * ν.pgfDefect t⁻¹)⁻¹ :=
    fun t ht => pgfDefectU_of_one_le ν ht
  have hDcontInv : ContinuousOn (fun t : ℝ => ν.pgfDefect t⁻¹) (Ici (1 : ℝ)) := by
    have hinv_cont : ContinuousOn (fun t : ℝ => t⁻¹) (Ici (1 : ℝ)) := by
      refine continuousOn_inv₀.mono ?_
      intro t ht; have htpos : 0 < t := lt_of_lt_of_le one_pos ht; simp [htpos.ne']
    refine (ν.continuousOn_pgfDefect).comp hinv_cont ?_
    intro t ht; have htpos : 0 < t := lt_of_lt_of_le one_pos ht; exact ⟨inv_nonneg.mpr htpos.le,
      inv_le_one_of_one_le₀ ht⟩
  have hgcont : ContinuousOn (fun t : ℝ => t ^ 2 * ν.pgfDefect t⁻¹) (Ici (1 : ℝ)) := by
    exact (continuous_pow 2).continuousOn.mul hDcontInv
  have hfcont : ContinuousOn (fun t : ℝ => ((t ^ 2) * ν.pgfDefect t⁻¹)⁻¹) (Ici (1 : ℝ)) := by
    refine hgcont.inv₀ ?_
    intro t ht; have htpos : 0 < t := lt_of_lt_of_le one_pos ht; have hDpos : 0 < ν.pgfDefect t⁻¹ :=
      ν.pgfDefect_pos hcrit.le h1
        ⟨inv_pos.mpr htpos, inv_le_one_of_one_le₀ ht⟩
    exact (mul_pos (sq_pos_of_pos htpos) hDpos).ne'
  have hUcont : ContinuousOn (pgfDefectU ν) (Ici (1 : ℝ)) :=
    hfcont.congr fun t ht => hUform t ht
  have hint : ∀ x : ℝ, IntegrableOn (pgfDefectU ν) (Ioc (1 : ℝ) x) := fun x =>
    (hUcont.mono (show Icc (1 : ℝ) x ⊆ Ici (1 : ℝ) from fun _ ht => ht.1)).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hρ : -1 ≤ α - 2 := by linarith
  have hK := hUvar.tendsto_mul_div_integral (c := (1 : ℝ)) hUmeas hint hρ
  have hKloc : α - 2 + 1 = α - 1 := by ring
  rw [hKloc] at hK; have hKinv := hK.inv₀ (by linarith : α - 1 ≠ 0)
  have hratio_event : ∀ᶠ t : ℝ in atTop, (t * pgfDefectU ν t / ∫ s in (1 : ℝ)..t, pgfDefectU ν s)⁻¹
    = (∫ s in (1 : ℝ)..t, pgfDefectU ν s) * (t * ν.pgfDefect t⁻¹) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht; have htpos : 0 < t := lt_of_lt_of_le
      one_pos ht; have hDpos : 0 < ν.pgfDefect t⁻¹ :=
      ν.pgfDefect_pos hcrit.le h1
        ⟨inv_pos.mpr htpos, inv_le_one_of_one_le₀ ht⟩
    rw [hUform t ht]
    have hprod : t * ((t ^ 2) * ν.pgfDefect t⁻¹)⁻¹ = (t * ν.pgfDefect t⁻¹)⁻¹ := by
      field_simp [htpos.ne', hDpos.ne']
    rw [hprod, inv_div, div_eq_mul_inv, inv_inv]
  have hKprod : Tendsto (fun t : ℝ => (∫ s in (1 : ℝ)..t, pgfDefectU ν s) * (t * ν.pgfDefect t⁻¹))
    atTop (𝓝 ((α - 1)⁻¹)) := by
    refine hKinv.congr' ?_
    filter_upwards [hratio_event] with t ht; exact ht
  have hmul := hKprod.const_mul (α - 1)
  have hval : (α - 1) * (α - 1)⁻¹ = 1 :=
    mul_inv_cancel₀ (by linarith : α - 1 ≠ 0)
  rw [hval] at hmul; refine hmul.congr' ?_; filter_upwards with t; ring
private theorem pgfDefectU_integral_eq_inv {ν : Measure ℕ} [IsProbabilityMeasure ν] (hcrit :
  ν.offspringMean = 1) (h1 : ν {1} ≠ 1) {t : ℝ} (ht : 1 ≤ t) : (∫ s in (1 : ℝ)..t, pgfDefectU ν s) =
  ∫ u in t⁻¹..1, (ν.pgfDefect u)⁻¹ := by
  let f : ℝ → ℝ := fun s => s⁻¹
  let f' : ℝ → ℝ := fun s => -(s ^ 2)⁻¹
  let g : ℝ → ℝ := fun u => (ν.pgfDefect u)⁻¹
  have hf : ContinuousOn f (uIcc 1 t) := by
    rw [uIcc_of_le ht]; refine continuousOn_inv₀.mono ?_; intro s hs; have hspos : 0 < s :=
      lt_of_lt_of_le one_pos hs.1; simp [hspos.ne']
  have hff' : ∀ x ∈ Ioo (min (1 : ℝ) t) (max (1 : ℝ) t), HasDerivAt f (f' x) x := by
    intro x hx; rw [min_eq_left ht, max_eq_right ht] at hx; have hxpos : 0 < x := lt_trans
      zero_lt_one hx.1; simpa only [f, f'] using hasDerivAt_inv hxpos.ne'
  have hf' : ∀ x ∈ Ioo (min (1 : ℝ) t) (max (1 : ℝ) t), f' x ≤ 0 := by
    intro x _hx; simp only [f']; exact neg_nonpos.mpr (inv_nonneg.mpr (sq_nonneg x))
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (a := (1 : ℝ)) (b := t) (f := f) (f' := f') (g := g) hf hff' hf'
  have hL : (∫ x in (1 : ℝ)..t, (g ∘ f) x * f' x) = -(∫ x in (1 : ℝ)..t, pgfDefectU ν x) := by
    rw [← intervalIntegral.integral_neg]; apply intervalIntegral.integral_congr; intro x hx; have
      hx1 : 1 ≤ x := (uIcc_of_le ht ▸ hx).1; have hxpos : 0 < x := lt_of_lt_of_le one_pos hx1; have
      hDpos : 0 < ν.pgfDefect x⁻¹ :=
      ν.pgfDefect_pos hcrit.le h1
        ⟨inv_pos.mpr hxpos, inv_le_one_of_one_le₀ hx1⟩
    have hUformx : pgfDefectU ν x = ((x ^ 2) * ν.pgfDefect x⁻¹)⁻¹ :=
      pgfDefectU_of_one_le ν hx1
    simp only [Function.comp_apply, f, f', g, hUformx]; field_simp [hxpos.ne', hDpos.ne']
  have hR : (∫ u in f 1..f t, g u) = -(∫ u in t⁻¹..1, g u) := by
    simp only [f, inv_one]; exact intervalIntegral.integral_symm (t⁻¹) 1
  rw [hL, hR] at hsub; exact neg_inj.mp hsub
private theorem pgfDefect_integral_tendsto {ν : Measure ℕ} [IsProbabilityMeasure ν] {α : ℝ}
  (hα : 1 < α) (hcrit : ν.offspringMean = 1) (h1 : ν {1} ≠ 1) (hDvar : ∀ c : ℝ, 0 < c →
  Tendsto (fun u : ℝ => ν.pgfDefect (c * u) / ν.pgfDefect u) (𝓝[>] (0 : ℝ)) (𝓝 (c ^ α))) :
  Tendsto (fun s : ℝ => (∫ u in s..(1 : ℝ), (ν.pgfDefect u)⁻¹) * ((α - 1) * ν.pgfDefect s / s))
    (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hU := pgfDefectU_integral_tendsto hα hcrit h1 hDvar
  have hcomp := hU.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  have hev : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), (∫ x in (1 : ℝ)..s⁻¹, pgfDefectU ν x) * ((α - 1) * s⁻¹ *
    ν.pgfDefect (s⁻¹)⁻¹) = (∫ u in s..(1 : ℝ), (ν.pgfDefect u)⁻¹) * ((α - 1) * ν.pgfDefect s / s) :=
    by
    have hle_ev : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), s ≤ 1 :=
      eventually_nhdsWithin_of_eventually_nhds (Iic_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    filter_upwards [self_mem_nhdsWithin, hle_ev] with s hs hle; have hspos : 0 < s := hs; have hs1 :
      s ≤ 1 := hle; have hsinv1 : 1 ≤ s⁻¹ := (one_le_inv₀ hspos).2 hs1; have hsub :=
      pgfDefectU_integral_eq_inv hcrit h1 hsinv1; rw [hsub]; have hinv_inv : (s⁻¹)⁻¹ = s := inv_inv
      s; rw [hinv_inv]; field_simp [hspos.ne']
  refine hcomp.congr' ?_
  exact hev.mono fun s hs => hs
/-- The increment of the reciprocal integral `∫ du / D u` over one iterate is comparable to
`1`: its value lies between `1` and `D b / D a`. -/
private theorem intervalIntegral_inv_pgfDefect_bounds {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hcrit : ν.offspringMean ≤ 1) (h1 : ν {1} ≠ 1) {a b : ℝ}
    (ha : 0 < a) (hb : b ≤ 1) (hab : a < b) (hlen : b - a = ν.pgfDefect b) :
    1 ≤ ∫ u in a..b, (ν.pgfDefect u)⁻¹ ∧
      (∫ u in a..b, (ν.pgfDefect u)⁻¹) ≤ ν.pgfDefect b / ν.pgfDefect a := by
  have hle : a ≤ b := hab.le
  have hmem_a : a ∈ Icc (0 : ℝ) 1 := ⟨ha.le, le_trans hle hb⟩
  have hmem_b : b ∈ Icc (0 : ℝ) 1 := ⟨ha.le.trans hle, hb⟩
  have hmono := ν.monotoneOn_pgfDefect hcrit
  have hDapos : 0 < ν.pgfDefect a := ν.pgfDefect_pos hcrit h1 ⟨ha, hmem_a.2⟩
  have hDbpos : 0 < ν.pgfDefect b := ν.pgfDefect_pos hcrit h1 ⟨ha.trans hab, hmem_b.2⟩
  have hii : IntervalIntegrable (fun u : ℝ => (ν.pgfDefect u)⁻¹) volume a b :=
    intervalIntegrable_inv_pgfDefect hcrit h1 ha hb hle
  have hlow_pt : ∀ u ∈ Icc a b, (ν.pgfDefect b)⁻¹ ≤ (ν.pgfDefect u)⁻¹ := by
    intro u hu
    have hmem_u : u ∈ Icc (0 : ℝ) 1 := ⟨ha.le.trans hu.1, hu.2.trans hb⟩
    have hDupos : 0 < ν.pgfDefect u :=
      ν.pgfDefect_pos hcrit h1 ⟨ha.trans_le hu.1, hmem_u.2⟩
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
  · rw [hlen, mul_inv_cancel₀ hDbpos.ne'] at hlow_int; exact hlow_int
  · rw [hlen] at hup_int
    rw [div_eq_mul_inv]
    exact hup_int
/-- Slack's classical survival estimate: for a defect regularly varying with index `α`,
`j * D (s j) / s j → 1 / (α - 1)`. See R. S. Slack, *A branching process with mean one and
possibly infinite variance*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 9 (1968), 139–145. -/
theorem pgfDefect_iterate_asymptotic {ν : Measure ℕ} [IsProbabilityMeasure ν] {α : ℝ}
  (hα : 1 < α) (hcrit : ν.offspringMean = 1) (h1 : ν {1} ≠ 1) (hDvar : ∀ c : ℝ, 0 < c → Tendsto (fun
  u : ℝ => ν.pgfDefect (c * u) / ν.pgfDefect u) (𝓝[>] (0 : ℝ)) (𝓝 (c ^ α)))
  (hDratio : Tendsto (fun j : ℕ => ν.pgfDefect (1 - (pgf id ν)^[j + 1] 0) /
    ν.pgfDefect (1 - (pgf id ν)^[j] 0)) atTop (𝓝 1)) :
    Tendsto (fun j : ℕ => (j : ℝ) * ν.pgfDefect (1 - (pgf id ν)^[j] 0) /
      (1 - (pgf id ν)^[j] 0)) atTop (𝓝 (1 / (α - 1))) := by
  classical
  let s : ℕ → ℝ := fun j => 1 - (pgf id ν)^[j] 0
  have hcrit0 : ν.offspringMean ≠ 0 := by simp [hcrit]
  have hs_pos (j : ℕ) : 0 < s j := by
    dsimp only [s, pgfIterateSurvival]; exact one_sub_iterate_pgf_zero_pos hcrit0 j
  have hs_le_one (j : ℕ) : s j ≤ 1 := by
    simpa only [s, pgfIterateSurvival] using pgfIterateSurvival_le_one hcrit0 j
  have hrec (j : ℕ) : s (j + 1) = s j - ν.pgfDefect (s j) := by
    simpa only [s, pgfIterateSurvival] using one_sub_iterate_pgf_zero_succ ν j
  have hs_next_lt (j : ℕ) : s (j + 1) < s j := by
    have hDpos := ν.pgfDefect_pos hcrit.le h1 ⟨hs_pos j, hs_le_one j⟩
    rw [hrec j]; linarith
  have hs_tendsto0 : Tendsto s atTop (𝓝 0) := by
    have h := pgfIterateSurvival_tendsto_zero hcrit h1
    change Tendsto (fun j => 1 - (pgf id ν)^[j] 0) atTop (𝓝 0) at h
    simpa only [s] using h
  have hs_nhds : Tendsto s atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hs_tendsto0, Eventually.of_forall hs_pos⟩
  let F : ℝ → ℝ := fun r => ∫ u in r..(1 : ℝ), (ν.pgfDefect u)⁻¹
  -- Stage 1: the integral `F` is asymptotically `s j / D (s j)`.
  have hFk : Tendsto (fun j : ℕ => F (s j) * ((α - 1) * ν.pgfDefect (s j) / s j)) atTop (𝓝 1) :=
    (pgfDefect_integral_tendsto hα hcrit h1 hDvar).comp hs_nhds
  have hinc_bound (j : ℕ) : 1 ≤ F (s (j + 1)) - F (s j) ∧ F (s (j + 1)) - F (s j) ≤ ν.pgfDefect (s
    j) / ν.pgfDefect (s (j + 1)) := by
    have hlt := hs_next_lt j
    have hii1 := intervalIntegrable_inv_pgfDefect hcrit.le h1 (hs_pos (j + 1))
      (hs_le_one j) hlt.le
    have hii2 := intervalIntegrable_inv_pgfDefect hcrit.le h1 (hs_pos j)
      (le_refl (1 : ℝ)) (hs_le_one j)
    have hsplit : F (s (j + 1)) - F (s j) = ∫ u in s (j + 1)..s j, (ν.pgfDefect u)⁻¹ := by
      dsimp only [F]; have hadd := intervalIntegral.integral_add_adjacent_intervals hii1
        hii2; linarith
    have hlen : s j - s (j + 1) = ν.pgfDefect (s j) := by
      have h := hrec j
      linarith
    have hb := intervalIntegral_inv_pgfDefect_bounds hcrit.le h1 (hs_pos (j + 1))
      (hs_le_one j) hlt hlen
    rw [hsplit]
    exact hb
  have hratio_a : Tendsto (fun j : ℕ => ν.pgfDefect (s (j + 1)) / ν.pgfDefect (s j)) atTop (𝓝 1) :=
    by
    have h := hDratio
    simpa only [s] using h
  -- The increment of `F` over one iterate is comparable to `1` (Cesàro step).
  let a : ℕ → ℝ := fun j => F (s (j + 1)) - F (s j)
  have ha_tendsto : Tendsto a atTop (𝓝 1) := by
    have hinv : Tendsto (fun j : ℕ => ν.pgfDefect (s j) / ν.pgfDefect (s (j + 1))) atTop (𝓝 1) := by
      have h := hratio_a.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
      rw [inv_one] at h; refine h.congr fun j => ?_; rw [inv_div]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (1 : ℝ)))
      hinv (Eventually.of_forall fun j => (hinc_bound j).1)
      (Eventually.of_forall fun j => (hinc_bound j).2)
  have hces : Tendsto (fun k : ℕ => (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, a j) atTop (𝓝 1) :=
    ha_tendsto.cesaro
  have hsum (k : ℕ) : ∑ j ∈ Finset.range k, a j = F (s k) := by
    have h := Finset.sum_range_sub (fun j => F (s j)) k
    have hs0 : s 0 = 1 := by simp [s]
    have hF1 : F 1 = 0 := by simp [F]
    dsimp only [a]; rw [h, hs0, hF1, sub_zero]
  -- Inversion of the asymptotic integral identifies Slack's limit.
  have hFoverk : Tendsto (fun k : ℕ => F (s k) / (k : ℝ)) atTop (𝓝 1) := by
    refine hces.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hk)
    rw [← hsum k]; field_simp [hkR]
  have hquot := hFk.div hFoverk one_ne_zero
  have hquot1 : Tendsto (fun k : ℕ => (F (s k) * ((α - 1) * ν.pgfDefect (s k) / s k)) / (F (s k) /
    (k : ℝ))) atTop (𝓝 1) := by
    have h := hquot
    rw [div_one] at h
    exact h.congr fun k => by simp only [Pi.div_apply]
  have hkD_aux : Tendsto (fun k : ℕ => (k : ℝ) * (α - 1) * ν.pgfDefect (s k) / s k) atTop (𝓝 1) :=
    by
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
private theorem tendsto_norming_and_ratio_and_natCast_div {ν : Measure ℕ} [IsProbabilityMeasure ν]
  {α : ℝ} {B : ℕ → ℝ} (hα : α ∈ Ioo 1 2) (hB : ∀ᶠ n : ℕ in atTop, 0 < B n)
  (hconv : ∀ F : ℝ →ᵇ ℝ, Tendsto (fun n : ℕ ↦ ∫ x, F ((∑ i ∈
  Finset.range n, ((x i : ℝ) - 1)) / B n) ∂(Measure.infinitePi fun _ : ℕ ↦ ν)) atTop (𝓝 (∫ y, F y
  ∂(stableMeasure α 1 (stableScale α) (stableLocation α))))) :
  Tendsto B atTop atTop ∧ Tendsto (fun n : ℕ => B (n + 1) / B n) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => (n : ℝ) / B n) atTop atTop := by
  classical
  let P : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ => ν
  let X : ℕ → (ℕ → ℕ) → ℝ := fun i ω => (ω i : ℝ) - 1
  let Q := stableMeasure α 1 (stableScale α) (stableLocation α)
  have hQprob : IsProbabilityMeasure Q :=
    isProbabilityMeasure_spectrallyPositiveStableMeasure hα
  let : IsProbabilityMeasure Q := hQprob
  have hQprob_stable : IsProbabilityMeasure
      (stableMeasure α 1 (stableScale α) (stableLocation α)) := hQprob
  have hndegQ : ¬ IsDegenerate Q := by
    simpa only [Q] using not_isDegenerate_spectrallyPositiveStableMeasure hα
  have hhiid := isIndependentIdenticallyDistributed_centered_infinitePi (ν := ν)
  have hindep : iIndepFun X P := by simpa only [P, X] using hhiid.iIndepFun
  have hident : ∀ i, IdentDistrib (X i) (X 0) P P := fun i => by
    simpa only [P, X] using hhiid.identDistrib i 0
  have hconvQ := tendstoInDistribution_sum_centered_infinitePi (ν := ν) (Q := Q)
    (by simpa only [Q] using hconv)
  have hconvQ' : TendstoInDistribution (fun n ω => (∑ i ∈ Finset.range n, X i ω) / B n)
      atTop id (fun _ : ℕ => P) Q := by
    simpa only [P, X, Q] using hconvQ
  have hstableQ : IsStableLawWithIndex α Q := by
    simpa only [Q] using isStableLawWithIndex_spectrallyPositiveStableMeasure hα
  obtain ⟨hBtop, hX0int, _⟩ :=
    ProbabilityTheory.iIndepFun.tendsto_norming_and_integrable_mean_of_tendsto_stableMeasure
      hindep hident hα hB (by simpa only [P, X, Q] using hconvQ')
  have hconvQ0 : TendstoInDistribution (fun n ω => (∑ i ∈ Finset.range n, X i ω - (0 : ℝ)) / B n)
    atTop id (fun _ : ℕ => P) Q := by
    simpa only [sub_zero] using hconvQ'
  -- Stage 2: ratios of the norming constants and the consecutive ratio.
  have hBratio_prop : ∀ {m n : ℕ → ℕ}, Tendsto n atTop atTop → Tendsto (fun j : ℕ => (m j : ℝ) / (n
    j)) atTop (𝓝 1) → Tendsto (fun j : ℕ => B (m j) / B (n j)) atTop (𝓝 1) := by
    intro m n hn hmn; have h := hindep.tendsto_norming_div (a := B) (ν := Q)
      (b := fun _ : ℕ => (0 : ℝ)) hident hB hstableQ
      hconvQ0 hn hmn
    simpa using h
  have hBconsecutive : Tendsto (fun n : ℕ => B (n + 1) / B n) atTop (𝓝 1) := by
    have hratio : Tendsto (fun j : ℕ => ((j + 1 : ℕ) : ℝ) / (j : ℝ)) atTop (𝓝 1) := by
      have hlim : Tendsto (fun n : ℕ => (1 : ℝ) + ((1 : ℕ) : ℝ) / n) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := ((1 : ℕ) : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      refine hlim.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hn)
      push_cast
      field_simp [hnR]
    have h := hBratio_prop (m := fun n : ℕ => n + 1) (n := fun n : ℕ => n) tendsto_id hratio
    simpa only [Function.comp_apply] using h
  -- Stage 3: the norming is negligible against `n`, hence `n / B n → ∞`.
  have hBdivn : Tendsto (fun n : ℕ => B n / n) atTop (𝓝 0) := by
    exact Pairwise.tendsto_norming_div_natCast_of_integrable
      (X := X) (P := P) (a := B) (b := fun _ : ℕ => (0 : ℝ)) (ν := Q)
      (fun _ _ hij => hindep.indepFun hij) hident hX0int hndegQ hconvQ0
  have hBdivn_pos : Tendsto (fun n : ℕ => B n / n) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hBdivn, ?_⟩
    filter_upwards [eventually_gt_atTop 0, hB] with n hn hBn
    exact div_pos hBn (by exact_mod_cast hn)
  have hndivB : Tendsto (fun n : ℕ => (n : ℝ) / B n) atTop atTop := by
    have h := hBdivn_pos.inv_tendsto_nhdsGT_zero
    refine h.congr' (Eventually.of_forall fun n => ?_)
    simp only [Pi.inv_apply, inv_div]
  exact ⟨hBtop, hBconsecutive, hndivB⟩
/-- The auxiliary regularly varying function `V t = D ((max 1 t)⁻¹) / (max 1 t)⁻¹`. -/
private noncomputable def pgfDefectV (ν : Measure ℕ) (t : ℝ) : ℝ :=
  ν.pgfDefect ((max 1 t)⁻¹) / (max 1 t)⁻¹
private theorem pgfDefectV_eq_of_one_le {ν : Measure ℕ} {t : ℝ} (ht : 1 ≤ t) :
    pgfDefectV ν t = t * ν.pgfDefect t⁻¹ := by
  unfold pgfDefectV
  rw [max_eq_right ht, div_inv_eq_mul, mul_comm]
private theorem pgfDefectV_antitone {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hcrit : ν.offspringMean ≤ 1) : Antitone (pgfDefectV ν) := by
  intro a b hab
  have hmax : max 1 a ≤ max 1 b := max_le_max le_rfl hab
  have hmem_a : (max 1 a)⁻¹ ∈ Icc (0 : ℝ) 1 :=
    ⟨inv_nonneg.mpr (le_trans zero_le_one (le_max_left _ _)),
      inv_le_one_of_one_le₀ (le_max_left _ _)⟩
  have hmem_b : (max 1 b)⁻¹ ∈ Icc (0 : ℝ) 1 :=
    ⟨inv_nonneg.mpr (le_trans zero_le_one (le_max_left _ _)),
      inv_le_one_of_one_le₀ (le_max_left _ _)⟩
  have hinv_le : (max 1 b)⁻¹ ≤ (max 1 a)⁻¹ :=
    inv_anti₀ (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmax
  have h := MeasureTheory.Measure.monotoneOn_pgfDefect_div ν hcrit hmem_b hmem_a hinv_le
  simpa only [pgfDefectV] using h
private theorem pgfDefectV_regularlyVarying {ν : Measure ℕ} [IsProbabilityMeasure ν] {α : ℝ}
    (hcrit : ν.offspringMean = 1) (h1 : ν {1} ≠ 1)
    (hDvar : ∀ c : ℝ, 0 < c → Tendsto (fun u : ℝ => ν.pgfDefect (c * u) / ν.pgfDefect u)
      (𝓝[>] (0 : ℝ)) (𝓝 (c ^ α))) :
    IsRegularlyVarying (1 - α) (pgfDefectV ν) := by
  have hUvar : IsRegularlyVarying (α - 2) (pgfDefectU ν) :=
    pgfDefectU_regularlyVarying hcrit h1 hDvar
  have hVeq : pgfDefectV ν =ᶠ[atTop] (fun t : ℝ => (t * pgfDefectU ν t)⁻¹) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have hDpos : 0 < ν.pgfDefect t⁻¹ :=
      ν.pgfDefect_pos hcrit.le h1 ⟨inv_pos.mpr htpos, inv_le_one_of_one_le₀ ht⟩
    unfold pgfDefectV
    rw [max_eq_right ht, pgfDefectU_of_one_le ν ht]
    field_simp [htpos.ne', hDpos.ne']
  have hmul : IsRegularlyVarying (1 + (α - 2)) (fun t : ℝ => t * pgfDefectU ν t) := by
    simpa only [Real.rpow_one] using (isRegularlyVarying_rpow (1 : ℝ)).mul hUvar
  have hinv : IsRegularlyVarying (-(1 + (α - 2))) (fun t : ℝ => (t * pgfDefectU ν t)⁻¹) :=
    hmul.inv
  have hidx : -(1 + (α - 2)) = 1 - α := by ring
  simpa only [hidx] using hinv.congr hVeq.symm
private theorem tendsto_mul_pgfIterateSurvival {ν : Measure ℕ} [IsProbabilityMeasure ν]
  {α : ℝ} {B : ℕ → ℝ} {δ : ℝ} {k : ℕ → ℕ} (hα : 1 < α) (hcrit : ν.offspringMean = 1)
  (h1 : ν {1} ≠ 1) (hBtop : Tendsto B atTop atTop) (hδ : 0 < δ)
  (hDlim : ∀ y : ℝ, 0 < y → Tendsto (fun n : ℕ => (n : ℝ) * ν.pgfDefect (y / B n)) atTop
    (𝓝 (y ^ α)))
  (hDvar : ∀ c : ℝ, 0 < c → Tendsto (fun u : ℝ => ν.pgfDefect (c * u) / ν.pgfDefect u)
    (𝓝[>] (0 : ℝ)) (𝓝 (c ^ α)))
  (hiter_k : Tendsto (fun n : ℕ => (k n : ℝ) * ν.pgfDefect (pgfIterateSurvival ν (k n)) /
    pgfIterateSurvival ν (k n)) atTop (𝓝 (1 / (α - 1))))
  (hk_tendsto : Tendsto k atTop atTop) (hk : Tendsto (fun n : ℕ => (k n : ℝ) * B n / n) atTop (𝓝 δ))
  : Tendsto (fun n : ℕ => B n * pgfIterateSurvival ν (k n)) atTop
      (𝓝 (((α - 1) * δ) ^ (-1 / (α - 1)))) := by
  have hB : ∀ᶠ n : ℕ in atTop, 0 < B n := hBtop.eventually_gt_atTop 0
  let s : ℕ → ℝ := pgfIterateSurvival ν
  have hcrit0 : ν.offspringMean ≠ 0 := by simp [hcrit]
  have hs_pos (j : ℕ) : 0 < s j := by
    dsimp only [s, pgfIterateSurvival]; exact one_sub_iterate_pgf_zero_pos hcrit0 j
  have hs_le_one (j : ℕ) : s j ≤ 1 := pgfIterateSurvival_le_one hcrit0 j
  have hs_tendsto0 : Tendsto s atTop (𝓝 0) := by
    simpa only [s] using pgfIterateSurvival_tendsto_zero hcrit h1
  let t : ℕ → ℝ := fun n => B n * s (k n)
  have hnkB : Tendsto (fun n : ℕ => (n : ℝ) / ((k n : ℝ) * B n)) atTop (𝓝 δ⁻¹) := by
    have h := hk.inv₀ hδ.ne'
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0, hk_tendsto.eventually_gt_atTop 0, hB] with n hn hkn hBn
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hn)
    have hknR : (k n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hkn)
    have hBn' := hBn.ne'
    field_simp [hnR, hknR, hBn']
  have hRel : Tendsto (fun n : ℕ => (n : ℝ) * ν.pgfDefect (s (k n)) / t n) atTop (𝓝 (1 / ((α - 1) *
    δ))) := by
    have hprod := hiter_k.mul hnkB
    have hlimval : (1 / (α - 1)) * δ⁻¹ = 1 / ((α - 1) * δ) := by
      have hαne : (α - 1) ≠ 0 := by linarith
      field_simp [hαne, hδ.ne']
    rw [hlimval] at hprod; refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop 0, hk_tendsto.eventually_gt_atTop 0, hB] with n hn hkn hBn
    have hknR : (k n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hkn)
    have hsk := (hs_pos (k n)).ne'
    have hBn' := hBn.ne'
    dsimp only [t, s]; field_simp [hknR, hsk, hBn']
  let L : ℝ := ((α - 1) * δ) ^ (-1 / (α - 1))
  have hαmpos : 0 < α - 1 := by linarith [hα]
  have hApos : 0 < (α - 1) * δ := mul_pos hαmpos hδ
  have hαmne : α - 1 ≠ 0 := hαmpos.ne'
  have hVanti : Antitone (pgfDefectV ν) := pgfDefectV_antitone hcrit.le
  have hVvar : IsRegularlyVarying (1 - α) (pgfDefectV ν) :=
    pgfDefectV_regularlyVarying hcrit h1 hDvar
  -- Ratio of the regularly varying scale function at the two scales.
  -- Stage 2: compare the regularly varying scale function at `B n` and `1 / s (k n)`.
  have hVratio : Tendsto (fun n : ℕ => pgfDefectV ν (B n) / pgfDefectV ν ((s (k n))⁻¹)) atTop
      (𝓝 ((α - 1) * δ)) := by
    have hD1 : Tendsto (fun n : ℕ => (n : ℝ) * ν.pgfDefect (1 / B n)) atTop (𝓝 1) := by
      simpa using hDlim 1 one_pos
    have hB1 : ∀ᶠ n : ℕ in atTop, 1 ≤ B n := hBtop.eventually (eventually_ge_atTop 1)
    have hsn1 : ∀ᶠ n : ℕ in atTop, 1 ≤ (s (k n))⁻¹ := by
      filter_upwards with n
      exact (one_le_inv₀ (hs_pos (k n))).2 (hs_le_one (k n))
    have hEq_event : ∀ᶠ n : ℕ in atTop,
        ((n : ℝ) * ν.pgfDefect (1 / B n)) / ((n : ℝ) * ν.pgfDefect (s (k n)) / t n) =
          pgfDefectV ν (B n) / pgfDefectV ν ((s (k n))⁻¹) := by
      filter_upwards [hB1, hsn1, eventually_gt_atTop (0 : ℕ)] with n hBn1 hsn1 hn
      have hBnpos : 0 < B n := lt_of_lt_of_le zero_lt_one hBn1
      have hsnpos : 0 < s (k n) := hs_pos (k n)
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hn)
      have hV1 : pgfDefectV ν (B n) = B n * ν.pgfDefect (1 / B n) := by
        rw [pgfDefectV_eq_of_one_le hBn1, one_div]
      have hV2 : pgfDefectV ν ((s (k n))⁻¹) = ν.pgfDefect (s (k n)) / s (k n) := by
        rw [pgfDefectV_eq_of_one_le hsn1, inv_inv, div_eq_mul_inv, mul_comm]
      have hDspos : ν.pgfDefect (s (k n)) ≠ 0 :=
        (ν.pgfDefect_pos hcrit.le h1 ⟨hsnpos, hs_le_one (k n)⟩).ne'
      rw [hV1, hV2]
      dsimp only [t]
      field_simp [hBnpos.ne', hsnpos.ne', hnR, hDspos]
    have hlim := hD1.div hRel (one_div_ne_zero hApos.ne')
    have hlimval : 1 / (1 / ((α - 1) * δ)) = (α - 1) * δ := by
      field_simp [hApos.ne']
    rw [hlimval] at hlim
    exact hlim.congr' hEq_event
  have ha_top : Tendsto (fun n : ℕ => (s (k n))⁻¹) atTop atTop := by
    have hscomp : Tendsto (fun n : ℕ => s (k n)) atTop (𝓝 0) :=
      hs_tendsto0.comp hk_tendsto
    have hpos : ∀ᶠ n : ℕ in atTop, 0 < s (k n) := Eventually.of_forall fun n => hs_pos (k n)
    exact (tendsto_nhdsWithin_iff.2 ⟨hscomp, hpos⟩).inv_tendsto_nhdsGT_zero
  have hρneg : 1 - α < 0 := by linarith
  have hLpow : ((α - 1) * δ) ^ (1 - α)⁻¹ = L := by
    dsimp only [L]
    congr 1
    rw [show 1 - α = -(α - 1) by ring, inv_neg]
    field_simp [hαmne]
  have ht_inv : Tendsto (fun n : ℕ => B n / (s (k n))⁻¹) atTop (𝓝 L) := by
    have h := hVvar.tendsto_div_of_tendsto_comp_div hVanti hρneg hApos ha_top hVratio
    rwa [hLpow] at h
  have ht_tendsto : Tendsto t atTop (𝓝 L) := by
    refine ht_inv.congr' ?_
    filter_upwards with n
    dsimp only [t]
    rw [div_inv_eq_mul]
  simpa only [L, t, s, pgfIterateSurvival] using ht_tendsto
/-- **Extinction at the stable scale.** Let `ν` be an offspring law whose Łukasiewicz walk has the
spectrally positive `α`-stable limit `S₀(α, 1, s_α, m_α)` with `1 < α < 2` along the positive
norming `B` (its convergence forces `ν` to be critical), and let `f` be its offspring generating
function. If `k n * B n / n → δ > 0`, then
`B n * (1 - f^[k n] 0) → ((α - 1) δ) ^ (-1 / (α - 1))`. -/
theorem tendsto_mul_one_sub_pgf_iterate {ν : Measure ℕ} [IsProbabilityMeasure ν] {α : ℝ} {B : ℕ → ℝ}
  (hα : α ∈ Ioo 1 2) (hB : ∀ᶠ n : ℕ in atTop, 0 < B n)
  (hconv : ∀ F : ℝ →ᵇ ℝ, Tendsto (fun n : ℕ ↦
    ∫ x, F ((∑ i ∈ Finset.range n, ((x i : ℝ) - 1)) / B n) ∂(Measure.infinitePi
  fun _ : ℕ ↦ ν)) atTop (𝓝 (∫ y, F y ∂(stableMeasure α 1 (stableScale α) (stableLocation α))))) {δ :
  ℝ} (hδ : 0 < δ) {k : ℕ → ℕ} (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) * B n / n) atTop (𝓝 δ)) : Tendsto
  (fun n : ℕ ↦ B n * (1 - (pgf id ν)^[k n] 0)) atTop (𝓝 (((α - 1) * δ) ^ (-1 / (α - 1)))) := by
  classical
  -- Stage 1: derive criticality and the stable-limit consequences.
  have hcrit : ν.offspringMean = 1 := offspringMean_eq_one_of_tendsto_stableMeasure hα hB hconv
  have hQprob : IsProbabilityMeasure
      (stableMeasure α 1 (stableScale α) (stableLocation α)) :=
    isProbabilityMeasure_spectrallyPositiveStableMeasure hα
  have hndegQ : ¬ IsDegenerate
      (stableMeasure α 1 (stableScale α) (stableLocation α)) :=
    not_isDegenerate_spectrallyPositiveStableMeasure hα
  obtain ⟨hBtop, hBratio_prop, hndivB⟩ := tendsto_norming_and_ratio_and_natCast_div hα hB hconv
  have h1 : ν {1} ≠ 1 :=
    measure_singleton_one_ne_one_of_tendstoInDistribution (Q :=
      stableMeasure α 1 (stableScale α) (stableLocation α)) hndegQ hconv
  have hDlim : ∀ y : ℝ, 0 < y → Tendsto (fun n : ℕ => (n : ℝ) * ν.pgfDefect (y / B n)) atTop (𝓝 (y ^
    α)) :=
    fun y hy => tendsto_natCast_mul_pgfDefect_div hα hB hconv hy
  have hDvar : ∀ c : ℝ, 0 < c → Tendsto (fun u : ℝ => ν.pgfDefect (c * u) / ν.pgfDefect u) (𝓝[>] (0
    : ℝ)) (𝓝 (c ^ α)) :=
    fun c hc => pgfDefect_tendsto_div_zero hcrit hBtop hBratio_prop hDlim hc
  -- Stage 2: the survival iterates decrease to zero and their defect is asymptotically known.
  let s : ℕ → ℝ := fun j => 1 - (pgf id ν)^[j] 0
  have hcrit0 : ν.offspringMean ≠ 0 := by simp [hcrit]
  have hs_pos (j : ℕ) : 0 < s j := by
    dsimp only [s]; exact one_sub_iterate_pgf_zero_pos hcrit0 j
  have hs_tendsto0 : Tendsto s atTop (𝓝 0) := by
    have h := pgfIterateSurvival_tendsto_zero hcrit h1
    change Tendsto (fun j => 1 - (pgf id ν)^[j] 0) atTop (𝓝 0) at h
    simpa only [s] using h
  have hs_ratio : Tendsto (fun j : ℕ => s (j + 1) / s j) atTop (𝓝 1) := by
    simpa [s, pgfIterateSurvival, hcrit] using
      tendsto_one_sub_iterate_pgf_zero_succ_div hcrit.le
  have hDratio : Tendsto (fun j : ℕ => ν.pgfDefect (1 - (pgf id ν)^[j + 1] 0) /
      ν.pgfDefect (1 - (pgf id ν)^[j] 0)) atTop (𝓝 1) := by
    have h := pgfDefect_ratio_tendsto_of_ratio hcrit hBtop hBratio_prop hDlim hs_pos hs_tendsto0
      (v := fun j => s (j + 1)) hs_ratio one_pos
    simpa only [Real.one_rpow, s] using h
  have hiter := pgfDefect_iterate_asymptotic hα.1 hcrit h1 hDvar hDratio
  have hiter_s : Tendsto (fun j : ℕ => (j : ℝ) * ν.pgfDefect (s j) / s j) atTop (𝓝 (1 / (α - 1))) :=
    by
    simpa only [s] using hiter
  have hk_tendsto : Tendsto k atTop atTop := by
    have hprod_k := hndivB.atTop_mul_pos hδ hk
    have hk_real : Tendsto (fun n : ℕ => (k n : ℝ)) atTop atTop := by
      refine hprod_k.congr' ?_
      filter_upwards [eventually_gt_atTop 0, hB] with n hn hBn
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hn)
      have hBn' := hBn.ne'
      field_simp [hnR, hBn']
    exact (tendsto_natCast_atTop_iff (R := ℝ)).1 hk_real
  have hiter_k : Tendsto (fun n : ℕ => (k n : ℝ) * ν.pgfDefect (s (k n)) / s (k n)) atTop (𝓝 (1 / (α
    - 1))) :=
    hiter_s.comp hk_tendsto
  -- Stage 5: transfer the iterate asymptotic to the moving index `k n` and rescale.
  have hiter_k' : Tendsto (fun n : ℕ => (k n : ℝ) * ν.pgfDefect (pgfIterateSurvival ν (k n)) /
    pgfIterateSurvival ν (k n)) atTop (𝓝 (1 / (α - 1))) := by
    simpa only [s, pgfIterateSurvival] using hiter_k
  have ht := tendsto_mul_pgfIterateSurvival hα.1 hcrit h1 hBtop hδ hDlim hDvar hiter_k'
    hk_tendsto hk
  simpa only [pgfIterateSurvival] using ht
end TauCeti.Probability
