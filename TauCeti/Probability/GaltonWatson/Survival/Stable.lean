/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Probability.GaltonWatson.Survival.ExtinctionDefect
/-!
# Extinction at the stable scale
Let `ν` be a critical offspring law on `ℕ` whose Łukasiewicz walk has a spectrally positive
`α`-stable limit `Q` with `1 < α < 2` along a positive norming `B`, and let `s k = 1 - f^[k] 0`
be the probability that a Bienaymé–Galton–Watson tree of law `ν` reaches generation `k`, where
`f` is the offspring generating function. This file proves that at the time scale `k n ∼ δ n / B n`,
`B n * s (k n)` tends to `((α - 1) δ) ^ (-1 / (α - 1))`.
The proof follows the route in Duquesne and Le Gall, Theorem 2.3.2, in the generating-function
form: the defect `D u = f (1 - u) - (1 - u)` satisfies `n D (y / B n) → y ^ α`, is compared with
`∫ du / D u`, and the recurrence `s k - s (k + 1) = D (s k)` identifies the scale of the iterates.
## Main result
* `TauCeti.Probability.tendsto_mul_one_sub_pgf_iterate`: if `k n * B n / n → δ > 0`, then
  `B n * (1 - f^[k n] 0) → ((α - 1) δ) ^ (-1 / (α - 1))`.
## References
* T. Duquesne and J.-F. Le Gall, *Random trees, Lévy processes and spatial branching processes*,
  Astérisque 281, Société Mathématique de France, 2002, Theorem 2.3.2, p. 53.
* I. Kortchemski, *A simple proof of Duquesne's theorem on contour processes of conditioned
  Galton–Watson trees*, Séminaire de Probabilités XLV (2013), pp. 537–558.
-/
public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology BoundedContinuousFunction
namespace TauCeti.Probability
private theorem exists_minimal_norming_scale {B : ℕ → ℝ} (hB : ∀ n : ℕ, 0 < B n) (hBtop : Tendsto B
  atTop atTop) (hBratio : ∀ {m n : ℕ → ℕ}, Tendsto n atTop atTop → Tendsto (fun j : ℕ => (m j : ℝ) /
  (n j)) atTop (𝓝 1) → Tendsto (fun j : ℕ => B (m j) / B (n j)) atTop (𝓝 1)) {u : ℕ → ℝ} (hu_pos : ∀
  j : ℕ, 0 < u j) (hu_tendsto0 : Tendsto u atTop (𝓝 0)) : ∃ nidx : ℕ → ℕ, Tendsto nidx atTop atTop ∧
  (∀ j : ℕ, 1 ≤ B (nidx j) * u j) ∧ Tendsto (fun j : ℕ => B (nidx j) * u j) atTop (𝓝 1) := by
  classical
  have hexists : ∀ j : ℕ, ∃ n : ℕ, 1 ≤ B n * u j := by
    intro j; obtain ⟨n, hn⟩ := (hBtop.eventually (eventually_ge_atTop (1 / u j))).exists; refine ⟨n,
      ?_⟩; have hmul := mul_le_mul_of_nonneg_right hn (hu_pos j).le
    have h1 : (1 / u j) * u j = 1 := by field_simp [(hu_pos j).ne']
    linarith
  let nidx : ℕ → ℕ := fun j => Nat.find (hexists j)
  have hspec : ∀ j : ℕ, 1 ≤ B (nidx j) * u j := fun j => Nat.find_spec (hexists j)
  have hnidx_tendsto : Tendsto nidx atTop atTop := by
    rw [tendsto_atTop]; intro N
    by_cases hN : N = 0
    · subst hN
      exact Eventually.of_forall fun j => Nat.zero_le _
    · let M : ℝ := ∑ n ∈ Finset.range N, B n
      have hMpos : 0 < M := Finset.sum_pos (fun n _ => hB n)
        (Finset.nonempty_range_iff.mpr hN)
      have hsmall : ∀ᶠ j : ℕ in atTop, u j < 1 / M :=
        hu_tendsto0.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / M by positivity))
      filter_upwards [hsmall] with j hj
      by_contra hlt
      push Not at hlt
      have hmem : nidx j ∈ Finset.range N := Finset.mem_range.mpr hlt
      have hleM : B (nidx j) ≤ M := by
        simpa only [M] using Finset.single_le_sum (s := Finset.range N) (f := B)
          (fun n _ => (hB n).le) hmem
      have hle : B (nidx j) * u j ≤ M * u j :=
        mul_le_mul_of_nonneg_right hleM (hu_pos j).le
      have hlt1 : M * u j < 1 := by
        have := mul_lt_mul_of_pos_left hj hMpos
        have hM' : M * (1 / M) = 1 := by field_simp [hMpos.ne']
        linarith
      have hjs := hspec j
      linarith
  have hnidx_pred_tendsto : Tendsto (fun j : ℕ => nidx j - 1) atTop atTop :=
    (tendsto_sub_atTop_nat 1).comp hnidx_tendsto
  have hratio_idx : Tendsto (fun j : ℕ => (nidx j : ℝ) / ((nidx j - 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have hpred_div : Tendsto (fun j : ℕ => ((nidx j - 1 : ℕ) : ℝ) / (((nidx j - 1 : ℕ) : ℝ) + 1))
      atTop (𝓝 1) :=
      (tendsto_natCast_div_add_atTop (1 : ℝ)).comp hnidx_pred_tendsto
    have hinv : Tendsto (fun j : ℕ => (((nidx j - 1 : ℕ) : ℝ) / (((nidx j - 1 : ℕ) : ℝ) + 1))⁻¹)
      atTop (𝓝 1) := by
      simpa using hpred_div.inv₀ one_ne_zero
    refine hinv.congr' ?_
    filter_upwards [hnidx_tendsto.eventually_ge_atTop 1] with j hj
    have hcast : ((nidx j - 1 : ℕ) : ℝ) + 1 = (nidx j : ℝ) := by
      have hnat : nidx j - 1 + 1 = nidx j := Nat.sub_add_cancel hj
      exact_mod_cast hnat
    rw [hcast, inv_div]
  have hBratio_pred : Tendsto (fun j : ℕ => B (nidx j) / B (nidx j - 1)) atTop (𝓝 1) :=
    hBratio hnidx_pred_tendsto hratio_idx
  have hy_le : ∀ᶠ j : ℕ in atTop, B (nidx j) * u j ≤ B (nidx j) / B (nidx j - 1) := by
    filter_upwards [hnidx_tendsto.eventually_ge_atTop 1] with j hj
    have hlt : nidx j - 1 < nidx j := by omega
    have hnot := Nat.find_min (hexists j) hlt
    have hprod_lt : B (nidx j - 1) * u j < 1 := lt_of_not_ge hnot
    have hBprev : 0 < B (nidx j - 1) := hB _
    have hBcur : 0 < B (nidx j) := hB _
    have hu_lt : u j < (B (nidx j - 1))⁻¹ := by
      rw [inv_eq_one_div]; exact (lt_div_iff₀ hBprev).2 (by simpa [mul_comm] using hprod_lt)
    have hmul := mul_le_mul_of_nonneg_left hu_lt.le hBcur.le
    simpa only [div_eq_mul_inv] using hmul
  refine ⟨nidx, hnidx_tendsto, hspec, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (1 : ℝ)))
    hBratio_pred (Eventually.of_forall hspec) hy_le
private theorem tendsto_natCast_mul_pgfDefect_of_scale {ν : Measure ℕ} [IsProbabilityMeasure ν] {α :
  ℝ} {B : ℕ → ℝ} (hcrit : ν.offspringMean = 1) (hDlim : ∀ y : ℝ, 0 < y → Tendsto (fun n : ℕ => (n :
  ℝ) * pgfDefect ν (y / B n)) atTop (𝓝 (y ^ α))) (hBtop : Tendsto B atTop atTop) {u : ℕ → ℝ} {nidx :
  ℕ → ℕ} (hn : Tendsto nidx atTop atTop) (hu_pos : ∀ᶠ k in atTop, 0 < u k) (hu_le : ∀ᶠ k in atTop, u
  k ≤ 1) {c : ℝ} (hc : 0 < c) (hy : Tendsto (fun k => B (nidx k) * u k) atTop (𝓝 c)) : Tendsto (fun
  k => (nidx k : ℝ) * pgfDefect ν (u k)) atTop (𝓝 (c ^ α)) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  have hcont : ContinuousAt (fun z : ℝ => z ^ α) c :=
    Real.continuousAt_rpow_const c α (Or.inl hc.ne')
  have hcont_t : Tendsto (fun z : ℝ => z ^ α) (𝓝 c) (𝓝 (c ^ α)) := hcont.tendsto
  have hup_t : ∀ᶠ z : ℝ in 𝓝 c, z ^ α < c ^ α + ε :=
    (tendsto_order.1 hcont_t).2 (c ^ α + ε) (by linarith)
  have hlow_t : ∀ᶠ z : ℝ in 𝓝 c, c ^ α - ε < z ^ α :=
    (tendsto_order.1 hcont_t).1 (c ^ α - ε) (by linarith)
  obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.1 (hup_t.and hlow_t)
  let d : ℝ := min (δ / 2) (min (1 / 2) (c / 2))
  have hdpos : 0 < d := lt_min (half_pos hδpos) (lt_min (by norm_num) (half_pos hc))
  have hdδ : d < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδpos)
  have hdc : d < c := by
    have : d ≤ min (1 / 2) (c / 2) := min_le_right _ _
    have h2 : d ≤ c / 2 := this.trans (min_le_right _ _)
    linarith
  have hlow_pos : 0 < c - d := by linarith
  have hup_pos : 0 < c + d := by linarith
  have hδlow : c ^ α - ε < (c - d) ^ α := by
    have hmem : (c - d) ∈ Metric.ball c δ := by
      rw [Metric.mem_ball, Real.dist_eq]
      have habs : |(c - d) - c| = d := by
        rw [show (c - d) - c = -d by ring, abs_neg, abs_of_pos hdpos]
      rwa [habs]
    exact (hδ hmem).2
  have hδup : (c + d) ^ α < c ^ α + ε := by
    have hmem : (c + d) ∈ Metric.ball c δ := by
      rw [Metric.mem_ball, Real.dist_eq]
      have habs : |(c + d) - c| = d := by rw [show (c + d) - c = d by ring, abs_of_pos hdpos]
      rwa [habs]
    exact (hδ hmem).1
  have hy_near : ∀ᶠ k in atTop, |B (nidx k) * u k - c| < d := by
    filter_upwards [hy.eventually (Metric.ball_mem_nhds c hdpos)] with k hk; rwa [Real.dist_eq] at
      hk
  have hy_mem : ∀ᶠ k in atTop, c - d < B (nidx k) * u k ∧ B (nidx k) * u k < c + d := by
    filter_upwards [hy_near] with k hk; rw [abs_lt] at hk; constructor <;> linarith
  have hBlarge : ∀ᶠ k in atTop, max (c + d) 1 < B (nidx k) :=
    (hBtop.comp hn).eventually_gt_atTop (max (c + d) 1)
  have hBpos_ev : ∀ᶠ k in atTop, 0 < B (nidx k) :=
    (hBtop.comp hn).eventually_gt_atTop 0
  have hlow_lim : Tendsto (fun k : ℕ => (nidx k : ℝ) * pgfDefect ν ((c - d) / B (nidx k))) atTop (𝓝
    ((c - d) ^ α)) :=
    (hDlim (c - d) hlow_pos).comp hn
  have hup_lim : Tendsto (fun k : ℕ => (nidx k : ℝ) * pgfDefect ν ((c + d) / B (nidx k))) atTop (𝓝
    ((c + d) ^ α)) :=
    (hDlim (c + d) hup_pos).comp hn
  have hev : ∀ᶠ k in atTop, dist ((nidx k : ℝ) * pgfDefect ν (u k)) (c ^ α) < ε := by
    filter_upwards [hy_mem, hBlarge, hBpos_ev, hu_pos, hu_le, hlow_lim.eventually (Ioi_mem_nhds
      hδlow), hup_lim.eventually (Iio_mem_nhds hδup)] with k hk hBl hBpos hupos hule hlowv
      hupv; have hB_gt_cd : c + d < B (nidx k) := lt_of_le_of_lt (le_max_left _ _) hBl
    have harg_le_one : (c + d) / B (nidx k) ≤ 1 := by rw [div_le_one hBpos]; exact hB_gt_cd.le
    have harg0_le_one : 0 ≤ (c + d) / B (nidx k) := div_nonneg hup_pos.le hBpos.le
    have hargl0_le_one : 0 ≤ (c - d) / B (nidx k) := div_nonneg hlow_pos.le hBpos.le
    have hargl_le_one : (c - d) / B (nidx k) ≤ 1 :=
      (div_le_div_of_nonneg_right (by linarith) hBpos.le).trans harg_le_one
    have hu_eq : u k = (B (nidx k) * u k) / B (nidx k) := by field_simp [hBpos.ne']
    have hargl : (c - d) / B (nidx k) ≤ u k := by
      rw [hu_eq]; exact div_le_div_of_nonneg_right hk.1.le hBpos.le
    have hargu : u k ≤ (c + d) / B (nidx k) := by
      rw [hu_eq]; exact div_le_div_of_nonneg_right hk.2.le hBpos.le
    have hDmono := pgfDefect_monotoneOn ν hcrit
    have hlo_mono : pgfDefect ν ((c - d) / B (nidx k)) ≤ pgfDefect ν (u k) :=
      hDmono ⟨hargl0_le_one, hargl_le_one⟩ ⟨hupos.le, hule⟩ hargl
    have hup_mono : pgfDefect ν (u k) ≤ pgfDefect ν ((c + d) / B (nidx k)) :=
      hDmono ⟨hupos.le, hule⟩ ⟨harg0_le_one, harg_le_one⟩ hargu
    have hnnonneg : (0 : ℝ) ≤ (nidx k : ℝ) := Nat.cast_nonneg _
    have hlow_mul : (nidx k : ℝ) * pgfDefect ν ((c - d) / B (nidx k)) ≤ (nidx k : ℝ) * pgfDefect ν
      (u k) :=
      mul_le_mul_of_nonneg_left hlo_mono hnnonneg
    have hup_mul : (nidx k : ℝ) * pgfDefect ν (u k) ≤ (nidx k : ℝ) * pgfDefect ν ((c + d) / B (nidx
      k)) :=
      mul_le_mul_of_nonneg_left hup_mono hnnonneg
    rw [Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  exact eventually_atTop.1 hev
private theorem pgfDefect_tendsto_div_zero {ν : Measure ℕ} [IsProbabilityMeasure ν] {α : ℝ} {B : ℕ →
  ℝ} (_hα : α ∈ Ioo 1 2) (hcrit : ν.offspringMean = 1) (h1 : ν {1} ≠ 1) (hB : ∀ n : ℕ, 0 < B n)
  (hBtop : Tendsto B atTop atTop) (hBratio : ∀ {m n : ℕ → ℕ}, Tendsto n atTop atTop → Tendsto (fun j
  : ℕ => (m j : ℝ) / (n j)) atTop (𝓝 1) → Tendsto (fun j : ℕ => B (m j) / B (n j)) atTop (𝓝 1))
  (hDlim : ∀ y : ℝ, 0 < y → Tendsto (fun n : ℕ => (n : ℝ) * pgfDefect ν (y / B n)) atTop (𝓝 (y ^
  α))) {c : ℝ} (hc : 0 < c) : Tendsto (fun u : ℝ => pgfDefect ν (c * u) / pgfDefect ν u) (𝓝[>] (0 :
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
  obtain ⟨nidx, hnidx_tendsto, _hspec, hy_norm⟩ :=
    exists_minimal_norming_scale hB hBtop hBratio hu_pos hu_tendsto0
  have hu_pos_ev : ∀ᶠ j : ℕ in atTop, 0 < u j := Eventually.of_forall hu_pos
  have hu_le_ev : ∀ᶠ j : ℕ in atTop, u j ≤ 1 := by
    have ht_lt1 : ∀ᶠ j : ℕ in atTop, t j < 1 := ht0.eventually (Iio_mem_nhds one_pos)
    filter_upwards [ht_lt1] with j hj; unfold u; split_ifs with hpos
    · linarith
    · norm_num
  have hDu_norm : Tendsto (fun j : ℕ => (nidx j : ℝ) * pgfDefect ν (u j)) atTop (𝓝 (1 ^ α)) :=
    tendsto_natCast_mul_pgfDefect_of_scale hcrit hDlim hBtop hnidx_tendsto
      hu_pos_ev hu_le_ev one_pos hy_norm
  have hDu : Tendsto (fun j : ℕ => (nidx j : ℝ) * pgfDefect ν (u j)) atTop (𝓝 1) := by
    simpa using hDu_norm
  have hclu_tendsto0 : Tendsto (fun j : ℕ => c * u j) atTop (𝓝 0) := by
    simpa using hu_tendsto0.const_mul c
  have hclu_le : ∀ᶠ j : ℕ in atTop, c * u j ≤ 1 := by
    filter_upwards [hclu_tendsto0.eventually (Iio_mem_nhds one_pos)] with j hj; exact hj.le
  have hclu_pos : ∀ᶠ j : ℕ in atTop, 0 < c * u j :=
    hu_pos_ev.mono fun j hj => mul_pos hc hj
  have hycl : Tendsto (fun j : ℕ => B (nidx j) * (c * u j)) atTop (𝓝 c) := by
    have h := hy_norm.const_mul c
    rw [mul_one] at h; refine h.congr' ?_; filter_upwards with j; ring
  have hDclu : Tendsto (fun j : ℕ => (nidx j : ℝ) * pgfDefect ν (c * u j)) atTop (𝓝 (c ^ α)) :=
    tendsto_natCast_mul_pgfDefect_of_scale hcrit hDlim hBtop hnidx_tendsto
      hclu_pos hclu_le hc hycl
  have hratio_aux : Tendsto (fun j : ℕ => ((nidx j : ℝ) * pgfDefect ν (c * u j)) / ((nidx j : ℝ) *
    pgfDefect ν (u j))) atTop (𝓝 (c ^ α)) := by
    have h := hDclu.div hDu one_ne_zero
    rw [div_one] at h; refine h.congr fun j => ?_; rfl
  have hn_pos : ∀ᶠ j : ℕ in atTop, 0 < nidx j := hnidx_tendsto.eventually_gt_atTop 0
  refine hratio_aux.congr' ?_
  filter_upwards [ht_pos, hu_le_ev, hn_pos] with j htj hule hnj
  have huj_eq : u j = t j := by simp [u, htj]
  have htj_le : t j ≤ 1 := by
    have h := hule
    rw [huj_eq] at h; exact h
  have hDpos : 0 < pgfDefect ν (t j) :=
    pgfDefect_pos ν hcrit h1 ⟨htj, htj_le⟩
  have hnz : (nidx j : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hnj)
  simp only [Function.comp_apply]; rw [huj_eq]; field_simp [hnz, hDpos.ne']
private theorem pgfDefect_div_monotoneOn {ν : Measure ℕ} [IsProbabilityMeasure ν] (hcrit :
  ν.offspringMean = 1) : MonotoneOn (fun u : ℝ => pgfDefect ν u / u) (Icc (0 : ℝ) 1) := by
  intro u hu v hv huv
  by_cases hu0 : u = 0
  · subst hu0
    have hDv : 0 ≤ pgfDefect ν v := by
      have h0 := pgfDefect_monotoneOn ν hcrit
        (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num) hv huv
      simpa only [pgfDefect_zero] using h0
    simp only [pgfDefect_zero, zero_div]; exact div_nonneg hDv hv.1
  · have hv0 : v ≠ 0 := by
      rintro rfl
      exact hu0 (le_antisymm huv hu.1)
    have hsec := (pgfDefect_convexOn ν).secant_mono
      (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num) hu hv hu0 hv0 huv
    simpa only [pgfDefect_zero, sub_zero] using hsec
private noncomputable def pgfIterateSurvival (ν : Measure ℕ) (j : ℕ) : ℝ :=
  1 - (pgf id ν)^[j] 0
private theorem intervalIntegrable_inv_pgfDefect {ν : Measure ℕ} [IsProbabilityMeasure ν] (hcrit :
  ν.offspringMean = 1) (h1 : ν {1} ≠ 1) {a b : ℝ} (ha : 0 < a) (hb : b ≤ 1) (hab : a ≤ b) :
  IntervalIntegrable (fun u : ℝ => (pgfDefect ν u)⁻¹) volume a b := by
  have hcontD : ContinuousOn (pgfDefect ν) (Icc a b) := by
    refine (pgfDefect_continuousOn ν).mono ?_
    intro u hu; exact ⟨le_trans ha.le hu.1, le_trans hu.2 hb⟩
  have hcontInv : ContinuousOn (fun u : ℝ => (pgfDefect ν u)⁻¹) (Icc a b) :=
    hcontD.inv₀ fun u hu =>
      (pgfDefect_pos ν hcrit h1 ⟨ha.trans_le hu.1, le_trans hu.2 hb⟩).ne'
  have hcontInv' : ContinuousOn (fun u : ℝ => (pgfDefect ν u)⁻¹) (uIcc a b) := by
    rwa [uIcc_of_le hab]
  exact hcontInv'.intervalIntegrable
private def pgfDefectExt (ν : Measure ℕ) (u : ℝ) : ℝ :=
  (Icc (0 : ℝ) 1).piecewise (pgfDefect ν) (fun _ => 0) u
private noncomputable def pgfDefectU (ν : Measure ℕ) (t : ℝ) : ℝ :=
  if 1 ≤ t then ((t ^ 2) * pgfDefectExt ν t⁻¹)⁻¹ else 1
private theorem pgfDefectU_regularlyVarying {ν : Measure ℕ} [IsProbabilityMeasure ν] {α : ℝ} (_hα :
  α ∈ Ioo 1 2) (hcrit : ν.offspringMean = 1) (h1 : ν {1} ≠ 1) (hDvar : ∀ c : ℝ, 0 < c → Tendsto (fun
  u : ℝ => pgfDefect ν (c * u) / pgfDefect ν u) (𝓝[>] (0 : ℝ)) (𝓝 (c ^ α))) : Measurable (pgfDefectU
  ν) ∧ IsRegularlyVarying (α - 2) (pgfDefectU ν) ∧ (∀ t : ℝ, 1 ≤ t → pgfDefectU ν t = ((t ^ 2) *
  pgfDefect ν t⁻¹)⁻¹) := by
  have hDmeas : Measurable (pgfDefectExt ν) := by
    unfold pgfDefectExt; exact (pgfDefect_continuousOn ν).measurable_piecewise continuousOn_const
      measurableSet_Icc
  have hbase_meas : Measurable (fun t : ℝ => ((t ^ 2) * pgfDefectExt ν t⁻¹)⁻¹) := by
    have hpow : Measurable (fun t : ℝ => t ^ 2) := measurable_id.pow_const 2
    have hmul : Measurable (fun t : ℝ => (t ^ 2) * pgfDefectExt ν t⁻¹) :=
      hpow.mul (hDmeas.comp measurable_inv)
    exact measurable_inv.comp hmul
  have hUmeas : Measurable (pgfDefectU ν) := by
    unfold pgfDefectU; exact Measurable.ite (show MeasurableSet {t : ℝ | 1 ≤ t} from
      measurableSet_Ici) hbase_meas measurable_const
  have hDext (t : ℝ) (ht : 1 ≤ t) : pgfDefectExt ν t⁻¹ = pgfDefect ν t⁻¹ := by
    have htpos : 0 < t := lt_of_lt_of_le one_pos ht
    have hinvpos : 0 < t⁻¹ := inv_pos.mpr htpos
    have hinvle : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
    simp [pgfDefectExt, Set.piecewise, Set.mem_Icc, hinvpos.le, hinvle]
  have hUform : ∀ t : ℝ, 1 ≤ t → pgfDefectU ν t = ((t ^ 2) * pgfDefect ν t⁻¹)⁻¹ := by
    intro t ht; unfold pgfDefectU; simp [ht, hDext t ht]
  have hUvar : IsRegularlyVarying (α - 2) (pgfDefectU ν) := by
    refine ⟨?_, ?_⟩
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have htpos : 0 < t := lt_of_lt_of_le one_pos ht
      have hinvpos : 0 < t⁻¹ := inv_pos.mpr htpos
      have hinvle : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
      have hDpos : 0 < pgfDefect ν t⁻¹ :=
        pgfDefect_pos ν hcrit h1 ⟨hinvpos, hinvle⟩
      rw [hUform t ht]; exact inv_pos.mpr (mul_pos (sq_pos_of_pos htpos) hDpos)
    · intro c hc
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
      have hvar_comp : Tendsto (fun t : ℝ => pgfDefect ν (c * (t * c)⁻¹) / pgfDefect ν ((t * c)⁻¹))
        atTop (𝓝 (c ^ α)) := by
        refine hvar_c.congr' ?_
        filter_upwards with t; rfl
      have hratio_eq : ∀ᶠ t : ℝ in atTop, pgfDefectU ν (t * c) / pgfDefectU ν t = (1 / c ^ 2) *
        (pgfDefect ν (c * (t * c)⁻¹) / pgfDefect ν ((t * c)⁻¹)) := by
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
        have hEq1 : pgfDefect ν (c * (t * c)⁻¹) = pgfDefect ν t⁻¹ := by
          congr 1
          field_simp [hc_ne, htpos.ne']
        have hDp1 : pgfDefect ν t⁻¹ ≠ 0 :=
          (pgfDefect_pos ν hcrit h1 ⟨inv_pos.mpr htpos, inv_le_one_of_one_le₀ ht1⟩).ne'
        have hDp2 : pgfDefect ν ((t * c)⁻¹) ≠ 0 :=
          (pgfDefect_pos ν hcrit h1 ⟨inv_pos.mpr htcpos, inv_le_one_of_one_le₀ htc⟩).ne'
        rw [hEq1]; field_simp [hc_ne, htcpos.ne', htpos.ne', hDp1, hDp2]
      have hlim_comp : Tendsto (fun t : ℝ => (1 / c ^ 2) * (pgfDefect ν (c * (t * c)⁻¹) / pgfDefect
        ν ((t * c)⁻¹))) atTop (𝓝 (c ^ (α - 2))) := by
        have h := hvar_comp.const_mul (1 / c ^ 2)
        have hpow : (1 / c ^ 2) * c ^ α = c ^ (α - 2) := by
          rw [Real.rpow_sub hc α (2 : ℝ), Real.rpow_two]; field_simp [pow_ne_zero 2 hc.ne']
        rwa [hpow] at h
      exact hlim_comp.congr' (hratio_eq.mono fun t ht => ht.symm)
  exact ⟨hUmeas, hUvar, hUform⟩
private theorem pgfDefectU_integral_tendsto {ν : Measure ℕ} [IsProbabilityMeasure ν] {α : ℝ} (hα : α
  ∈ Ioo 1 2) (hcrit : ν.offspringMean = 1) (h1 : ν {1} ≠ 1) (hDvar : ∀ c : ℝ, 0 < c → Tendsto (fun u
  : ℝ => pgfDefect ν (c * u) / pgfDefect ν u) (𝓝[>] (0 : ℝ)) (𝓝 (c ^ α))) : Tendsto (fun t : ℝ => (∫
  s in (1 : ℝ)..t, pgfDefectU ν s) * ((α - 1) * t * pgfDefect ν t⁻¹)) atTop (𝓝 1) := by
  obtain ⟨hUmeas, hUvar, hUform⟩ := pgfDefectU_regularlyVarying hα hcrit h1 hDvar
  have hDcontInv : ContinuousOn (fun t : ℝ => pgfDefect ν t⁻¹) (Ici (1 : ℝ)) := by
    have hinv_cont : ContinuousOn (fun t : ℝ => t⁻¹) (Ici (1 : ℝ)) := by
      refine continuousOn_inv₀.mono ?_
      intro t ht; have htpos : 0 < t := lt_of_lt_of_le one_pos ht; simp [htpos.ne']
    refine (pgfDefect_continuousOn ν).comp hinv_cont ?_
    intro t ht; have htpos : 0 < t := lt_of_lt_of_le one_pos ht; exact ⟨inv_nonneg.mpr htpos.le,
      inv_le_one_of_one_le₀ ht⟩
  have hgcont : ContinuousOn (fun t : ℝ => t ^ 2 * pgfDefect ν t⁻¹) (Ici (1 : ℝ)) := by
    exact (continuous_pow 2).continuousOn.mul hDcontInv
  have hfcont : ContinuousOn (fun t : ℝ => ((t ^ 2) * pgfDefect ν t⁻¹)⁻¹) (Ici (1 : ℝ)) := by
    refine hgcont.inv₀ ?_
    intro t ht; have htpos : 0 < t := lt_of_lt_of_le one_pos ht; have hDpos : 0 < pgfDefect ν t⁻¹ :=
      pgfDefect_pos ν hcrit h1
        ⟨inv_pos.mpr htpos, inv_le_one_of_one_le₀ ht⟩
    exact (mul_pos (sq_pos_of_pos htpos) hDpos).ne'
  have hUcont : ContinuousOn (pgfDefectU ν) (Ici (1 : ℝ)) :=
    hfcont.congr fun t ht => hUform t ht
  have hint : ∀ x : ℝ, IntegrableOn (pgfDefectU ν) (Ioc (1 : ℝ) x) := by
    intro x
    by_cases hx : x ≤ 1
    · have hempty : Ioc (1 : ℝ) x = ∅ := by
        ext t
        simp only [mem_Ioc, mem_empty_iff_false]; constructor
        · rintro ⟨h1t, htx⟩; linarith
        · intro h; exact absurd h (by simp)
      rw [hempty]; exact integrableOn_empty
    · have hcontIcc : ContinuousOn (pgfDefectU ν) (Icc (1 : ℝ) x) :=
        hUcont.mono fun t ht => ht.1
      have hintIcc : IntegrableOn (pgfDefectU ν) (Icc (1 : ℝ) x) :=
        hcontIcc.integrableOn_Icc
      exact hintIcc.mono_set (fun t ht => ⟨ht.1.le, ht.2⟩)
  have hρ : -1 ≤ α - 2 := by linarith [hα.1]
  have hK := hUvar.tendsto_mul_div_integral (c := (1 : ℝ)) hUmeas hint hρ
  have hKloc : α - 2 + 1 = α - 1 := by ring
  rw [hKloc] at hK; have hKinv := hK.inv₀ (by linarith [hα.1] : α - 1 ≠ 0)
  have hratio_event : ∀ᶠ t : ℝ in atTop, (t * pgfDefectU ν t / ∫ s in (1 : ℝ)..t, pgfDefectU ν s)⁻¹
    = (∫ s in (1 : ℝ)..t, pgfDefectU ν s) * (t * pgfDefect ν t⁻¹) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht; have htpos : 0 < t := lt_of_lt_of_le
      one_pos ht; have hDpos : 0 < pgfDefect ν t⁻¹ :=
      pgfDefect_pos ν hcrit h1
        ⟨inv_pos.mpr htpos, inv_le_one_of_one_le₀ ht⟩
    rw [hUform t ht]
    have hprod : t * ((t ^ 2) * pgfDefect ν t⁻¹)⁻¹ = (t * pgfDefect ν t⁻¹)⁻¹ := by
      field_simp [htpos.ne', hDpos.ne']
    rw [hprod, inv_div, div_eq_mul_inv, inv_inv]
  have hKprod : Tendsto (fun t : ℝ => (∫ s in (1 : ℝ)..t, pgfDefectU ν s) * (t * pgfDefect ν t⁻¹))
    atTop (𝓝 ((α - 1)⁻¹)) := by
    refine hKinv.congr' ?_
    filter_upwards [hratio_event] with t ht; exact ht
  have hmul := hKprod.const_mul (α - 1)
  have hval : (α - 1) * (α - 1)⁻¹ = 1 :=
    mul_inv_cancel₀ (by linarith [hα.1] : α - 1 ≠ 0)
  rw [hval] at hmul; refine hmul.congr' ?_; filter_upwards with t; ring
private theorem pgfDefectU_integral_eq_inv {ν : Measure ℕ} [IsProbabilityMeasure ν] (hcrit :
  ν.offspringMean = 1) (h1 : ν {1} ≠ 1) {t : ℝ} (ht : 1 ≤ t) : (∫ s in (1 : ℝ)..t, pgfDefectU ν s) =
  ∫ u in t⁻¹..1, (pgfDefect ν u)⁻¹ := by
  let f : ℝ → ℝ := fun s => s⁻¹
  let f' : ℝ → ℝ := fun s => -(s ^ 2)⁻¹
  let g : ℝ → ℝ := fun u => (pgfDefect ν u)⁻¹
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
      hDpos : 0 < pgfDefect ν x⁻¹ :=
      pgfDefect_pos ν hcrit h1
        ⟨inv_pos.mpr hxpos, inv_le_one_of_one_le₀ hx1⟩
    have hUformx : pgfDefectU ν x = ((x ^ 2) * pgfDefect ν x⁻¹)⁻¹ := by
      have hmem : x⁻¹ ∈ Icc (0 : ℝ) 1 :=
        ⟨inv_nonneg.mpr hxpos.le, inv_le_one_of_one_le₀ hx1⟩
      simp [pgfDefectU, pgfDefectExt, hx1, hmem]
    simp only [Function.comp_apply, f, f', g, hUformx]; field_simp [hxpos.ne', hDpos.ne']
  have hR : (∫ u in f 1..f t, g u) = -(∫ u in t⁻¹..1, g u) := by
    simp only [f, inv_one]; exact intervalIntegral.integral_symm (t⁻¹) 1
  rw [hL, hR] at hsub; exact neg_inj.mp hsub
private theorem pgfDefect_integral_tendsto {ν : Measure ℕ} [IsProbabilityMeasure ν] {α : ℝ} (hα : α
  ∈ Ioo 1 2) (hcrit : ν.offspringMean = 1) (h1 : ν {1} ≠ 1) (hDvar : ∀ c : ℝ, 0 < c → Tendsto (fun u
  : ℝ => pgfDefect ν (c * u) / pgfDefect ν u) (𝓝[>] (0 : ℝ)) (𝓝 (c ^ α))) : Tendsto (fun s : ℝ => (∫
  u in s..(1 : ℝ), (pgfDefect ν u)⁻¹) * ((α - 1) * pgfDefect ν s / s)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hU := pgfDefectU_integral_tendsto hα hcrit h1 hDvar
  have hcomp := hU.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  have hev : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), (∫ x in (1 : ℝ)..s⁻¹, pgfDefectU ν x) * ((α - 1) * s⁻¹ *
    pgfDefect ν (s⁻¹)⁻¹) = (∫ u in s..(1 : ℝ), (pgfDefect ν u)⁻¹) * ((α - 1) * pgfDefect ν s / s) :=
    by
    have hle_ev : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), s ≤ 1 :=
      eventually_nhdsWithin_of_eventually_nhds (Iic_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    filter_upwards [self_mem_nhdsWithin, hle_ev] with s hs hle; have hspos : 0 < s := hs; have hs1 :
      s ≤ 1 := hle; have hsinv1 : 1 ≤ s⁻¹ := (one_le_inv₀ hspos).2 hs1; have hsub :=
      pgfDefectU_integral_eq_inv hcrit h1 hsinv1; rw [hsub]; have hinv_inv : (s⁻¹)⁻¹ = s := inv_inv
      s; rw [hinv_inv]; field_simp [hspos.ne']
  refine hcomp.congr' ?_
  exact hev.mono fun s hs => hs
private theorem pgfDefect_iterate_asymptotic {ν : Measure ℕ} [IsProbabilityMeasure ν] {α : ℝ} (hα :
  α ∈ Ioo 1 2) (hcrit : ν.offspringMean = 1) (h1 : ν {1} ≠ 1) (hDvar : ∀ c : ℝ, 0 < c → Tendsto (fun
  u : ℝ => pgfDefect ν (c * u) / pgfDefect ν u) (𝓝[>] (0 : ℝ)) (𝓝 (c ^ α))) (hDratio : Tendsto (fun
  j : ℕ => pgfDefect ν (pgfIterateSurvival ν (j + 1)) / pgfDefect ν (pgfIterateSurvival ν j)) atTop
  (𝓝 1)) : Tendsto (fun j : ℕ => (j : ℝ) * pgfDefect ν (pgfIterateSurvival ν j) / pgfIterateSurvival
  ν j) atTop (𝓝 (1 / (α - 1))) := by
  classical
  let s : ℕ → ℝ := pgfIterateSurvival ν
  have hcrit0 : ν.offspringMean ≠ 0 := by simp [hcrit]
  have hs_pos (j : ℕ) : 0 < s j := by
    dsimp only [s, pgfIterateSurvival]; exact one_sub_iterate_pgf_zero_pos hcrit0 j
  have hs_le_one (j : ℕ) : s j ≤ 1 := by
    dsimp only [s, pgfIterateSurvival]; have hmem := iterate_pgf_zero_mem_Ico (ν := ν) hcrit0
      j; linarith [hmem.1]
  have hrec (j : ℕ) : s (j + 1) = s j - pgfDefect ν (s j) := by
    dsimp only [s, pgfIterateSurvival, pgfDefect]; rw [Function.iterate_succ_apply']; ring_nf
  have hs_next_lt (j : ℕ) : s (j + 1) < s j := by
    have hDpos := pgfDefect_pos ν hcrit h1 ⟨hs_pos j, hs_le_one j⟩
    rw [hrec j]; linarith
  have hDpos_fun (j : ℕ) : 0 < pgfDefect ν (s j) :=
    pgfDefect_pos ν hcrit h1 ⟨hs_pos j, hs_le_one j⟩
  have hs_iter_one : Tendsto (fun j : ℕ => (pgf id ν)^[j] 0) atTop (𝓝 1) :=
    tendsto_nhds_of_tendsto_nhdsWithin (tendsto_iterate_pgf_zero_nhdsLT_one hcrit0 hcrit.le h1)
  have hs_tendsto0 : Tendsto s atTop (𝓝 0) := by
    have h : Tendsto (fun j : ℕ => 1 - (pgf id ν)^[j] 0) atTop (𝓝 (1 - 1)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub hs_iter_one
    rw [sub_self] at h; unfold s pgfIterateSurvival; exact h
  have hs_nhds : Tendsto s atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hs_tendsto0, Eventually.of_forall hs_pos⟩
  let F : ℝ → ℝ := fun r => ∫ u in r..(1 : ℝ), (pgfDefect ν u)⁻¹
  have hFk : Tendsto (fun j : ℕ => F (s j) * ((α - 1) * pgfDefect ν (s j) / s j)) atTop (𝓝 1) :=
    (pgfDefect_integral_tendsto hα hcrit h1 hDvar).comp hs_nhds
  have hinc_bound (j : ℕ) : 1 ≤ F (s (j + 1)) - F (s j) ∧ F (s (j + 1)) - F (s j) ≤ pgfDefect ν (s
    j) / pgfDefect ν (s (j + 1)) := by
    have hlt := hs_next_lt j
    have hii1 := intervalIntegrable_inv_pgfDefect hcrit h1 (hs_pos (j + 1))
      (hs_le_one j) hlt.le
    have hii2 := intervalIntegrable_inv_pgfDefect hcrit h1 (hs_pos j)
      (le_refl (1 : ℝ)) (hs_le_one j)
    have hsplit : F (s (j + 1)) - F (s j) = ∫ u in s (j + 1)..s j, (pgfDefect ν u)⁻¹ := by
      dsimp only [F]; have hadd := intervalIntegral.integral_add_adjacent_intervals hii1
        hii2; linarith
    have hmono := pgfDefect_monotoneOn ν hcrit
    have hmem_next : s (j + 1) ∈ Icc (0 : ℝ) 1 := ⟨(hs_pos (j+1)).le, hs_le_one (j+1)⟩
    have hmem_cur : s j ∈ Icc (0 : ℝ) 1 := ⟨(hs_pos j).le, hs_le_one j⟩
    have hlow_pt : ∀ u ∈ Icc (s (j + 1)) (s j), (pgfDefect ν (s j))⁻¹ ≤ (pgfDefect ν u)⁻¹ := by
      intro u hu; have hmem_u : u ∈ Icc (0 : ℝ) 1 :=
        ⟨(hs_pos (j+1)).le.trans hu.1, hu.2.trans (hs_le_one j)⟩
      have hupos : 0 < u := lt_of_lt_of_le (hs_pos (j+1)) hu.1
      have hDupos : 0 < pgfDefect ν u :=
        pgfDefect_pos ν hcrit h1 ⟨hupos, hmem_u.2⟩
      exact inv_anti₀ hDupos (hmono hmem_u hmem_cur hu.2)
    have hup_pt : ∀ u ∈ Icc (s (j + 1)) (s j), (pgfDefect ν u)⁻¹ ≤ (pgfDefect ν (s (j + 1)))⁻¹ := by
      intro u hu; have hmem_u : u ∈ Icc (0 : ℝ) 1 :=
        ⟨(hs_pos (j+1)).le.trans hu.1, hu.2.trans (hs_le_one j)⟩
      have hDupos : 0 < pgfDefect ν (s (j + 1)) := hDpos_fun (j + 1)
      exact inv_anti₀ hDupos (hmono hmem_next hmem_u hu.1)
    have hlow_int := intervalIntegral.integral_mono_on (le_of_lt hlt)
      (intervalIntegrable_const (c := (pgfDefect ν (s j))⁻¹)) hii1
      (fun u hu => hlow_pt u hu)
    have hup_int := intervalIntegral.integral_mono_on (le_of_lt hlt) hii1
      (intervalIntegrable_const (c := (pgfDefect ν (s (j + 1)))⁻¹))
      (fun u hu => hup_pt u hu)
    have hlen : s j - s (j + 1) = pgfDefect ν (s j) := by
      have h := hrec j
      linarith
    have hlow_final : 1 ≤ ∫ u in s (j + 1)..s j, (pgfDefect ν u)⁻¹ := by
      simp only [intervalIntegral.integral_const, smul_eq_mul] at hlow_int; rw [hlen,
        mul_inv_cancel₀ (hDpos_fun j).ne'] at hlow_int; exact hlow_int
    have hup_final : (∫ u in s (j + 1)..s j, (pgfDefect ν u)⁻¹) ≤ pgfDefect ν (s j) / pgfDefect ν (s
      (j + 1)) := by
      simp only [intervalIntegral.integral_const, smul_eq_mul] at hup_int; rw [hlen] at hup_int
      exact hup_int
    rw [hsplit]; exact ⟨hlow_final, hup_final⟩
  have hratio_a : Tendsto (fun j : ℕ => pgfDefect ν (s (j + 1)) / pgfDefect ν (s j)) atTop (𝓝 1) :=
    by
    have h := hDratio
    simpa only [s] using h
  let a : ℕ → ℝ := fun j => F (s (j + 1)) - F (s j)
  have ha_tendsto : Tendsto a atTop (𝓝 1) := by
    have hinv : Tendsto (fun j : ℕ => pgfDefect ν (s j) / pgfDefect ν (s (j + 1))) atTop (𝓝 1) := by
      have h := hratio_a.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
      rw [inv_one] at h; refine h.congr fun j => ?_; rw [inv_div]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (1 : ℝ)))
      hinv (Eventually.of_forall fun j => (hinc_bound j).1)
      (Eventually.of_forall fun j => (hinc_bound j).2)
  let b : ℕ → ℝ := fun n => a (n - 1)
  have hb_tendsto : Tendsto b atTop (𝓝 1) := by
    have h := ha_tendsto.comp (tendsto_sub_atTop_nat 1)
    simpa only [Function.comp_def, b] using h
  have hsum_b (k : ℕ) : ∑ n ∈ Finset.Icc 1 k, b n = ∑ j ∈ Finset.range k, a j := by
    have hIcc : Finset.Icc 1 k = Finset.Ico 1 (k + 1) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hIcc, Finset.sum_Ico_eq_sum_range]; apply Finset.sum_congr rfl; intro j _hj
    have hj1 : 1 + j - 1 = j := by omega
    simp only [b, hj1]
  have hces : Tendsto (fun k : ℕ => (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, a j) atTop (𝓝 1) := by
    have hI := TauCeti.tendsto_inv_smul_sum_Icc_floor hb_tendsto
    have hI_nat := hI.comp tendsto_natCast_atTop_atTop
    refine hI_nat.congr fun k => ?_
    simp only [Function.comp_apply, Nat.floor_natCast, smul_eq_mul, hsum_b]
  have hsum (k : ℕ) : ∑ j ∈ Finset.range k, a j = F (s k) := by
    have h := Finset.sum_range_sub (fun j => F (s j)) k
    have hs0 : s 0 = 1 := by simp [s, pgfIterateSurvival]
    have hF1 : F 1 = 0 := by simp [F]
    dsimp only [a]; rw [h, hs0, hF1, sub_zero]
  have hFoverk : Tendsto (fun k : ℕ => F (s k) / (k : ℝ)) atTop (𝓝 1) := by
    refine hces.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hk)
    rw [← hsum k]; field_simp [hkR]
  have hquot := hFk.div hFoverk one_ne_zero
  have hquot1 : Tendsto (fun k : ℕ => (F (s k) * ((α - 1) * pgfDefect ν (s k) / s k)) / (F (s k) /
    (k : ℝ))) atTop (𝓝 1) := by
    have h := hquot
    rw [div_one] at h; refine h.congr fun k => ?_; rfl
  have hsklt_ev : ∀ᶠ k : ℕ in atTop, s k < 1 :=
    hs_tendsto0.eventually (Iio_mem_nhds one_pos)
  have hFpos (k : ℕ) (hsklt : s k < 1) : 0 < F (s k) := by
    dsimp only [F]; refine intervalIntegral.intervalIntegral_pos_of_pos_on
      (intervalIntegrable_inv_pgfDefect hcrit h1 (hs_pos k) (le_refl (1 : ℝ)) (hs_le_one k)) ?_
        hsklt
    intro u hu; exact inv_pos.mpr (pgfDefect_pos ν hcrit h1 ⟨(hs_pos k).trans hu.1, hu.2.le⟩)
  have hkD_aux : Tendsto (fun k : ℕ => (k : ℝ) * (α - 1) * pgfDefect ν (s k) / s k) atTop (𝓝 1) :=
    by
    refine hquot1.congr' ?_
    filter_upwards [eventually_gt_atTop 0, hsklt_ev] with k hk hsklt
    have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hk)
    have hFne : F (s k) ≠ 0 := (hFpos k hsklt).ne'
    have hskne : s k ≠ 0 := (hs_pos k).ne'
    field_simp [hkR, hFne, hskne]
  have hmul := hkD_aux.const_mul ((α - 1)⁻¹)
  have hval : (α - 1)⁻¹ * 1 = (α - 1)⁻¹ := mul_one _
  rw [hval] at hmul
  have hfinal : Tendsto (fun j : ℕ => (j : ℝ) * pgfDefect ν (s j) / s j) atTop (𝓝 ((α - 1)⁻¹)) := by
    refine hmul.congr' ?_
    filter_upwards with k
    have hαne : (α - 1) ≠ 0 := by linarith [hα.1]
    have hskne : s k ≠ 0 := (hs_pos k).ne'
    field_simp [hαne, hskne]
  have htarget : (fun j : ℕ => (j : ℝ) * pgfDefect ν (pgfIterateSurvival ν j) / pgfIterateSurvival ν
    j) = fun j : ℕ => (j : ℝ) * pgfDefect ν (s j) / s j := rfl
  rw [htarget]; simpa only [one_div] using hfinal
private theorem norming_setup {ν : Measure ℕ} [IsProbabilityMeasure ν] {α : ℝ} {B : ℕ → ℝ} (hα : α ∈
  Ioo 1 2) (hB : ∀ n : ℕ, 0 < B n) (hconv : ∀ F : ℝ →ᵇ ℝ, Tendsto (fun n : ℕ ↦ ∫ x, F ((∑ i ∈
  Finset.range n, ((x i : ℝ) - 1)) / B n) ∂(Measure.infinitePi fun _ : ℕ ↦ ν)) atTop (𝓝 (∫ y, F y
  ∂(stableMeasure α 1 (stableScale α) (stableLocation α))))) : Tendsto B atTop atTop ∧ (∀ {m n : ℕ →
  ℕ}, Tendsto n atTop atTop → Tendsto (fun j : ℕ => (m j : ℝ) / (n j)) atTop (𝓝 1) → Tendsto (fun j
  : ℕ => B (m j) / B (n j)) atTop (𝓝 1)) ∧ Tendsto (fun n : ℕ => (n : ℝ) / B n) atTop atTop := by
  classical
  let P : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ => ν
  let X : ℕ → (ℕ → ℕ) → ℝ := fun i ω => (ω i : ℝ) - 1
  have hstep : Measurable (fun k : ℕ => (k : ℝ) - 1) := by
    have hc : Measurable (Nat.cast : ℕ → ℝ) := .of_discrete
    exact hc.sub measurable_const
  have hXmeas : ∀ i : ℕ, Measurable (X i) := fun i => hstep.comp (measurable_pi_apply i)
  have hindep_eval : iIndepFun (fun (i : ℕ) (ω : ℕ → ℕ) => ω i) P := by
    simpa only [P] using
      iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun (_ : ℕ) (k : ℕ) => k)
        (fun _ => measurable_id)
  have hindep : iIndepFun X P := by
    simpa only [X, Function.comp_def] using
      hindep_eval.comp (fun _ => fun k : ℕ => (k : ℝ) - 1) (fun _ => hstep)
  have hXmap : ∀ i : ℕ, P.map (X i) = ν.map (fun k : ℕ => (k : ℝ) - 1) := by
    intro i; have heq : X i = (fun k : ℕ => (k : ℝ) - 1) ∘ (fun ω : ℕ → ℕ => ω i) := rfl; rw [heq, ←
      Measure.map_map hstep (measurable_pi_apply i)]; simpa only [P] using congrArg (fun μ => μ.map
      (fun k : ℕ => (k : ℝ) - 1))
      (Measure.infinitePi_map_eval (fun _ : ℕ => ν) i)
  have hident : ∀ i, IdentDistrib (X i) (X 0) P P := fun i =>
    ⟨(hXmeas i).aemeasurable, (hXmeas 0).aemeasurable, by rw [hXmap i, hXmap 0]⟩
  let Q := stableMeasure α 1 (stableScale α) (stableLocation α)
  have hα0 : α ∈ Ioo (0 : ℝ) 2 := ⟨by linarith [hα.1], hα.2⟩
  have hαIoc : α ∈ Ioc (1 : ℝ) 2 := ⟨hα.1, hα.2.le⟩
  have hQprob : IsProbabilityMeasure Q :=
    isProbabilityMeasure_stableMeasure (Ioo_subset_Ioc_self hα0) (by simp) _ _
  let : IsProbabilityMeasure Q := hQprob
  have hconvQ : TendstoInDistribution (fun n ω => (∑ i ∈ Finset.range n, X i ω) / B n) atTop id (fun
    _ : ℕ => P) Q := by
    refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto
      (ι := ℕ) (E := ℝ) (Ω := fun _ : ℕ => ℕ → ℕ) (Ω' := ℝ)
      (μ := fun _ : ℕ => P) (μ' := Q) (Z := id)
      (X := fun n ω => (∑ i ∈ Finset.range n, X i ω) / B n) (l := atTop)
      ℝ (fun n => by
        refine (Finset.aemeasurable_sum (Finset.range n) fun i _ => (hident
          i).aemeasurable_fst).div_const (B n) |>.congr ?_
        filter_upwards with ω; simp [Finset.sum_apply]) aemeasurable_id).2 ?_
    intro F; simpa only [id_eq, P, X, Q] using hconv F
  have hstableQ : IsStableLawWithIndex α Q := by
    dsimp only [Q]; exact isStableLawWithIndex_stableMeasure (Ioo_subset_Ioc_self hα0) (by simp)
      (stableScale_pos hαIoc) (stableLocation α)
  have hndegQ : ¬ IsDegenerate Q := by
    dsimp only [Q]; exact not_isDegenerate_stableMeasure (α := α) (β := 1)
      (stableScale_pos hαIoc) (stableLocation α)
  have hBtop : Tendsto B atTop atTop := by
    refine hindep.tendsto_norming_atTop (ν := Q) (b := fun _ : ℕ => (0 : ℝ)) hident
      (Eventually.of_forall hB) hndegQ ?_
    simpa only [sub_zero, X] using hconvQ
  have hconvQ0 : TendstoInDistribution (fun n ω => (∑ i ∈ Finset.range n, X i ω - (0 : ℝ)) / B n)
    atTop id (fun _ : ℕ => P) Q := by
    simpa only [sub_zero, X] using hconvQ
  have hBratio_prop : ∀ {m n : ℕ → ℕ}, Tendsto n atTop atTop → Tendsto (fun j : ℕ => (m j : ℝ) / (n
    j)) atTop (𝓝 1) → Tendsto (fun j : ℕ => B (m j) / B (n j)) atTop (𝓝 1) := by
    intro m n hn hmn; have h := hindep.tendsto_norming_div (a := B) (ν := Q)
      (b := fun _ : ℕ => (0 : ℝ)) hident (Eventually.of_forall hB) hstableQ
      hconvQ0 hn hmn
    simpa using h
  have hBdivn : Tendsto (fun n : ℕ => B n / n) atTop (𝓝 0) := by
    have hαinv_lt1 : α⁻¹ < 1 := by
      have hαpos : 0 < α := by linarith [hα.1]
      rw [inv_eq_one_div]; exact (div_lt_one hαpos).2 hα.1
    let eps : ℝ := (1 - α⁻¹) / 2
    have hepspos : 0 < eps := by dsimp [eps]; linarith
    have hBbound_raw := hindep.eventually_rpow_le_and_le_rpow_abs_norming
      (a := B) (b := fun _ : ℕ => (0 : ℝ)) hident hstableQ hconvQ0 hepspos
    have hBbound : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (α⁻¹ - eps) ≤ B n ∧ B n ≤ (n : ℝ) ^ (α⁻¹ + eps) :=
      by
      filter_upwards [hBbound_raw] with n hn; have hBabs : |B n| = B n := abs_of_pos (hB n); rw
        [hBabs] at hn; exact hn
    have hpowlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (α⁻¹ + eps) / n) atTop (𝓝 0) := by
      have hypos : 0 < 1 - (α⁻¹ + eps) := by dsimp [eps]; linarith
      have hbase : Tendsto (fun n : ℕ => (n : ℝ) ^ (α⁻¹ + eps - 1)) atTop (𝓝 0) := by
        have h := (tendsto_rpow_neg_atTop hypos).comp tendsto_natCast_atTop_atTop
        refine h.congr fun n => ?_
        simp only [Function.comp_apply]
        rw [show -(1 - (α⁻¹ + eps)) = α⁻¹ + eps - 1 by ring]
      refine hbase.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
      exact Real.rpow_sub_one hn0 (α⁻¹ + eps)
    refine squeeze_zero' (Eventually.of_forall fun n => div_nonneg (hB n).le (Nat.cast_nonneg n)) ?_
      hpowlim
    filter_upwards [hBbound, eventually_ge_atTop 1] with n hbn hn1
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
    exact div_le_div_of_nonneg_right hbn.2 hnpos.le
  have hBdivn_pos : Tendsto (fun n : ℕ => B n / n) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hBdivn, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn; exact div_pos (hB n) (by exact_mod_cast hn)
  have hndivB : Tendsto (fun n : ℕ => (n : ℝ) / B n) atTop atTop := by
    have h := hBdivn_pos.inv_tendsto_nhdsGT_zero
    refine h.congr' (Eventually.of_forall fun n => ?_)
    change (B n / (n : ℝ))⁻¹ = (n : ℝ) / B n; rw [inv_div]
  exact ⟨hBtop, hBratio_prop, hndivB⟩
private theorem pgfDefect_iterate_final {ν : Measure ℕ} [IsProbabilityMeasure ν] {α : ℝ} {B : ℕ → ℝ}
  {δ : ℝ} {k : ℕ → ℕ} (hα : α ∈ Ioo 1 2) (hcrit : ν.offspringMean = 1) (hB : ∀ n : ℕ, 0 < B n)
  (hBtop : Tendsto B atTop atTop) (hδ : 0 < δ) (hDlim : ∀ y : ℝ, 0 < y → Tendsto (fun n : ℕ => (n :
  ℝ) * pgfDefect ν (y / B n)) atTop (𝓝 (y ^ α))) (hiter_k : Tendsto (fun n : ℕ => (k n : ℝ) *
  pgfDefect ν (pgfIterateSurvival ν (k n)) / pgfIterateSurvival ν (k n)) atTop (𝓝 (1 / (α - 1))))
  (hk_tendsto : Tendsto k atTop atTop) (hk : Tendsto (fun n : ℕ => (k n : ℝ) * B n / n) atTop (𝓝 δ))
  : Tendsto (fun n : ℕ => B n * pgfIterateSurvival ν (k n)) atTop (𝓝 (((α - 1) * δ) ^ (-1 / (α -
  1)))) := by
  let s : ℕ → ℝ := pgfIterateSurvival ν
  have hcrit0 : ν.offspringMean ≠ 0 := by simp [hcrit]
  have hs_pos (j : ℕ) : 0 < s j := by
    dsimp only [s, pgfIterateSurvival]; exact one_sub_iterate_pgf_zero_pos hcrit0 j
  have hs_le_one (j : ℕ) : s j ≤ 1 := by
    dsimp only [s, pgfIterateSurvival]; have hmem := iterate_pgf_zero_mem_Ico (ν := ν) hcrit0
      j; linarith [hmem.1]
  let t : ℕ → ℝ := fun n => B n * s (k n)
  have hnkB : Tendsto (fun n : ℕ => (n : ℝ) / ((k n : ℝ) * B n)) atTop (𝓝 δ⁻¹) := by
    have h := hk.inv₀ hδ.ne'
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0, hk_tendsto.eventually_gt_atTop 0] with n hn hkn
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hn)
    have hknR : (k n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hkn)
    have hBn := (hB n).ne'
    field_simp [hnR, hknR, hBn]
  have hRel : Tendsto (fun n : ℕ => (n : ℝ) * pgfDefect ν (s (k n)) / t n) atTop (𝓝 (1 / ((α - 1) *
    δ))) := by
    have hprod := hiter_k.mul hnkB
    have hlimval : (1 / (α - 1)) * δ⁻¹ = 1 / ((α - 1) * δ) := by
      have hαne : (α - 1) ≠ 0 := by linarith [hα.1]
      field_simp [hαne, hδ.ne']
    rw [hlimval] at hprod; refine hprod.congr' ?_; filter_upwards [eventually_gt_atTop 0,
      hk_tendsto.eventually_gt_atTop 0] with n hn hkn
    have hknR : (k n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hkn)
    have hsk := (hs_pos (k n)).ne'
    have hBn := (hB n).ne'
    dsimp only [t, s]; field_simp [hknR, hsk, hBn]
  let L : ℝ := ((α - 1) * δ) ^ (-1 / (α - 1))
  have hαmpos : 0 < α - 1 := by linarith [hα.1]
  have hApos : 0 < (α - 1) * δ := mul_pos hαmpos hδ
  have hαmne : (α - 1) ≠ 0 := hαmpos.ne'
  have hLpos : 0 < L := Real.rpow_pos_of_pos hApos _
  have hc_eq : L ^ (α - 1) = 1 / ((α - 1) * δ) := by
    dsimp only [L]; rw [← Real.rpow_mul hApos.le]
    have hexp : (-1 / (α - 1)) * (α - 1) = -1 := by field_simp [hαmne]
    rw [hexp, Real.rpow_neg_one, one_div]
  have hglim (y : ℝ) (hypos : 0 < y) : Tendsto (fun n : ℕ => (n : ℝ) * pgfDefect ν (y / B n) / y)
    atTop (𝓝 (y ^ (α - 1))) := by
    have h := (hDlim y hypos).div_const y
    have hpow : y ^ α / y = y ^ (α - 1) := (Real.rpow_sub_one hypos.ne' α).symm
    simpa only [hpow] using h
  have hyB_mem (y : ℝ) (hypos : 0 < y) : ∀ᶠ n : ℕ in atTop, y / B n ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [hBtop.eventually (eventually_ge_atTop y)] with n hn; exact ⟨div_nonneg hypos.le
      (hB n).le, (div_le_one (hB n)).2 hn⟩
  have hineq_of_le (y : ℝ) (n : ℕ) (hypos : 0 < y) (hyB : y / B n ∈ Icc (0 : ℝ) 1) (hle : t n ≤ y) :
    (n : ℝ) * pgfDefect ν (s (k n)) / t n ≤ (n : ℝ) * pgfDefect ν (y / B n) / y := by
    have hBpos := hB n
    have hmem_s : s (k n) ∈ Icc (0 : ℝ) 1 :=
      ⟨(hs_pos (k n)).le, hs_le_one (k n)⟩
    have harg_le : s (k n) ≤ y / B n := by
      have hs_eq : s (k n) = t n / B n := by dsimp only [t, s]; field_simp [hBpos.ne']
      rw [hs_eq]; exact div_le_div_of_nonneg_right hle hBpos.le
    have hmono := pgfDefect_div_monotoneOn hcrit hmem_s hyB harg_le
    have hstep : pgfDefect ν (s (k n)) / t n ≤ pgfDefect ν (y / B n) / y := by
      calc pgfDefect ν (s (k n)) / t n =
          (B n)⁻¹ * (pgfDefect ν (s (k n)) / s (k n)) := by
            dsimp only [t, s]; field_simp [hBpos.ne', (hs_pos (k n)).ne']
        _ ≤ (B n)⁻¹ * (pgfDefect ν (y / B n) / (y / B n)) :=
            mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hBpos.le)
        _ = pgfDefect ν (y / B n) / y := by field_simp [hypos.ne', hBpos.ne']
    have hmul := mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg n)
    calc (n : ℝ) * pgfDefect ν (s (k n)) / t n =
        (n : ℝ) * (pgfDefect ν (s (k n)) / t n) := by ring
      _ ≤ (n : ℝ) * (pgfDefect ν (y / B n) / y) := hmul
      _ = (n : ℝ) * pgfDefect ν (y / B n) / y := by ring
  have hineq_of_ge (y : ℝ) (n : ℕ) (hypos : 0 < y) (hyB : y / B n ∈ Icc (0 : ℝ) 1) (hge : y ≤ t n) :
    (n : ℝ) * pgfDefect ν (y / B n) / y ≤ (n : ℝ) * pgfDefect ν (s (k n)) / t n := by
    have hBpos := hB n
    have hmem_s : s (k n) ∈ Icc (0 : ℝ) 1 :=
      ⟨(hs_pos (k n)).le, hs_le_one (k n)⟩
    have harg_le : y / B n ≤ s (k n) := by
      have hs_eq : s (k n) = t n / B n := by dsimp only [t, s]; field_simp [hBpos.ne']
      rw [hs_eq]; exact div_le_div_of_nonneg_right hge hBpos.le
    have hmono := pgfDefect_div_monotoneOn hcrit hyB hmem_s harg_le
    have hstep : pgfDefect ν (y / B n) / y ≤ pgfDefect ν (s (k n)) / t n := by
      calc pgfDefect ν (y / B n) / y =
          (B n)⁻¹ * (pgfDefect ν (y / B n) / (y / B n)) := by field_simp [hypos.ne', hBpos.ne']
        _ ≤ (B n)⁻¹ * (pgfDefect ν (s (k n)) / s (k n)) :=
            mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hBpos.le)
        _ = pgfDefect ν (s (k n)) / t n := by
            dsimp only [t, s]; field_simp [hBpos.ne', (hs_pos (k n)).ne']
    have hmul := mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg n)
    calc (n : ℝ) * pgfDefect ν (y / B n) / y =
        (n : ℝ) * (pgfDefect ν (y / B n) / y) := by ring
      _ ≤ (n : ℝ) * (pgfDefect ν (s (k n)) / t n) := hmul
      _ = (n : ℝ) * pgfDefect ν (s (k n)) / t n := by ring
  have hupper (y : ℝ) (hyL : L < y) : ∀ᶠ n : ℕ in atTop, t n < y := by
    by_contra hnot
    rw [not_eventually] at hnot; have hfreq : ∃ᶠ n in atTop, y ≤ t n := hnot.mono fun n hn =>
      le_of_not_gt hn; have hypos : 0 < y := lt_trans hLpos hyL; have hmem_y := hyB_mem y
      hypos; have hfreq_ineq : ∃ᶠ n : ℕ in atTop, (n : ℝ) * pgfDefect ν (y / B n) / y ≤ (n : ℝ) *
      pgfDefect ν (s (k n)) / t n :=
      (hfreq.and_eventually hmem_y).mono fun (n : ℕ) hn =>
        hineq_of_ge y n hypos hn.2 hn.1
    have hcge : y ^ (α - 1) ≤ 1 / ((α - 1) * δ) :=
      le_of_tendsto_of_tendsto_of_frequently (hglim y hypos) hRel hfreq_ineq
    have hypow : 1 / ((α - 1) * δ) < y ^ (α - 1) := by
      rw [← hc_eq]; exact Real.rpow_lt_rpow hLpos.le hyL hαmpos
    linarith
  have hlower (y : ℝ) (hypos : 0 < y) (hyL : y < L) : ∀ᶠ n : ℕ in atTop, y < t n := by
    by_contra hnot
    rw [not_eventually] at hnot; have hfreq : ∃ᶠ n in atTop, t n ≤ y := hnot.mono fun n hn =>
      le_of_not_gt hn; have hmem_y := hyB_mem y hypos; have hfreq_ineq : ∃ᶠ n : ℕ in atTop, (n : ℝ)
      * pgfDefect ν (s (k n)) / t n ≤ (n : ℝ) * pgfDefect ν (y / B n) / y :=
      (hfreq.and_eventually hmem_y).mono fun (n : ℕ) hn =>
        hineq_of_le y n hypos hn.2 hn.1
    have hcle : 1 / ((α - 1) * δ) ≤ y ^ (α - 1) :=
      le_of_tendsto_of_tendsto_of_frequently hRel (hglim y hypos) hfreq_ineq
    have hypow : y ^ (α - 1) < 1 / ((α - 1) * δ) := by
      have hlt := Real.rpow_lt_rpow hypos.le hyL hαmpos
      rwa [hc_eq] at hlt
    linarith
  have ht_pos (n : ℕ) : 0 < t n := mul_pos (hB n) (hs_pos (k n))
  have ht_tendsto : Tendsto t atTop (𝓝 L) := by
    rw [tendsto_order]; constructor
    · intro y hyL
      by_cases hy : y ≤ 0
      · filter_upwards with n
        have := ht_pos n
        linarith
      · exact hlower y (lt_of_not_ge hy) hyL
    · intro y hyL
      exact hupper y hyL
  simpa only [L, t, s, pgfIterateSurvival] using ht_tendsto
/-- **Extinction at the stable scale.** Let `ν` be a critical offspring law whose Łukasiewicz
walk has the spectrally positive `α`-stable limit `S₀(α, 1, s_α, m_α)` with `1 < α < 2` along the
positive norming `B`, and let `f` be its offspring generating function. If `k n * B n / n → δ > 0`,
then `B n * (1 - f^[k n] 0) → ((α - 1) δ) ^ (-1 / (α - 1))`. -/
theorem tendsto_mul_one_sub_pgf_iterate {ν : Measure ℕ} [IsProbabilityMeasure ν] {α : ℝ} {B : ℕ → ℝ}
  (hα : α ∈ Ioo 1 2) (hcrit : ν.offspringMean = 1) (hB : ∀ n : ℕ, 0 < B n) (hconv : ∀ F : ℝ →ᵇ ℝ,
  Tendsto (fun n : ℕ ↦ ∫ x, F ((∑ i ∈ Finset.range n, ((x i : ℝ) - 1)) / B n) ∂(Measure.infinitePi
  fun _ : ℕ ↦ ν)) atTop (𝓝 (∫ y, F y ∂(stableMeasure α 1 (stableScale α) (stableLocation α))))) {δ :
  ℝ} (hδ : 0 < δ) {k : ℕ → ℕ} (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) * B n / n) atTop (𝓝 δ)) : Tendsto
  (fun n : ℕ ↦ B n * (1 - (pgf id ν)^[k n] 0)) atTop (𝓝 (((α - 1) * δ) ^ (-1 / (α - 1)))) := by
  classical
  obtain ⟨hBtop, hBratio_prop, hndivB⟩ := norming_setup hα hB hconv
  have h1 : ν {1} ≠ 1 := offspring_singleton_one_ne_one hα hcrit hB hconv
  have hDlim : ∀ y : ℝ, 0 < y → Tendsto (fun n : ℕ => (n : ℝ) * pgfDefect ν (y / B n)) atTop (𝓝 (y ^
    α)) :=
    fun y hy => tendsto_natCast_mul_pgfDefect_div hα hcrit hB hconv hy
  have hDvar : ∀ c : ℝ, 0 < c → Tendsto (fun u : ℝ => pgfDefect ν (c * u) / pgfDefect ν u) (𝓝[>] (0
    : ℝ)) (𝓝 (c ^ α)) :=
    fun c hc => pgfDefect_tendsto_div_zero hα hcrit h1 hB hBtop hBratio_prop hDlim hc
  let s : ℕ → ℝ := pgfIterateSurvival ν
  have hcrit0 : ν.offspringMean ≠ 0 := by simp [hcrit]
  have hs_pos (j : ℕ) : 0 < s j := by
    dsimp only [s, pgfIterateSurvival]; exact one_sub_iterate_pgf_zero_pos hcrit0 j
  have hs_le_one (j : ℕ) : s j ≤ 1 := by
    dsimp only [s, pgfIterateSurvival]; have hmem := iterate_pgf_zero_mem_Ico (ν := ν) hcrit0
      j; linarith [hmem.1]
  have hrec (j : ℕ) : s (j + 1) = s j - pgfDefect ν (s j) := by
    dsimp only [s, pgfIterateSurvival, pgfDefect]; rw [Function.iterate_succ_apply']; ring_nf
  have hs_tendsto0 : Tendsto s atTop (𝓝 0) := by
    have hs_iter_one := tendsto_nhds_of_tendsto_nhdsWithin
      (tendsto_iterate_pgf_zero_nhdsLT_one hcrit0 hcrit.le h1)
    have h : Tendsto (fun j : ℕ => 1 - (pgf id ν)^[j] 0) atTop (𝓝 (1 - 1)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub hs_iter_one
    rw [sub_self] at h; unfold s pgfIterateSurvival; exact h
  obtain ⟨nidx, hnidx_tendsto, _hspec, hy_norm⟩ :=
    exists_minimal_norming_scale hB hBtop hBratio_prop hs_pos hs_tendsto0
  have hDs_raw := tendsto_natCast_mul_pgfDefect_of_scale hcrit hDlim hBtop hnidx_tendsto
    (Eventually.of_forall hs_pos) (Eventually.of_forall hs_le_one) one_pos hy_norm
  have hDs : Tendsto (fun j : ℕ => (nidx j : ℝ) * pgfDefect ν (s j)) atTop (𝓝 1) := by
    simpa using hDs_raw
  have hndivB_s : Tendsto (fun j : ℕ => (nidx j : ℝ) / B (nidx j)) atTop atTop :=
    hndivB.comp hnidx_tendsto
  have hns_prod : Tendsto (fun j : ℕ => ((nidx j : ℝ) / B (nidx j)) * (B (nidx j) * s j)) atTop
    atTop :=
    hndivB_s.atTop_mul_pos zero_lt_one hy_norm
  have hns_tendsto : Tendsto (fun j : ℕ => (nidx j : ℝ) * s j) atTop atTop := by
    refine hns_prod.congr' ?_
    filter_upwards with j; have hBj := (hB (nidx j)).ne'; field_simp [hBj]
  have hDs_over_s : Tendsto (fun j : ℕ => pgfDefect ν (s j) / s j) atTop (𝓝 0) := by
    have h := hDs.div_atTop hns_tendsto
    refine h.congr' ?_
    filter_upwards [hnidx_tendsto.eventually_gt_atTop 0] with j hj
    have hnz : (nidx j : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hj)
    have hsj := (hs_pos j).ne'
    field_simp [hnz, hsj]
  have hs_ratio : Tendsto (fun j : ℕ => s (j + 1) / s j) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hDs_over_s
    rw [sub_zero] at h; refine h.congr fun j => ?_; rw [hrec j]; field_simp [(hs_pos j).ne']
  have hy_shift : Tendsto (fun j : ℕ => B (nidx j) * s (j + 1)) atTop (𝓝 1) := by
    have h := hy_norm.mul hs_ratio
    rw [mul_one] at h; refine h.congr' ?_; filter_upwards with j; have hsj := (hs_pos
      j).ne'; field_simp [hsj]
  have hDs_next_raw := tendsto_natCast_mul_pgfDefect_of_scale hcrit hDlim hBtop hnidx_tendsto
    (Eventually.of_forall fun j => hs_pos (j + 1))
    (Eventually.of_forall fun j => hs_le_one (j + 1)) one_pos hy_shift
  have hDs_next : Tendsto (fun j : ℕ => (nidx j : ℝ) * pgfDefect ν (s (j + 1))) atTop (𝓝 1) := by
    simpa using hDs_next_raw
  have hDratio : Tendsto (fun j : ℕ => pgfDefect ν (pgfIterateSurvival ν (j + 1)) / pgfDefect ν
    (pgfIterateSurvival ν j)) atTop (𝓝 1) := by
    have hdiv : Tendsto (fun j : ℕ => ((nidx j : ℝ) * pgfDefect ν (s (j + 1))) / ((nidx j : ℝ) *
      pgfDefect ν (s j))) atTop (𝓝 1) := by
      have h := hDs_next.div hDs one_ne_zero
      rw [div_one] at h; refine h.congr fun j => ?_; rfl
    refine hdiv.congr' ?_
    filter_upwards [hnidx_tendsto.eventually_gt_atTop 0] with j hj
    have hnz : (nidx j : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hj)
    have hDpos := (pgfDefect_pos ν hcrit h1 ⟨hs_pos j, hs_le_one j⟩).ne'
    have hs_eq : pgfIterateSurvival ν j = s j := rfl
    have hs_eq' : pgfIterateSurvival ν (j + 1) = s (j + 1) := rfl
    rw [hs_eq, hs_eq']; field_simp [hnz, hDpos]
  have hiter := pgfDefect_iterate_asymptotic hα hcrit h1 hDvar hDratio
  have hiter_s : Tendsto (fun j : ℕ => (j : ℝ) * pgfDefect ν (s j) / s j) atTop (𝓝 (1 / (α - 1))) :=
    by
    simpa only [s] using hiter
  have hk_tendsto : Tendsto k atTop atTop := by
    have hprod_k := hndivB.atTop_mul_pos hδ hk
    have hk_real : Tendsto (fun n : ℕ => (k n : ℝ)) atTop atTop := by
      refine hprod_k.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hn)
      have hBn := (hB n).ne'
      field_simp [hnR, hBn]
    exact (tendsto_natCast_atTop_iff (R := ℝ)).1 hk_real
  have hiter_k : Tendsto (fun n : ℕ => (k n : ℝ) * pgfDefect ν (s (k n)) / s (k n)) atTop (𝓝 (1 / (α
    - 1))) :=
    hiter_s.comp hk_tendsto
  have hiter_k' : Tendsto (fun n : ℕ => (k n : ℝ) * pgfDefect ν (pgfIterateSurvival ν (k n)) /
    pgfIterateSurvival ν (k n)) atTop (𝓝 (1 / (α - 1))) := by
    simpa only [s] using hiter_k
  have ht := pgfDefect_iterate_final hα hcrit hB hBtop hδ hDlim hiter_k' hk_tendsto hk
  simpa only [pgfIterateSurvival] using ht
end TauCeti.Probability
