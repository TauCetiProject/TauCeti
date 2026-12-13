/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.Topology

import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Log-slope characterization of convergence in the J1 topology

Convergence of half-line càdlàg paths is characterized by time changes whose log-slopes tend to
zero and whose state-coordinate discrepancies tend to zero uniformly on each bounded horizon.
The theorem holds for an arbitrary filter and for paths valued in an extended pseudometric space.
It isolates Ethier and Kurtz's intermediate criterion, before their separate construction of time
changes with globally small displacement.

The arbitrary-filter reverse implication uses dominated convergence on a countably generated
auxiliary filter coarser than the given one; the theorem adds neither a countable-generation
hypothesis on the index filter nor a metrizability hypothesis on the state space.

## Main declarations

* `TauCeti.Cadlag.tendsto_iff_exists_logSlope`: the log-slope and bounded-horizon criterion.

## References

* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley,
  1986, Chapter 3, Proposition 5.3(a)–(b), Remark 5.4, and (5.15)–(5.16), p. 119. The global
  displacement construction beginning with (5.17)–(5.18) on p. 120 is outside this module.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Cadlag

variable {E ι : Type*}

private theorem stoppedEDist_le_of_uIcc_edist_le [PseudoEMetricSpace E]
    {x y : Cadlag E} {clock : ℝ≥0 ≃o ℝ≥0} {u : ℝ≥0} {c d : ℝ≥0∞}
    (hy : ∀ r ∈ uIcc u (clock.symm u), edist (y r) (y u) ≤ c)
    (hx : ∀ s ≤ clock.symm u, edist (x (clock s)) (y s) ≤ d) :
    stoppedEDist y x clock u ≤ min 1 (c + c + d) := by
  rw [stoppedEDist_le_iff]
  intro t
  let v := clock.symm u
  let a := min t u
  let b := min t v
  have hclock : min (clock t) u = clock b := by
    change min (clock t) u = clock (min t (clock.symm u))
    simpa only [clock.apply_symm_apply] using
      (clock.monotone.map_min (a := t) (b := clock.symm u)).symm
  rw [hclock]
  by_cases hab : a = b
  · refine min_le_min_left 1 ?_
    change edist (y a) (x (clock b)) ≤ c + c + d
    rw [hab, edist_comm]
    refine (hx b (min_le_right _ _)).trans ?_
    calc
      d = 0 + 0 + d := by simp
      _ ≤ c + c + d := add_le_add (add_le_add bot_le bot_le) le_rfl
  have hmin : min u v ≤ t := by
    by_contra! ht
    apply hab
    simp [a, b, min_eq_left (lt_min_iff.1 ht).1.le, min_eq_left (lt_min_iff.1 ht).2.le]
  have ha : a ∈ uIcc u v := by
    change min u v ≤ a ∧ a ≤ max u v
    exact ⟨le_min hmin (min_le_left _ _),
      (min_le_right _ _).trans (le_max_left _ _)⟩
  have hb : b ∈ uIcc u v := by
    change min u v ≤ b ∧ b ≤ max u v
    exact ⟨le_min hmin (min_le_right _ _),
      (min_le_right _ _).trans (le_max_right _ _)⟩
  refine min_le_min_left 1 ((edist_triangle _ (y u) _).trans ?_)
  calc
    edist (y a) (y u) + edist (y u) (x (clock b)) ≤
        c + edist (y u) (x (clock b)) := add_le_add (hy a ha) le_rfl
    _ ≤ c + (edist (y u) (y b) + d) := add_le_add le_rfl
      ((edist_triangle (y u) (y b) (x (clock b))).trans
        (add_le_add le_rfl ((edist_comm _ _).trans_le (hx b (min_le_right _ _)))))
    _ ≤ c + (c + d) := add_le_add le_rfl (add_le_add
      ((edist_comm _ _).trans_le (hy b hb)) le_rfl)
    _ = c + c + d := (add_assoc _ _ _).symm

private theorem tendsto_stoppedEDist_of_continuousAt [PseudoEMetricSpace E]
    {l : Filter ι} {x : ι → Cadlag E} {y : Cadlag E} {clocks : ι → ℝ≥0 ≃o ℝ≥0}
    (hlog : Tendsto (fun i ↦ (clocks i).logSlope) l (𝓝 0))
    (hstate : ∀ T : ℝ≥0, Tendsto
      (fun i ↦ ⨆ t ∈ Iic T, edist (x i (clocks i t)) (y t)) l (𝓝 0))
    {u : ℝ≥0} (hu : ContinuousAt y u) :
    Tendsto (fun i ↦ stoppedEDist y (x i) (clocks i) u) l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hthird : 0 < ε / 3 := ENNReal.div_pos hε.ne' (by norm_num)
  have hU : {r : ℝ≥0 | edist (y r) (y u) < ε / 3 ∧ r < u + 1} ∈ 𝓝 u :=
    Filter.mem_of_superset (Filter.inter_mem
      (hu.preimage_mem_nhds (Metric.eball_mem_nhds _ hthird))
      (Iio_mem_nhds (lt_add_one u))) fun _ hr ↦ ⟨Metric.mem_eball.1 hr.1, hr.2⟩
  obtain ⟨a, b, huab, hab_nhds, habU⟩ := exists_Icc_mem_subset_of_mem_nhds hU
  obtain ⟨c, hc, hcU⟩ := OrderIso.exists_forall_logSlope_lt_apply_mem u hab_nhds
  have hevent_log : ∀ᶠ i in l, (clocks i).symm u ∈ Icc a b := by
    filter_upwards [hlog.eventually_lt_const hc] with i hi
    exact hcU (clocks i).symm (by simpa using hi)
  have hevent_state : ∀ᶠ i in l,
      (⨆ t ∈ Iic (u + 1), edist (x i (clocks i t)) (y t)) < ε / 3 :=
    (hstate (u + 1)).eventually_lt_const hthird
  filter_upwards [hevent_log, hevent_state] with i hi hsi
  have hab : a ≤ b := huab.1.trans huab.2
  have huab' : u ∈ uIcc a b := by rwa [uIcc_of_le hab]
  have hi' : (clocks i).symm u ∈ uIcc a b := by rwa [uIcc_of_le hab]
  have hvU : uIcc u ((clocks i).symm u) ⊆ {r | edist (y r) (y u) < ε / 3 ∧ r < u + 1} :=
    (uIcc_subset_uIcc huab' hi').trans (by simpa only [uIcc_of_le hab] using habU)
  have hv : (clocks i).symm u ≤ u + 1 := (hvU (right_mem_uIcc)).2.le
  calc
    stoppedEDist y (x i) (clocks i) u ≤ min 1 (ε / 3 + ε / 3 +
        ⨆ t ∈ Iic (u + 1), edist (x i (clocks i t)) (y t)) :=
      stoppedEDist_le_of_uIcc_edist_le
        (fun r hr ↦ (hvU hr).1.le)
        (fun s hs ↦ (le_iSup_of_le s (le_iSup_of_le (mem_Iic.2 (hs.trans hv)) le_rfl)))
    _ ≤ ε / 3 + ε / 3 + (⨆ t ∈ Iic (u + 1), edist (x i (clocks i t)) (y t)) :=
      min_le_right _ _
    _ ≤ ε / 3 + ε / 3 + ε / 3 := add_le_add_right hsi.le _
    _ = ε := ENNReal.add_thirds ε

private theorem ae_tendsto_stoppedEDist [PseudoEMetricSpace E]
    {l : Filter ι} {x : ι → Cadlag E} {y : Cadlag E} {clocks : ι → ℝ≥0 ≃o ℝ≥0}
    (hlog : Tendsto (fun i ↦ (clocks i).logSlope) l (𝓝 0))
    (hstate : ∀ T : ℝ≥0, Tendsto
      (fun i ↦ ⨆ t ∈ Iic T, edist (x i (clocks i t)) (y t)) l (𝓝 0)) :
    ∀ᵐ u : ℝ ∂volume.restrict (Ioi 0), Tendsto (fun i ↦
      ENNReal.ofReal (Real.exp (-u)) * stoppedEDist y (x i) (clocks i) u.toNNReal) l (𝓝 0) := by
  have hbad : {u : ℝ≥0 | ¬ContinuousAt y u}.Countable := by
    let _ := TopologicalSpace.pseudoMetrizableSpacePseudoMetric E
    refine y.countable_setOf_jumpSize_pos.mono fun u hu ↦ ?_
    exact lt_of_le_of_ne (y.jumpSize_nonneg u)
      (Ne.symm fun hzero ↦ hu ((y.jumpSize_eq_zero_iff u).1 hzero))
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [(hbad.image (fun u : ℝ≥0 ↦ (u : ℝ))).ae_notMem volume] with u hu
  intro hu0
  have huc : ContinuousAt y u.toNNReal := by
    by_contra hnot
    exact hu ⟨u.toNNReal, hnot, Real.coe_toNNReal u hu0.le⟩
  simpa using ENNReal.Tendsto.const_mul
    (tendsto_stoppedEDist_of_continuousAt hlog hstate huc)
    (Or.inr ENNReal.ofReal_ne_top)

private theorem tendsto_j1EDist_of_logSlope [PseudoEMetricSpace E]
    {l : Filter ι} {x : ι → Cadlag E} {y : Cadlag E} {clocks : ι → ℝ≥0 ≃o ℝ≥0}
    (hlog : Tendsto (fun i ↦ (clocks i).logSlope) l (𝓝 0))
    (hstate : ∀ T : ℝ≥0, Tendsto
      (fun i ↦ ⨆ t ∈ Iic T, edist (x i (clocks i t)) (y t)) l (𝓝 0)) :
    Tendsto (fun i ↦ j1EDist y (x i)) l (𝓝 0) := by
  let R := fun i T ↦ ⨆ t ∈ Iic T, edist (x i (clocks i t)) (y t)
  let k := comap (fun i ↦ (clocks i).logSlope) (𝓝 0) ⊓
    ⨅ n : ℕ, comap (fun i ↦ R i (n : ℝ≥0)) (𝓝 0)
  have hlk : l ≤ k := le_inf (map_le_iff_le_comap.1 hlog)
    (le_iInf fun n ↦ map_le_iff_le_comap.1 (hstate n))
  have hklog : Tendsto (fun i ↦ (clocks i).logSlope) k (𝓝 0) :=
    tendsto_comap.mono_left inf_le_left
  have hkn (n : ℕ) : Tendsto (fun i ↦ R i (n : ℝ≥0)) k (𝓝 0) :=
    tendsto_comap.mono_left (inf_le_right.trans (iInf_le _ n))
  have hkstate : ∀ T : ℝ≥0, Tendsto (fun i ↦ R i T) k (𝓝 0) := by
    intro T
    obtain ⟨n, hn⟩ := exists_nat_ge (T : ℝ)
    have hTn : T ≤ (n : ℝ≥0) := by exact_mod_cast hn
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    filter_upwards [(hkn n).eventually_lt_const hε] with i hi
    refine (iSup_le fun t ↦ iSup_le fun ht ↦ ?_).trans hi.le
    exact le_iSup_of_le t (le_iSup_of_le (mem_Iic.2 ((mem_Iic.1 ht).trans hTn)) le_rfl)
  let _ : k.IsCountablyGenerated := by
    dsimp only [k]
    infer_instance
  have hint : Tendsto (fun i ↦ ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u)) *
      stoppedEDist y (x i) (clocks i) u.toNNReal) k (𝓝 0) := by
    have h := tendsto_lintegral_filter_of_dominated_convergence
      (μ := volume.restrict (Ioi (0 : ℝ))) (f := fun _ ↦ 0)
      (fun u ↦ ENNReal.ofReal (Real.exp (-u)))
      (Eventually.of_forall fun i ↦ (by fun_prop :
        Measurable fun u : ℝ ↦ ENNReal.ofReal (Real.exp (-u))).mul
          (measurable_stoppedEDist y (x i) (clocks i)))
      (Eventually.of_forall fun i ↦ Eventually.of_forall fun u ↦ by
        simpa using mul_le_mul_right (stoppedEDist_le_one y (x i) (clocks i) u.toNNReal)
          (ENNReal.ofReal (Real.exp (-u))))
      (by
        rw [show (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u))) = 1 by
          simpa using TauCeti.lintegral_Ioi_ofReal_exp_neg_mul one_pos]
        exact ENNReal.one_ne_top) (ae_tendsto_stoppedEDist hklog hkstate)
    simpa using h
  have hkmax : Tendsto (fun i ↦ max (clocks i).logSlope
      (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u)) *
        stoppedEDist y (x i) (clocks i) u.toNNReal)) k (𝓝 0) := by
    simpa using hklog.max hint
  have hk : Tendsto (fun i ↦ j1EDist y (x i)) k (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    filter_upwards [hkmax.eventually_lt_const hε] with i hi
    exact ((j1EDist_le y (x i) (clocks i)).trans_lt hi).le
  exact hk.mono_left hlk

private theorem stateDiscrepancy_le_of_clock_lt [PseudoEMetricSpace E]
    {x y : Cadlag E} {clock : ℝ≥0 ≃o ℝ≥0} {T : ℝ≥0} {ε : ℝ≥0∞}
    (hclock : clock T < T + 1)
    (hint : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u)) *
      stoppedEDist y x clock u.toNNReal < ENNReal.ofReal (Real.exp (-((T : ℝ) + 1 + 1))) *
        min 1 ε) :
    (⨆ t ∈ Iic T, edist (x (clock t)) (y t)) ≤ ε := by
  let a : ℝ := (T : ℝ) + 1
  have ha : 0 ≤ a := by positivity
  -- Adapted from the weighted lower-bound argument in the private
  -- `J1EDist.exists_mem_Ioo_stoppedEDist_lt`; no interval-extraction lemma is exported.
  obtain ⟨u, hu, hstop⟩ : ∃ u ∈ Ioo a (a + 1),
      stoppedEDist y x clock u.toNNReal < min 1 ε := by
    by_contra! hall
    refine hint.not_ge ?_
    calc ENNReal.ofReal (Real.exp (-(a + 1))) * min 1 ε
        = ∫⁻ _ in Ioo a (a + 1), ENNReal.ofReal (Real.exp (-(a + 1))) * min 1 ε := by
          rw [setLIntegral_const, Real.volume_Ioo, add_sub_cancel_left,
            ENNReal.ofReal_one, mul_one]
      _ ≤ ∫⁻ u in Ioo a (a + 1), ENNReal.ofReal (Real.exp (-u)) *
          stoppedEDist y x clock u.toNNReal :=
        setLIntegral_mono' measurableSet_Ioo fun u hu ↦ mul_le_mul'
          (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg hu.2.le))) (hall u hu)
      _ ≤ _ := lintegral_mono_set fun u hu ↦ mem_Ioi.2 (ha.trans_lt hu.1)
  have hu0 : 0 ≤ u := ha.trans hu.1.le
  have hu1 : (T : ℝ) + 1 < u := hu.1
  have hTu : T ≤ u.toNNReal := (Real.le_toNNReal_iff_coe_le hu0).2
    ((lt_add_one (T : ℝ)).trans hu1).le
  refine iSup_le fun t ↦ iSup_le fun ht ↦ ?_
  have ht : t ≤ T := mem_Iic.1 ht
  have htu : min t u.toNNReal = t := min_eq_left (ht.trans hTu)
  have hclockT : (clock T : ℝ) < (T : ℝ) + 1 := by exact_mod_cast hclock
  have hclockt : (clock t : ℝ) ≤ (clock T : ℝ) := by exact_mod_cast clock.monotone ht
  have hclocku : clock t ≤ u.toNNReal := (Real.le_toNNReal_iff_coe_le hu0).2
    (hclockt.trans_lt (hclockT.trans hu1)).le
  have hm : min 1 (edist (y t) (x (clock t))) < min 1 ε := by
    simpa only [htu, min_eq_left hclocku] using
      (min_one_edist_le_stoppedEDist y x clock u.toNNReal t).trans_lt hstop
  rcases min_lt_iff.1 hm with hone | he
  · exact (not_lt_of_ge (min_le_left 1 ε) hone).elim
  · rw [edist_comm]
    exact he.le.trans (min_le_right 1 ε)

private theorem exists_logSlope_of_tendsto [PseudoEMetricSpace E]
    {l : Filter ι} {x : ι → Cadlag E} {y : Cadlag E}
    (h : Tendsto x l (𝓝 y)) :
    ∃ clocks : ι → ℝ≥0 ≃o ℝ≥0,
      Tendsto (fun i ↦ (clocks i).logSlope) l (𝓝 0) ∧
      ∀ T : ℝ≥0, Tendsto
        (fun i ↦ ⨆ t ∈ Iic T, edist (x i (clocks i t)) (y t)) l (𝓝 0) := by
  have hd : Tendsto (fun i ↦ j1EDist y (x i)) l (𝓝 0) := by
    simpa only [j1EDist_comm] using tendsto_iff_j1EDist_tendsto_zero.1 h
  let d := fun i ↦ j1EDist y (x i)
  have hchoice : ∀ i, ∃ clock : ℝ≥0 ≃o ℝ≥0, clock.logSlope ≤ d i + d i ∧
      (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u)) *
        stoppedEDist y (x i) clock u.toNNReal) ≤ d i + d i := by
    intro i
    by_cases hi : d i = 0
    · have hstop : ∀ u : ℝ, stoppedEDist y (x i) (OrderIso.refl ℝ≥0) u.toNNReal = 0 := by
        intro u
        apply le_antisymm _ bot_le
        rw [stoppedEDist_le_iff]
        intro t
        simp [edist_eq_zero_of_j1EDist_eq_zero hi]
      exact ⟨OrderIso.refl ℝ≥0, by simp [hi], by simp [hi, hstop]⟩
    · have hdtop : d i ≠ ∞ := ((j1EDist_le_one y (x i)).trans_lt ENNReal.one_lt_top).ne
      have hdd : d i < d i + d i := ENNReal.lt_add_right hdtop hi
      obtain ⟨clock, hlogi, hinti⟩ := j1EDist_lt_iff.1 hdd
      exact ⟨clock, hlogi.le, hinti.le⟩
  choose clocks hlogle hintle using hchoice
  have hsum : Tendsto (fun i ↦ d i + d i) l (𝓝 0) := by simpa using hd.add hd
  have hlogs : Tendsto (fun i ↦ (clocks i).logSlope) l (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    filter_upwards [hsum.eventually_lt_const hε] with i hi
    exact ((hlogle i).trans_lt hi).le
  refine ⟨clocks, hlogs, fun T ↦ ?_⟩
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨c, hc, hcU⟩ := OrderIso.exists_forall_logSlope_lt_apply_mem T
    (Iio_mem_nhds (lt_add_one T))
  have hclock : ∀ᶠ i in l, clocks i T < T + 1 := by
    filter_upwards [hlogs.eventually_lt_const hc] with i hi
    exact hcU (clocks i) hi
  have hweight : 0 < ENNReal.ofReal (Real.exp (-((T : ℝ) + 1 + 1))) * min 1 ε :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' (lt_min one_pos hε).ne'
  filter_upwards [hclock, hsum.eventually_lt_const hweight] with i hclocki hinti
  exact stateDiscrepancy_le_of_clock_lt hclocki ((hintle i).trans_lt hinti)

/-- Convergence in the half-line J1 topology is convergence after time changes with vanishing
log-slope and vanishing state discrepancy on every bounded time horizon. -/
theorem tendsto_iff_exists_logSlope [PseudoEMetricSpace E]
    {l : Filter ι} {x : ι → Cadlag E} {y : Cadlag E} :
    Tendsto x l (𝓝 y) ↔ ∃ clocks : ι → ℝ≥0 ≃o ℝ≥0,
      Tendsto (fun i ↦ (clocks i).logSlope) l (𝓝 0) ∧
      ∀ T : ℝ≥0, Tendsto
        (fun i ↦ ⨆ t ∈ Iic T, edist (x i (clocks i t)) (y t)) l (𝓝 0) := by
  constructor
  · exact exists_logSlope_of_tendsto
  · rintro ⟨clocks, hlog, hstate⟩
    rw [tendsto_iff_j1EDist_tendsto_zero]
    simpa only [j1EDist_comm] using tendsto_j1EDist_of_logSlope hlog hstate

end TauCeti.Cadlag
