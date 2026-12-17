/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.Topology

import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Probability.Process.SkorokhodSpace.J1EDist.Bounds
import TauCeti.Probability.Process.SkorokhodSpace.LogSlope.Limit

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
* `TauCeti.Cadlag.nhds_basis_logSlope`: the corresponding J1 neighborhood basis.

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
  have hevent_log : ∀ᶠ i in l, (clocks i).symm u ∈ Icc a b :=
    (OrderIso.tendsto_symm_apply_of_tendsto_logSlope hlog u).eventually_mem hab_nhds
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
  have hbad : {u : ℝ≥0 | ¬ContinuousAt y u}.Countable :=
    y.countable_setOf_not_continuousAt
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
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hkn n)
      (Eventually.of_forall fun _ ↦ bot_le) (Eventually.of_forall fun i ↦
        biSup_mono fun t ht ↦ (mem_Iic.1 ht).trans hTn)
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
        have hexp_integral : (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u))) = 1 := by
          simpa using TauCeti.lintegral_Ioi_ofReal_exp_neg_mul one_pos
        rw [hexp_integral]
        exact ENNReal.one_ne_top) (ae_tendsto_stoppedEDist hklog hkstate)
    simpa using h
  have hkmax : Tendsto (fun i ↦ max (clocks i).logSlope
      (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u)) *
        stoppedEDist y (x i) (clocks i) u.toNNReal)) k (𝓝 0) := by
    simpa using hklog.max hint
  have hk : Tendsto (fun i ↦ j1EDist y (x i)) k (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hkmax
      (Eventually.of_forall fun _ ↦ bot_le)
      (Eventually.of_forall fun i ↦ j1EDist_le y (x i) (clocks i))
  exact hk.mono_left hlk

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
  have hlogs : Tendsto (fun i ↦ (clocks i).logSlope) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ ↦ bot_le) (Eventually.of_forall hlogle)
  refine ⟨clocks, hlogs, fun T ↦ ?_⟩
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hclock : ∀ᶠ i in l, clocks i T < T + 1 :=
    (OrderIso.tendsto_apply_of_tendsto_logSlope hlogs T).eventually_mem
      (Iio_mem_nhds (lt_add_one T))
  have hweight : 0 < ENNReal.ofReal (Real.exp (-((T : ℝ) + 1))) * min 1 ε :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' (lt_min one_pos hε).ne'
  filter_upwards [hclock, hsum.eventually_lt_const hweight] with i hclocki hinti
  exact iSup_edist_le_of_lintegral_stoppedEDist_lt (A := T + 1) (by simp) hclocki.le
    (by simpa only [NNReal.coe_add, NNReal.coe_one] using (hintle i).trans_lt hinti)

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

/-- The sets of paths admitting a time change with small global log-slope and small state
discrepancy up to a finite horizon form a J1 neighborhood basis. -/
theorem nhds_basis_logSlope [PseudoEMetricSpace E] (y : Cadlag E) :
    (𝓝 y).HasBasis (fun p : ℝ≥0 × ℝ≥0∞ ↦ 0 < p.2) fun p ↦
      {z | ∃ r : ℝ≥0 ≃o ℝ≥0, r.logSlope < p.2 ∧
        (⨆ t ∈ Iic p.1, edist (z (r t)) (y t)) < p.2} := by
  refine hasBasis_iff.2 fun U ↦ ⟨fun hU ↦ ?_, ?_⟩
  · -- Otherwise choose a counterexample on each horizon n with error below 1/n.
    by_contra! h
    have bad (n : ℕ) : ∃ (z : Cadlag E) (r : ℝ≥0 ≃o ℝ≥0), r.logSlope < (n : ℝ≥0∞)⁻¹ ∧
        (⨆ t ∈ Iic (n : ℝ≥0), edist (z (r t)) (y t)) < (n : ℝ≥0∞)⁻¹ ∧ z ∉ U := by
      obtain ⟨z, ⟨r, hr, hd⟩, hz⟩ := not_subset.1
        (h (n, (n : ℝ≥0∞)⁻¹) (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n)))
      exact ⟨z, r, hr, hd, hz⟩
    choose z r hr hd hz using bad
    have hzy : Tendsto z atTop (𝓝 y) := by
      refine tendsto_iff_exists_logSlope.2 ⟨r, ?_, fun T ↦ ?_⟩
      · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          ENNReal.tendsto_inv_nat_nhds_zero (fun _ ↦ zero_le) fun n ↦ (hr n).le
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        ENNReal.tendsto_inv_nat_nhds_zero (Eventually.of_forall fun _ ↦ zero_le) ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop T] with n hn
      exact (biSup_mono (Iic_subset_Iic.2 hn)).trans (hd n).le
    obtain ⟨n, hn⟩ := (hzy.eventually_mem hU).exists
    exact hz n hn
  · rintro ⟨⟨T, ε⟩, hε, hU⟩
    obtain ⟨r, hr, hd⟩ := tendsto_iff_exists_logSlope.1
      (tendsto_id : Tendsto (id : Cadlag E → Cadlag E) (𝓝 y) (𝓝 y))
    filter_upwards [hr.eventually_lt_const hε, (hd T).eventually_lt_const hε] with z hz hdz
    exact hU ⟨r z, hz, hdz⟩

end TauCeti.Cadlag
