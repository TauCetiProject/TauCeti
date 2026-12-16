/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.LogConvergence

import TauCeti.Data.Fin.Crossing
import TauCeti.Probability.Process.SkorokhodSpace.LogSlope.Interpolation
import TauCeti.Topology.EMetricSpace.Truncated
import TauCeti.Topology.Order.Cadlag.Jumps

/-!
# J1 convergence by uniformly small time changes

`TauCeti.Cadlag.tendsto_iff_exists_orderIso` characterizes J1 convergence on the half-line
by time changes approaching the identity uniformly on the whole half-line and aligning the
paths uniformly on bounded intervals. For sufficiency even pointwise convergence of the time
changes is enough (`TauCeti.Cadlag.tendsto_of_tendsto_orderIso`).

The log-slope criterion gives a neighborhood basis using a single bounded horizon at a time.
On such a horizon it suffices to interpolate the time changes at the endpoints of a partition
of small oscillation of the limit path. Conversely, a translation beyond a growing horizon
turns locally small displacement into globally small displacement.

## References

* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley,
  1986, Chapter 3, Proposition 5.3 and Remark 5.4, pp. 119–120.
* P. Billingsley, *Convergence of Probability Measures*, second edition, Wiley, 1999,
  §12, Lemma 1, p. 122, and Theorem 16.1, p. 168.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Cadlag

variable {E ι : Type*} [PseudoEMetricSpace E] {l : Filter ι} {x : ι → Cadlag E} {y : Cadlag E}

/-- The sets of paths admitting a time change with small global log-slope and small state
discrepancy up to a finite horizon form a J1 neighborhood basis. -/
theorem nhds_basis_logSlope (y : Cadlag E) :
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

/-- A finite grid controls the error made in replacing one clock by another. Agreement at
the cuts keeps the two readings in the same half-open cell, even at a jump. -/
private theorem exists_finset_edist_le_of_eqOn (y : Cadlag E) (T : ℝ≥0) {ε : ℝ≥0∞}
    (hε : 0 < ε) :
    ∃ F : Finset ℝ≥0, ∀ r m : ℝ≥0 ≃o ℝ≥0, EqOn m r F → ∀ t ≤ T,
      r.symm (m t) ≤ T + 1 ∧ edist (y (r.symm (m t))) (y t) ≤ ε := by
  obtain ⟨δ, -, hδ, hδε⟩ := ENNReal.lt_iff_exists_real_btwn.1 (lt_min hε one_pos)
  have hδ1 := ENNReal.ofReal_le_one.1 (hδε.le.trans (min_le_right _ _))
  obtain ⟨v, p, hp0, hpT, hp, hosc⟩ :=
    letI := PseudoEMetricSpace.truncatedPseudoMetricSpace E
    y.isCadlag.exists_partition_dist_lt (ENNReal.ofReal_pos.1 hδ) (T + 1)
  refine ⟨Finset.univ.image p, fun r m he t ht ↦ ?_⟩
  have he' (j) : m (p j) = r (p j) := he (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  obtain ⟨j, hj, hj'⟩ := Fin.exists_castSucc_le_and_lt_succ p
    (hp0.trans_le (bot_le : ⊥ ≤ t)) ((ht.trans_lt (lt_add_one T)).trans_eq hpT.symm)
  have hs : r.symm (m t) ∈ Ico (p j.castSucc) (p j.succ) := by
    rw [mem_Ico, r.le_symm_apply, r.symm_apply_lt, ← he', ← he']
    exact ⟨m.monotone hj, m.strictMono hj'⟩
  refine ⟨hs.2.le.trans ((hp.monotone (Fin.le_last _)).trans_eq hpT), ?_⟩
  exact (PseudoEMetricSpace.edist_lt_ofReal_of_truncatedPseudoMetricSpace_dist_lt hδ1
    (hosc j _ hs _ ⟨hj, hj'⟩)).le.trans (hδε.le.trans (min_le_left _ _))

/-- Pointwise convergence of the clocks to the identity suffices for J1 convergence
when the paths after time change converge uniformly on every bounded interval. -/
theorem tendsto_of_tendsto_orderIso {r : ι → ℝ≥0 ≃o ℝ≥0}
    (hr : ∀ t, Tendsto (fun i ↦ r i t) l (𝓝 t))
    (hx : ∀ T : ℝ≥0, Tendsto (fun i ↦ ⨆ t ∈ Iic T, edist (x i (r i t)) (y t)) l (𝓝 0)) :
    Tendsto x l (𝓝 y) := by
  rw [(nhds_basis_logSlope y).tendsto_right_iff]
  rintro ⟨T, ε⟩ hε
  obtain ⟨δ, hδ, hδε⟩ := exists_between hε
  obtain ⟨F, hF⟩ := exists_finset_edist_le_of_eqOn y T (ENNReal.half_pos hδ.ne')
  obtain ⟨m, hm, he⟩ := OrderIso.exists_tendsto_logSlope_eqOn (r := r) F fun t _ ↦ hr t
  filter_upwards [hm.eventually_lt_const hε,
    (hx (T + 1)).eventually_le_const (ENNReal.half_pos hδ.ne')] with i hi hxi
  refine ⟨m i, hi, lt_of_le_of_lt (iSup₂_le fun t ht ↦ ?_) hδε⟩
  obtain ⟨hs, hy⟩ := hF (r i) (m i) (he i) t ht
  have hxy : edist (x i (m i t)) (y ((r i).symm (m i t))) ≤ δ / 2 := by
    simpa only [OrderIso.apply_symm_apply] using
      (iSup₂_le_iff.1 hxi ((r i).symm (m i t)) hs)
  exact (edist_triangle _ _ _).trans ((add_le_add hxy hy).trans_eq (ENNReal.add_halves δ))

/-- **J1 convergence on the half-line.** A family converges exactly when some time changes
with globally vanishing displacement align the paths uniformly on every bounded horizon. -/
theorem tendsto_iff_exists_orderIso :
    Tendsto x l (𝓝 y) ↔ ∃ r : ι → ℝ≥0 ≃o ℝ≥0,
      Tendsto (fun i ↦ ⨆ t, edist (r i t) t) l (𝓝 0) ∧
      ∀ T : ℝ≥0, Tendsto (fun i ↦ ⨆ t ∈ Iic T, edist (x i (r i t)) (y t)) l (𝓝 0) := by
  constructor
  · intro h
    obtain ⟨r, hr, hx⟩ := tendsto_iff_exists_logSlope.1 h
    obtain ⟨m, hm, he⟩ := OrderIso.exists_tendsto_iSup_edist_eqOn_Iic
      (OrderIso.tendsto_iSup_edist_of_tendsto_logSlope hr)
    refine ⟨m, hm, fun T ↦ (hx T).congr' ?_⟩
    filter_upwards [he T] with i hi
    exact iSup_congr fun t ↦ iSup_congr fun ht ↦ by rw [hi ht]
  · rintro ⟨r, hr, hx⟩
    refine tendsto_of_tendsto_orderIso (r := r) (fun t ↦ ?_) hx
    rw [tendsto_iff_edist_tendsto_0]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
      (fun _ ↦ zero_le) fun i ↦ le_iSup (fun s ↦ edist (r i s) s) t

end TauCeti.Cadlag
