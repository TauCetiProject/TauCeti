/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.Absorbed
public import TauCeti.Probability.Process.SkorokhodSpace.Scaling

import TauCeti.MeasureTheory.Measure.Interval

/-!
# Separation from zero for self-similar Markov processes

An absorbed self-similar strong Markov family has regular paths almost surely. In particular,
its lifetime, defined as the limit of entrances below positive levels tending to zero, is the
first time the path hits zero. This holds for any real clock power.

The proof restarts at the first entrance below `1 / (n + 1)`. The probability of a positive value
above `ε` at the lifetime is bounded by the tail probability above `(n + 1) * ε` for the value
at the lifetime under the law from one. This tail tends to zero, and absorption gives the zero
tail of the path. For the classical treatment of the boundary at zero, see Lamperti,
*Semi-stable Markov processes. I*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 22 (1972),
205–225, §§2–3.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Cadlag

/-- The value at the lifetime, with value zero when the lifetime is infinite. -/
private noncomputable def valueAtLife (w : Cadlag ℝ) : ℝ :=
  if life w = ⊤ then 0 else w (life w).toNNReal

private theorem measurable_valueAtLife : Measurable valueAtLife :=
  Measurable.ite (measurable_life (measurableSet_singleton _)) measurable_const
    (measurable_eval₂.comp (measurable_id.prodMk
      (ENNReal.measurable_toNNReal.comp measurable_life)))

private theorem valueAtLife_shift {w : Cadlag ℝ} {s : ℝ≥0}
    (hs : (s : ℝ≥0∞) < life w) :
    valueAtLife (shift s w) = valueAtLife w := by
  by_cases hw : life w = ⊤
  · simp [valueAtLife, life_shift hs, hw]
  have hle := ENNReal.toNNReal_mono hw hs.le
  simp only [ENNReal.toNNReal_coe] at hle
  simp [valueAtLife, life_shift hs, hw, ENNReal.sub_ne_top hw, add_tsub_cancel_of_le hle]

private theorem valueAtLife_scale (a : ℝ) {c : ℝ≥0} (hc : c ≠ 0) (w : Cadlag ℝ) :
    valueAtLife (scale a c w) = c * valueAtLife w := by
  have hr : c ^ a ≠ 0 := (NNReal.rpow_pos (pos_iff_ne_zero.2 hc)).ne'
  by_cases hw : life w = ⊤
  · simp [valueAtLife, life_scale a hc, hw, hr]
  · simp [valueAtLife, life_scale a hc, hw, ENNReal.mul_ne_top, ENNReal.toNNReal_mul,
      NNReal.rpow_neg, mul_comm (c ^ a) (life w).toNNReal, mul_inv_cancel_right₀ hr]

variable {P : ℝ≥0 → Measure (Cadlag ℝ)} {a : ℝ}

/-- The restart state is at most the entrance threshold. Scaling its law from one therefore
bounds the probability of a large value at the lifetime. -/
private theorem measure_valueAtLife_le_of_le_threshold (hP : IsAbsorbed P)
    (hs : IsSelfSimilar a P) {ε : ℝ} (hε : 0 < ε) (n : ℕ) {y : ℝ≥0}
    (hy : (y : ℝ) ≤ 1 / ((n : ℝ) + 1)) :
    P y {w | ε < valueAtLife w} ≤ P 1 {w | ((n : ℝ) + 1) * ε < valueAtLife w} := by
  have hB := measurableSet_lt (measurable_const (a := ε)) measurable_valueAtLife
  rcases eq_or_ne y 0 with rfl | hy₀
  · rw [hP.eq_dirac_const_zero, Measure.dirac_apply' _ hB]
    have hz : valueAtLife (const 0) = 0 := by simp [valueAtLife]
    simp [hz, hε.not_gt]
  rw [hs.eq_map_scale_one hy₀, Measure.map_apply (measurable_scale a y) hB]
  refine measure_mono fun w hw ↦ ?_
  have hw' : ε < (y : ℝ) * valueAtLife w := by
    simpa only [mem_preimage, mem_ofPred_eq, valueAtLife_scale a hy₀] using hw
  have hpos : 0 < valueAtLife w :=
    lt_of_mul_lt_mul_left (by simpa using hε.trans hw') y.coe_nonneg
  have hmul := hw'.trans_le (mul_le_mul_of_nonneg_right hy hpos.le)
  rw [div_mul_eq_mul_div, one_mul, lt_div_iff₀ (by positivity), mul_comm] at hmul
  exact hmul

/-- At a finite lifetime with value above `ε`, the entrance below a threshold smaller than `ε`
is strictly earlier than the lifetime. Restarting there preserves the value at the lifetime. -/
private theorem valueAtLife_event_subset_restart {ε : ℝ} {n : ℕ}
    (hε : 1 / ((n : ℝ) + 1) < ε) :
    {w | ε < valueAtLife w} ⊆
      {w | entrance n w < ⊤ ∧ ε < valueAtLife (shift (entrance n w).toNNReal w)} := by
  intro w hw
  have hpos : 0 < ε := (by positivity : 0 < 1 / ((n : ℝ) + 1)).trans hε
  have hw' : ε < valueAtLife w := hw
  have hlife : life w ≠ ⊤ := fun ht ↦ hpos.not_gt (by simpa [valueAtLife, ht] using hw')
  have hent := (entrance_le_life n w).trans_lt hlife.lt_top
  have hval : ε < w (life w).toNNReal := by simpa [valueAtLife, hlife] using hw'
  have hlt : entrance n w < life w := lt_of_le_of_ne (entrance_le_life n w) fun heq ↦ by
    rw [← heq] at hval
    exact (hε.trans hval).not_ge (apply_entrance_le hent.ne)
  have hcoe := ENNReal.coe_toNNReal hent.ne
  exact ⟨hent, by rwa [valueAtLife_shift (hcoe ▸ hlt)]⟩

private theorem measure_valueAtLife_le (hP : IsAbsorbed P) (hs : IsSelfSimilar a P) (x : ℝ≥0)
    {ε : ℝ} {n : ℕ} (hε : 1 / ((n : ℝ) + 1) < ε) :
    P x {w | ε < valueAtLife w} ≤ P 1 {w | ((n : ℝ) + 1) * ε < valueAtLife w} := by
  let B : Set (Cadlag ℝ) := {w | ε < valueAtLife w}
  let A : Set (Cadlag ℝ) := {w | entrance n w < ⊤}
  let q := P 1 {w | ((n : ℝ) + 1) * ε < valueAtLife w}
  have hthreshold : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have := hP.isProbabilityMeasure x
  have hB : MeasurableSet B := measurableSet_lt measurable_const measurable_valueAtLife
  have hA : MeasurableSet A := measurableSet_lt (measurable_entrance n) measurable_const
  have hrestart := hP.isStrongMarkov.measure_eq_setLIntegral x (isStoppingTime_entrance n)
    (H := univ) MeasurableSet.univ hB
  simp only [mem_univ, true_and] at hrestart
  calc
    P x B ≤ P x {w | entrance n w < ⊤ ∧ shift (entrance n w).toNNReal w ∈ B} :=
      measure_mono (valueAtLife_event_subset_restart hε)
    _ = ∫⁻ w in A, P (w (entrance n w).toNNReal).toNNReal B ∂P x := hrestart
    _ ≤ ∫⁻ _ in A, q ∂P x := by
      refine setLIntegral_mono' hA fun w hw ↦ ?_
      have hw' := apply_entrance_le (w := w) (n := n) (ne_of_lt hw)
      refine measure_valueAtLife_le_of_le_threshold hP hs (hthreshold.trans hε) n ?_
      rw [← Real.coe_toNNReal _ hthreshold.le, NNReal.coe_le_coe]
      exact Real.toNNReal_mono hw'
    _ = q * P x A := setLIntegral_const A q
    _ ≤ q * 1 := mul_le_mul_of_nonneg_left
      ((measure_mono (subset_univ A)).trans_eq measure_univ) bot_le
    _ = q := mul_one q

private theorem measure_valueAtLife_eq_zero (hP : IsAbsorbed P) (hs : IsSelfSimilar a P)
    (x : ℝ≥0) {ε : ℝ} (hε : 0 < ε) : P x {w | ε < valueAtLife w} = 0 := by
  have := hP.isProbabilityMeasure x
  have := hP.isProbabilityMeasure 1
  have hg : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * ε) atTop atTop :=
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).atTop_mul_const hε
  have htail := ((P 1).map valueAtLife).tendsto_measureReal_Ioi_atTop.comp hg
  have hsmall := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hε
  have hle : (P x).real {w | ε < valueAtLife w} ≤ 0 := by
    refine ge_of_tendsto htail ?_
    filter_upwards [hsmall] with n hn
    rw [Function.comp_apply, map_measureReal_apply measurable_valueAtLife measurableSet_Ioi]
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).2
      (measure_valueAtLife_le hP hs x hn)
  exact nonpos_iff_eq_zero.mp
    ((ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.zero_ne_top).1 hle)

/-- An absorbed self-similar strong Markov family has regular paths almost surely from every
starting point, for any real clock power. -/
theorem IsAbsorbed.ae_regular (hP : IsAbsorbed P) (hs : IsSelfSimilar a P) (x : ℝ≥0) :
    ∀ᵐ w ∂P x, Regular w := by
  have hsmall (n : ℕ) : ∀ᵐ w ∂P x, valueAtLife w ≤ 1 / ((n : ℝ) + 1) :=
    ae_iff.2 (by simpa only [not_le] using
      measure_valueAtLife_eq_zero hP hs x (by positivity : 0 < 1 / ((n : ℝ) + 1)))
  filter_upwards [ae_all_iff.2 hsmall, hP.ae_nonneg x, hP.ae_absorbed x] with w hle hnonneg habs
  refine regular_iff.2 fun t ht ↦ ?_
  have hfin := ne_top_of_le_ne_top ENNReal.coe_ne_top ht
  have hzero : w (life w).toNNReal = 0 := by
    refine le_antisymm (le_of_not_gt fun hp ↦ ?_) (hnonneg _)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hp
    exact hn.not_ge (by simpa [valueAtLife, hfin] using hle n)
  exact habs _ t (ENNReal.toNNReal_mono ENNReal.coe_ne_top ht) hzero

/-- For an absorbed self-similar strong Markov family, the lifetime almost surely equals the
first hitting time of zero. Both times are infinite on a path which never hits zero. -/
theorem IsAbsorbed.ae_life_eq_hittingAfter_zero (hP : IsAbsorbed P) (hs : IsSelfSimilar a P)
    (x : ℝ≥0) :
    ∀ᵐ w ∂P x, life w = Function.hittingAfter (fun t ↦ w t) {0} 0 := by
  filter_upwards [hP.ae_regular hs x] with w hw
  refine le_antisymm (Function.le_hittingAfter_iff.2 fun t _ ht ↦ ?_) ?_
  · exact life_le_of_apply_nonpos (le_of_eq (mem_singleton_iff.1 ht))
  · by_cases hfin : life w = ⊤
    · rw [hfin]; exact le_top
    · rw [← ENNReal.coe_toNNReal hfin]
      exact Function.hittingAfter_le_of_mem zero_le
        (mem_singleton_iff.2 (hw.apply_eq_zero (ENNReal.coe_toNNReal hfin).ge))

end TauCeti.Cadlag
