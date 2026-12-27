/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.Topology
public import TauCeti.Probability.Process.SkorokhodSpace.StepPath
public import TauCeti.Topology.Order.Cadlag.Modulus
import Mathlib.Order.Interval.Set.Union
import TauCeti.Probability.Process.SkorokhodSpace.Convergence
import TauCeti.Topology.Order.Cadlag

/-!
# Checks: the càdlàg modulus `w'`

These examples compute the modulus `w'(x, δ, T)` of Ethier and Kurtz (`TauCeti.cadlagModulus`) on
explicit paths, and show that the hypotheses of its main properties cannot be dropped.

* For the unit step `1_{[1, ∞)}` and the horizon `2`, the modulus is `0` at gaps `δ < 1`, where a
  partition cuts at the jump, and `1` at gaps `δ ≥ 1`. The modulus of continuity, the largest move
  between times at most `δ` apart, is `1` for every `δ > 0`.
* For the spike `1_{[1, 1 + h)}` with `0 < h < 1` and the horizon `2`, the modulus is `0` at gaps
  `δ < h` and `1` at gaps `δ ≥ h`. For every `h > 0` it is `1` at gaps `δ ≥ 1`, since the first
  interval of a partition then contains time `1`.
* At `δ = 0` there is no gap condition, and the modulus of every càdlàg path vanishes
  (`IsCadlag.cadlagModulus_zero_eq_zero`), spikes included.
* Billingsley's variant of the modulus on the half-line (`billingsleyModulus`) partitions `[0, T)`
  exactly and frees the last gap. For the path with unit upward jumps at `1` and `3/2`, the gap
  `3/4` and the horizon `3/2`, it is `0`. Moving the second jump to any time `s ∈ (1, 3/2)` gives
  `1`, and these paths converge to the first one as `s → 3/2`, for instance along `s = 3/2 - 1/n`,
  `n > 2`. So the variant is not upper semicontinuous. The modulus `w'`, whose last interval reaches
  beyond the horizon, is `1` for all these paths, as checked in
  `TauCeti.Examples.Probability.Process.SkorokhodSpace.Compact`.
* Completeness is needed in `TauCeti.isCadlag_iff_forall_tendsto_cadlagModulus`: in `(0, 1]`, the
  function equal to `1 - t` before time `1` and to `1` afterwards (`incompletePath`) has modulus
  tending to `0` for every horizon, but no left limit at `1`.
* The horizon `T > 0` is needed in `Filter.Tendsto.limsup_cadlagModulus_le`: at the horizon `0` no
  partition qualifies, so the modulus is `∞` even for the zero path.

## References

* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986,
  Chapter 3, (6.2), p. 122, and Lemma 6.2, p. 123.
* P. Billingsley, *Convergence of Probability Measures*, second edition, Wiley, 1999, p. 123 and
  (16.9), p. 171.
-/

open Filter Metric Set TauCeti.Cadlag
open scoped ENNReal NNReal Topology

public section

namespace TauCeti.Examples.SkorokhodModulus

/-- A function with values in `[0, 1]` has modulus at most `1` at every positive horizon. -/
private theorem cadlagModulus_le_one {f : ℝ≥0 → ℝ} (hf : ∀ t, f t ∈ Icc 0 1) {δ T : ℝ≥0}
    (hT : 0 < T) : cadlagModulus f δ T ≤ 1 := by
  refine (cadlagModulus_le_ediam_range hT).trans (ediam_le ?_)
  rintro _ ⟨s, rfl⟩ _ ⟨r, rfl⟩
  rw [edist_dist, Real.dist_eq, ENNReal.ofReal_le_one, abs_sub_le_iff]
  constructor <;> linarith [(hf s).1, (hf s).2, (hf r).1, (hf r).2]

/-! ### The unit step -/

/-- **The modulus of the unit step.** For the horizon `2`, the modulus of `1_{[1, ∞)}` is `0` at
gaps `δ < 1`, where the partition `0, 1, 3` separates the two values, and `1` at gaps `δ ≥ 1`, where
the interval of a partition that starts at `0` reaches the jump. -/
theorem cadlagModulus_unitStep (δ : ℝ≥0) :
    cadlagModulus (finStepPath ![1] ![(0 : ℝ), 1]) δ 2 = if δ < 1 then 0 else 1 := by
  rw [coe_finStepPath_one]
  split_ifs with hδ
  · refine nonpos_iff_eq_zero.1 ((cadlagModulus_le (n := 2)
      (p := fun k ↦ if k = 0 then 0 else if k = 1 then 1 else 3) (by simp) (fun i hi ↦ ?_)
      (by norm_num) (by norm_num)).trans
      (iSup₂_le fun i hi ↦ ediam_image_le_iff.2 fun s hs r hr ↦ ?_))
    · interval_cases i
      · simpa using hδ
      · calc (1 : ℝ≥0) + δ < 1 + 1 := by gcongr
          _ ≤ 3 := by norm_num
    · interval_cases i
      · simp_all
      · norm_num at hs hr
        simp [not_lt.2 hs.1, not_lt.2 hr.1]
  · refine le_antisymm (cadlagModulus_le_one (fun t ↦ ?_) two_pos)
      (le_cadlagModulus_of_le_edist (a := 0) (b := 1) two_pos zero_le
        (by simpa using not_lt.1 hδ) (fun s hs ↦ (not_lt_zero hs).elim) (by simp [edist_dist]))
    split_ifs <;> simp

/-- The modulus of continuity of the unit step, the largest move between times at most `δ` apart, is
`1` for every `δ > 0`: unlike `w'`, it does not tolerate the jump. -/
theorem iSup_edist_unitStep {δ : ℝ≥0} (hδ : 0 < δ) :
    ⨆ (s : ℝ≥0) (r : ℝ≥0) (_ : s ≤ r) (_ : r ≤ s + δ),
      edist (finStepPath ![1] ![(0 : ℝ), 1] s) (finStepPath ![1] ![(0 : ℝ), 1] r) = 1 := by
  rw [coe_finStepPath_one]
  refine le_antisymm (iSup₂_le fun s r ↦ iSup₂_le fun _ _ ↦ ?_) ?_
  · dsimp only
    split_ifs <;> simp [edist_dist]
  · refine le_iSup₂_of_le (1 - δ) 1 (le_iSup₂_of_le tsub_le_self le_tsub_add ?_)
    simp [tsub_lt_self one_pos hδ, edist_dist]

/-! ### Spikes -/

/-- **The modulus of a short spike.** For `0 < h < 1` and the horizon `2`, the modulus of the spike
`1_{[1, 1 + h)}` is `0` at gaps `δ < h`, where the partition `0, 1, 1 + h, 3` separates the values,
and `1` at gaps `δ ≥ h`, where the interval of a partition that contains `1` either starts before
`1` or reaches `1 + h`. -/
theorem cadlagModulus_spike {h : ℝ≥0} (h0 : 0 < h) (h1 : h < 1) (δ : ℝ≥0) :
    cadlagModulus (finStepPath ![1, 1 + h] ![(0 : ℝ), 1, 0]) δ 2 = if δ < h then 0 else 1 := by
  rw [coe_finStepPath_two le_self_add]
  split_ifs with hδ
  · refine nonpos_iff_eq_zero.1 ((cadlagModulus_le (n := 3)
      (p := fun k ↦ if k = 0 then 0 else if k = 1 then 1 else if k = 2 then 1 + h else 3)
      (by simp) (fun i hi ↦ ?_) ?_ (by norm_num)).trans
      (iSup₂_le fun i hi ↦ ediam_image_le_iff.2 fun s hs r hr ↦ ?_))
    · interval_cases i
      · simpa using hδ.trans h1
      · simpa using hδ
      · calc (1 : ℝ≥0) + h + δ < 1 + 1 + 1 := by gcongr; exact hδ.trans h1
          _ = 3 := by norm_num
    · calc (1 : ℝ≥0) + h < 1 + 1 := by gcongr
        _ = 2 := one_add_one_eq_two
    · interval_cases i
      · simp_all
      · norm_num at hs hr
        simp [not_lt.2 hs.1, not_lt.2 hr.1, hs.2, hr.2]
      · norm_num at hs hr
        simp [not_lt.2 (le_self_add.trans hs.1), not_lt.2 (le_self_add.trans hr.1),
          not_lt.2 hs.1, not_lt.2 hr.1]
  · refine le_antisymm (cadlagModulus_le_one (fun t ↦ ?_) two_pos)
      (le_cadlagModulus_of_le_edist (a := 1) (b := 1 + h) one_lt_two le_self_add
        (by gcongr; exact not_lt.1 hδ) (fun s hs ↦ ⟨s, ⟨le_rfl, hs⟩, ?_⟩) ?_)
    · split_ifs <;> simp
    · simp [hs, h0, edist_dist]
    · simp [h0, edist_dist]

/-- **A spike of any length at gaps `δ ≥ 1`.** For every `h > 0`, the modulus of the spike
`1_{[1, 1 + h)}` for the horizon `2` is `1` at gaps `δ ≥ 1`: the interval of a partition that starts
at `0` reaches time `1`. For `h ≥ 1` this is the whole range of gaps `δ ≥ 1` at which the modulus is
positive. -/
theorem cadlagModulus_spike_of_one_le {h δ : ℝ≥0} (h0 : 0 < h) (hδ : 1 ≤ δ) :
    cadlagModulus (finStepPath ![1, 1 + h] ![(0 : ℝ), 1, 0]) δ 2 = 1 := by
  rw [coe_finStepPath_two le_self_add]
  refine le_antisymm (cadlagModulus_le_one (fun t ↦ ?_) two_pos)
    (le_cadlagModulus_of_le_edist (a := 0) (b := 1) two_pos zero_le (by simpa using hδ)
      (fun s hs ↦ (not_lt_zero hs).elim) (by simp [h0, edist_dist]))
  split_ifs <;> simp

/-- **Without the gap condition the modulus does not see jumps.** At the gap `δ = 0`, the modulus of
every spike `1_{[1, 1 + h)}`, `h > 0`, vanishes, as for every càdlàg path. -/
example {h : ℝ≥0} : cadlagModulus (finStepPath ![1, 1 + h] ![(0 : ℝ), 1, 0]) 0 2 = 0 :=
  (finStepPath _ _).isCadlag.cadlagModulus_zero_eq_zero two_pos

/-! ### Billingsley's variant of the modulus -/

/-- **Billingsley's modulus on the half-line** (Billingsley, (16.9), p. 171): the infimum, over the
partitions `0 = p 0 < p 1 < ⋯ < p n = T` all of whose gaps except the last exceed `δ`, of the
largest diameter of a set of values `f '' [p i, p (i + 1))`. Unlike `TauCeti.cadlagModulus`, the
partition ends exactly at `T`, and its last gap may be short. -/
noncomputable def billingsleyModulus {E : Type*} [PseudoEMetricSpace E] (f : ℝ≥0 → E)
    (δ T : ℝ≥0) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (p : ℕ → ℝ≥0) (_ : p 0 = 0) (_ : ∀ i < n, p i < p (i + 1))
    (_ : ∀ i < n - 1, p i + δ < p (i + 1)) (_ : p n = T),
    ⨆ i < n, ediam (f '' Ico (p i) (p (i + 1)))

/-- With unit upward jumps at `1` and `3/2`, the partition `0, 1, 3/2` separates the values, since
its last gap `1/2` is free. So Billingsley's modulus for the gap `3/4` and the horizon `3/2` is
`0`. -/
theorem billingsleyModulus_twoJumps :
    billingsleyModulus (finStepPath ![1, 3 / 2] ![(0 : ℝ), 1, 2]) (3 / 4) (3 / 2) = 0 := by
  rw [coe_finStepPath_two (show (1 : ℝ≥0) < 3 / 2 by norm_num).le]
  refine nonpos_iff_eq_zero.1 <| iInf_le_of_le 2 <|
    iInf_le_of_le (fun k ↦ if k = 0 then 0 else if k = 1 then 1 else 3 / 2) <|
    iInf_le_of_le (by simp) <| iInf_le_of_le (fun i hi ↦ ?_) <| iInf_le_of_le (fun i hi ↦ ?_) <|
    iInf_le_of_le (by simp) <| iSup₂_le fun i hi ↦ ediam_image_le_iff.2 fun s hs r hr ↦ ?_
  · interval_cases i <;> norm_num
  · obtain rfl : i = 0 := by omega
    norm_num
  · interval_cases i
    · simp_all
    · norm_num at hs hr
      simp [not_lt.2 hs.1, not_lt.2 hr.1, hs.2, hr.2]

/-- With unit upward jumps at `1` and at `s ∈ (1, 3/2)`, Billingsley's modulus for the gap `3/4` and
the horizon `3/2` is `1`. The cell of a partition that contains `1` must start at `1` and end by
`s`; it is not the last cell, since `s < 3/2`, so it is longer than `3/4`, which is impossible. -/
theorem billingsleyModulus_twoJumps_of_mem_Ioo {s : ℝ≥0} (hs : s ∈ Ioo 1 (3 / 2)) :
    billingsleyModulus (finStepPath ![1, s] ![(0 : ℝ), 1, 2]) (3 / 4) (3 / 2) = 1 := by
  rw [coe_finStepPath_two hs.1.le]
  set x : ℝ≥0 → ℝ := fun t ↦ if t < 1 then 0 else if t < s then 1 else 2
  refine le_antisymm ?_ ?_
  · refine iInf_le_of_le 2 <|
      iInf_le_of_le (fun k ↦ if k = 0 then 0 else if k = 1 then 1 else 3 / 2) <|
      iInf_le_of_le (by simp) <| iInf_le_of_le (fun i hi ↦ ?_) <| iInf_le_of_le (fun i hi ↦ ?_) <|
      iInf_le_of_le (by simp) <| iSup₂_le fun i hi ↦ ediam_image_le_iff.2 fun t ht r hr ↦ ?_
    · interval_cases i <;> norm_num
    · obtain rfl : i = 0 := by omega
      norm_num
    · interval_cases i
      · simp_all [x]
      · norm_num at ht hr
        simp only [x, not_lt.2 ht.1, not_lt.2 hr.1, ite_false]
        split_ifs <;> norm_num [edist_dist, Real.dist_eq]
  · simp only [billingsleyModulus, le_iInf_iff]
    intro n p hp0 _ hgap hpn
    by_contra hlt
    rw [not_le] at hlt
    -- Values in a common cell are less than `1` apart.
    have hosc {i : ℕ} (hi : i < n) {t r : ℝ≥0} (ht : t ∈ Ico (p i) (p (i + 1)))
        (hr : r ∈ Ico (p i) (p (i + 1))) : edist (x t) (x r) < 1 :=
      (edist_le_ediam_of_mem (mem_image_of_mem x ht) (mem_image_of_mem x hr)).trans_lt <|
        (le_iSup₂_of_le (f := fun j (_ : j < n) ↦ ediam (x '' Ico (p j) (p (j + 1)))) i hi
          le_rfl).trans_lt hlt
    -- The cell `[p i, p (i + 1))` that contains `1`.
    obtain ⟨i, hin, hi⟩ := mem_iUnion₂.1 <|
      Ico_subset_biUnion_Ico n p ⟨hp0 ▸ zero_le, (show (1 : ℝ≥0) < 3 / 2 by norm_num).trans_eq
        hpn.symm⟩
    rw [Finset.mem_range] at hin
    have hx1 : x 1 = 1 := by simp [x, hs.1]
    -- It starts at `1`, since the values before `1` are `0`.
    have hpi : p i = 1 := by
      refine hi.1.antisymm (not_lt.1 fun hlt' ↦ (hosc hin ⟨le_rfl, hlt'.trans hi.2⟩ hi).not_ge ?_)
      simp [x, hx1, hlt', edist_dist]
    -- It ends by `s`, since the value at `s` is `2`.
    have hps : p (i + 1) ≤ s := not_lt.1 fun hlt' ↦
      (hosc hin hi ⟨hpi ▸ hs.1.le, hlt'⟩).not_ge
        (by norm_num [x, hx1, not_lt.2 hs.1.le, edist_dist, Real.dist_eq])
    -- So it is not the last cell, and it is longer than `3/4`.
    have hin' : i < n - 1 := by
      refine Nat.lt_sub_of_add_lt (lt_of_le_of_ne hin fun heq ↦ ?_)
      rw [heq, hpn] at hps
      exact hps.not_gt hs.2
    have := (hgap i hin').trans_le hps
    rw [hpi] at this
    exact this.not_ge (hs.2.trans (by norm_num : (3 / 2 : ℝ≥0) < 1 + 3 / 4)).le

/-- The paths with unit upward jumps at `1` and at `s` converge to the one with jumps at `1` and
`3/2` as `s → 3/2`. -/
theorem tendsto_twoJumps :
    Tendsto (fun s ↦ finStepPath ![1, s] ![(0 : ℝ), 1, 2]) (𝓝 (3 / 2))
      (𝓝 (finStepPath ![1, 3 / 2] ![(0 : ℝ), 1, 2])) := by
  have hr : Tendsto (fun s : ℝ≥0 ↦ ![1, s]) (𝓝 (3 / 2)) (𝓝 ![1, 3 / 2]) :=
    tendsto_pi_nhds.2 fun j ↦ by
      fin_cases j
      · simp
      · exact tendsto_id
  refine (continuousAt_finStepPath (r := ![1, 3 / 2]) (fun j ↦ ?_) (fun j k hjk ↦ ?_)
    ![(0 : ℝ), 1, 2]).tendsto.comp (hr.prodMk_nhds tendsto_const_nhds)
  · fin_cases j <;> norm_num
  · fin_cases j <;> fin_cases k <;> first | rfl | norm_num at hjk

/-- **Billingsley's modulus is not upper semicontinuous.** At the path with unit upward jumps at `1`
and `3/2`, the gap `3/4` and the horizon `3/2`, it is `0`, while it is `1` at the paths with the
second jump moved to any `s ∈ (1, 3/2)`, which converge to that path. -/
theorem not_upperSemicontinuousAt_billingsleyModulus :
    ¬UpperSemicontinuousAt (fun x : Cadlag ℝ ↦ billingsleyModulus x (3 / 4) (3 / 2))
      (finStepPath ![1, 3 / 2] ![(0 : ℝ), 1, 2]) := fun h ↦ by
  have : (𝓝[<] (3 / 2 : ℝ≥0)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, by norm_num⟩
  have hev := (tendsto_twoJumps.mono_left (nhdsWithin_le_nhds (s := Iio (3 / 2)))).eventually
    (h 1 (by simp only [billingsleyModulus_twoJumps, zero_lt_one]))
  obtain ⟨s, hs, hs'⟩ := (hev.and (Ioo_mem_nhdsLT (show (1 : ℝ≥0) < 3 / 2 by norm_num))).exists
  exact hs.ne (billingsleyModulus_twoJumps_of_mem_Ioo hs')

/-! ### Completeness in the characterization of càdlàg functions -/

/-- The function with values in `(0, 1]` equal to `1 - t` before time `1` and to `1` afterwards.
Its left limit at `1` would be `0`, which is not in `(0, 1]`. -/
noncomputable def incompletePath (t : ℝ≥0) : Ioc (0 : ℝ) 1 :=
  if ht : t < 1 then ⟨1 - t, sub_pos.2 (mod_cast ht), sub_le_self _ t.coe_nonneg⟩
  else ⟨1, one_pos, le_rfl⟩

/-- Read in `ℝ`, `incompletePath t` is `1 - t` for `t < 1` and `1` otherwise. -/
theorem coe_incompletePath (t : ℝ≥0) :
    (incompletePath t : ℝ) = if t < 1 then 1 - (t : ℝ) else 1 := by
  unfold incompletePath
  split_ifs <;> rfl

/-- Read in `ℝ`, `incompletePath` is càdlàg, with left limit `0` at `1`. -/
theorem isCadlag_coe_incompletePath : IsCadlag fun t ↦ (incompletePath t : ℝ) := by
  have hc : Continuous fun t : ℝ≥0 ↦ 1 - min (t : ℝ) 1 := by fun_prop
  convert hc.isCadlag.add (isCadlag_ite_le (1 : ℝ≥0) (1 : ℝ) 0) using 1
  ext t
  rw [coe_incompletePath, Pi.add_apply]
  by_cases ht : t < 1
  · have ht' : (t : ℝ) < 1 := mod_cast ht
    simp [ht, not_le.2 ht, min_eq_left ht'.le]
  · simp [ht, not_lt.1 ht]

/-- **Completeness cannot be dropped in the characterization of càdlàg functions by their modulus.**
In the incomplete space `(0, 1]`, the modulus of `incompletePath` tends to `0` for every horizon
`T > 0`, but `incompletePath` is not càdlàg. -/
theorem tendsto_cadlagModulus_incompletePath_and_not_isCadlag :
    (∀ T : ℝ≥0, 0 < T → Tendsto (fun δ ↦ cadlagModulus incompletePath δ T) (𝓝 0) (𝓝 0)) ∧
      ¬IsCadlag incompletePath := by
  refine ⟨fun T hT ↦ ?_, fun h ↦ ?_⟩
  · refine (isCadlag_coe_incompletePath.tendsto_cadlagModulus hT).congr fun δ ↦ ?_
    exact isometry_subtypeVal.cadlagModulus_comp incompletePath δ T
  · have : (𝓝[<] (1 : ℝ≥0)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, one_pos⟩
    obtain ⟨l, hl⟩ := h.tendsto_nhdsLT 1
    have h0 : Tendsto (fun t ↦ (incompletePath t : ℝ)) (𝓝[<] 1) (𝓝 0) := by
      have hc : Tendsto (fun t : ℝ≥0 ↦ 1 - (t : ℝ)) (𝓝 1) (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (NNReal.continuous_coe.tendsto 1)
      refine (hc.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp [coe_incompletePath, mem_Iio.1 ht]
    exact l.property.1.ne' (tendsto_nhds_unique ((continuous_subtypeVal.tendsto l).comp hl) h0)

/-! ### The horizon `T > 0` -/

/-- **The horizon must be positive in the upper bound of the modulus along convergent paths.** For
the constant sequence of zero paths, the upper limit of the moduli at the horizon `0` is `∞`, since
no partition qualifies, while the modulus of the limit at the horizon `1` is `0`. -/
example : limsup (fun _ : ℕ ↦ cadlagModulus (const (0 : ℝ)) 1 0) atTop = ∞ ∧
    cadlagModulus (const (0 : ℝ)) 1 1 = 0 := by
  simp [cadlagModulus_const]

end TauCeti.Examples.SkorokhodModulus
