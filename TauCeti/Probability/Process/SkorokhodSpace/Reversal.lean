/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.Measurable
import TauCeti.Topology.Order.Cadlag

/-!
# Time reversal of càdlàg paths

For a càdlàg path `x` with values in a Hausdorff topological additive group and a time `t`, the
path reversed at `t` is
`reverseAt t x s = x t - x ((t - s)-)` for `s < t`, frozen at `x t` from `t` on, where `x (u-)` is
the left limit of `x` at `u` (Mathlib's `Function.leftLim`, with `x (0-) = x 0`). It reads the
increments of `x` on `[0, t]` backwards from `t`. Taking left limits, rather than values, is what
makes the reversed path right-continuous: for `x = 1_{[1, ∞)}` and `t = 2` it is `1_{[1, ∞)}`,
whereas `s ↦ x 2 - x (2 - s)` equals `1_{(1, ∞)}` on `[0, 2)`, which is not right-continuous
at `1`.

The reversed path has left limit `x t - x (t - s)` at each `0 < s ≤ t`
(`TauCeti.Cadlag.leftLim_reverseAt_of_le`), so, for commutative `E`, reversing twice at `t` gives
back `x` stopped at `t` (`TauCeti.Cadlag.reverseAt_reverseAt_apply`). The reversed path depends
only on the values of `x` on `[0, t]` (`TauCeti.Cadlag.reverseAt_congr`). The reversal is Borel
measurable jointly in the time and the path (`TauCeti.Cadlag.measurable_reverseAt₂`), for a
second-countable extended-metric state space.

Time reversal is the source of the duality between the supremum and the infimum of a Lévy process:
reversed at `t`, a Lévy path has the law of the path stopped at `t`.

## Main declarations

* `TauCeti.Cadlag.reverseAt`: the path reversed at a time.
* `TauCeti.Cadlag.reverseAt_apply_of_lt`, `TauCeti.Cadlag.reverseAt_apply_of_ge`: its values.
* `TauCeti.Cadlag.leftLim_reverseAt_of_le`, `TauCeti.Cadlag.leftLim_reverseAt_of_gt`: its left
  limits.
* `TauCeti.Cadlag.reverseAt_reverseAt_apply`: for commutative `E`, reversing twice stops the path.
* `TauCeti.Cadlag.measurable_reverseAt₂`, `TauCeti.Cadlag.measurable_reverseAt`: measurability.

## References

* T. Duquesne and J.-F. Le Gall, *Random trees, Lévy processes and spatial branching
  processes*, Astérisque 281, 2002, §1.1, p. 20.
* J. Bertoin, *Lévy Processes*, Cambridge University Press, 1996, Lemma II.2.
-/

public section

open Filter Function Set
open scoped NNReal Topology

namespace TauCeti.Cadlag

variable {E : Type*} {t s : ℝ≥0}

section Path

variable [AddGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E] [T2Space E]

/-- Before `t`, the time `t - ·` decreases strictly, so as `s' ↓ s < t` the left limit of a
càdlàg path at `t - s'` tends to its left limit at `t - s`. -/
private theorem tendsto_leftLim_tsub_nhdsGT (x : Cadlag E) (t s : ℝ≥0) :
    Tendsto (fun s' ↦ leftLim x (t - s')) (𝓝[>] s) (𝓝 (leftLim x (t - s))) := by
  have hc : ContinuousWithinAt (leftLim x) (Iic (t - s)) (t - s) :=
    continuousWithinAt_leftLim_Iic (x.isCadlag.tendsto_nhdsLT_leftLim (t - s))
  refine hc.tendsto.comp ?_
  rw [tendsto_nhdsWithin_iff]
  refine ⟨((continuous_const.sub continuous_id).tendsto s).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s' hs'
  exact mem_Iic.2 (tsub_le_tsub_left (le_of_lt (mem_Ioi.1 hs')) t)

omit [T2Space E] in
/-- As `s' ↑ s ≤ t`, the time `t - s'` decreases strictly to `t - s`, so the left limit of a càdlàg
path at `t - s'` tends to its value at `t - s`. -/
private theorem tendsto_leftLim_tsub_nhdsLT (x : Cadlag E) (hst : s ≤ t) :
    Tendsto (fun s' ↦ leftLim x (t - s')) (𝓝[<] s) (𝓝 (x (t - s))) := by
  refine (x.isCadlag.tendsto_nhdsGT_leftLim (t - s)).comp ?_
  rw [tendsto_nhdsWithin_iff]
  refine ⟨((continuous_const.sub continuous_id).tendsto s).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s' hs'
  exact tsub_lt_tsub_left_of_le hst hs'

/-- The reversal formula `s ↦ x t - x ((t - s)-)` before `t`, frozen at `x t` after, is càdlàg. -/
private theorem isCadlag_reverse (x : Cadlag E) (t : ℝ≥0) :
    IsCadlag fun s ↦ if s < t then x t - leftLim x (t - s) else x t where
  isRightContinuous s := by
    rcases lt_or_ge s t with hst | hts
    · refine ((continuousWithinAt_const (b := x t)).sub
        (tendsto_leftLim_tsub_nhdsGT x t s)).congr_of_eventuallyEq ?_ (by simp [hst])
      filter_upwards [Ioo_mem_nhdsGT hst] with s' hs'
      simp [hs'.2]
    · refine (continuousWithinAt_const (b := x t)).congr (fun s' hs' ↦ ?_) (by simp [hts.not_gt])
      simp [(hts.trans (le_of_lt hs')).not_gt]
  tendsto_nhdsLT s := by
    rcases le_or_gt s t with hst | hts
    · refine ⟨x t - x (t - s), (tendsto_const_nhds.sub (tendsto_leftLim_tsub_nhdsLT x hst)).congr'
        ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s' hs'
      simp [(show s' < t from lt_of_lt_of_le hs' hst)]
    · refine ⟨x t, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsLT hts] with s' hs'
      simp [hs'.1.le.not_gt]

/-- The path `x` **reversed at** `t`: `s ↦ x t - x ((t - s)-)` for `s < t`, and `x t` from `t` on,
where `x (u-)` is the left limit of `x` at `u`. -/
noncomputable def reverseAt (t : ℝ≥0) (x : Cadlag E) : Cadlag E :=
  ⟨fun s ↦ if s < t then x t - leftLim x (t - s) else x t, isCadlag_reverse x t⟩

/-- The values of the reversed path: `x t - x ((t - s)-)` before `t`, and `x t` from `t` on. -/
theorem reverseAt_apply (t : ℝ≥0) (x : Cadlag E) (s : ℝ≥0) :
    reverseAt t x s = if s < t then x t - leftLim x (t - s) else x t :=
  (rfl)

/-- Before the reversal time, the reversed path is `x t - x ((t - s)-)`. -/
@[simp]
theorem reverseAt_apply_of_lt (x : Cadlag E) (h : s < t) :
    reverseAt t x s = x t - leftLim x (t - s) := by
  simp [reverseAt_apply, h]

/-- From the reversal time on, the reversed path is frozen at `x t`. -/
@[simp]
theorem reverseAt_apply_of_ge (x : Cadlag E) (h : t ≤ s) : reverseAt t x s = x t := by
  simp [reverseAt_apply, h.not_gt]

/-- Reversed at time `0`, every path is constant at its initial value. -/
@[simp]
theorem reverseAt_zero (x : Cadlag E) : reverseAt 0 x = const (x 0) := by
  ext s
  simp

/-- At `0 < s ≤ t`, the left limit of the path reversed at `t` is the increment `x t - x (t - s)`.
In particular, when `E` is commutative and `0 < t`, its jump
`reverseAt t x t - leftLim (reverseAt t x) t` at `t` is `x 0`. -/
theorem leftLim_reverseAt_of_le (x : Cadlag E) (hs : 0 < s) (hst : s ≤ t) :
    leftLim (reverseAt t x) s = x t - x (t - s) := by
  have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs⟩
  refine leftLim_eq_of_tendsto ((tendsto_const_nhds.sub (tendsto_leftLim_tsub_nhdsLT x hst)).congr'
    ?_)
  filter_upwards [self_mem_nhdsWithin] with s' hs'
  exact (reverseAt_apply_of_lt x (lt_of_lt_of_le hs' hst)).symm

/-- After the reversal time, the left limit of the reversed path is `x t`. -/
theorem leftLim_reverseAt_of_gt (x : Cadlag E) (h : t < s) : leftLim (reverseAt t x) s = x t := by
  have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨t, h⟩
  refine leftLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT h] with s' hs'
  exact (reverseAt_apply_of_ge x hs'.1.le).symm

/-- The path reversed at `t` only depends on the values of the path on `[0, t]`. -/
theorem reverseAt_congr {x y : Cadlag E} (h : ∀ u ≤ t, x u = y u) :
    reverseAt t x = reverseAt t y := by
  ext s
  rcases lt_or_ge s t with hst | hts
  · have hl : leftLim x (t - s) = leftLim y (t - s) := by
      rcases eq_or_ne (t - s) 0 with h0 | h0
      · rw [h0, leftLim_eq_of_isBot isBot_zero, leftLim_eq_of_isBot isBot_zero, h 0 bot_le]
      have : (𝓝[<] (t - s)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 h0⟩
      refine (leftLim_eq_of_tendsto ((x.isCadlag.tendsto_nhdsLT_leftLim (t - s)).congr' ?_)).symm
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact h u ((le_of_lt (mem_Iio.1 hu)).trans tsub_le_self)
    rw [reverseAt_apply_of_lt _ hst, reverseAt_apply_of_lt _ hst, h t le_rfl, hl]
  · rw [reverseAt_apply_of_ge _ hts, reverseAt_apply_of_ge _ hts, h t le_rfl]

end Path

section Comm

variable [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E] [T2Space E]

/-- **Reversing twice** at `t` gives back the path stopped at `t`. -/
@[simp]
theorem reverseAt_reverseAt_apply (x : Cadlag E) (t s : ℝ≥0) :
    reverseAt t (reverseAt t x) s = x (min s t) := by
  rcases lt_or_ge s t with hst | hts
  · have h0 : 0 < t - s := tsub_pos_of_lt hst
    rw [reverseAt_apply_of_lt _ hst, reverseAt_apply_of_ge x le_rfl,
      leftLim_reverseAt_of_le x h0 tsub_le_self, tsub_tsub_cancel_of_le hst.le, sub_sub_cancel,
      min_eq_left hst.le]
  · rw [reverseAt_apply_of_ge _ hts, reverseAt_apply_of_ge x le_rfl, min_eq_right hts]

end Comm

section Measurable

variable [AddGroup E] [EMetricSpace E] [IsTopologicalAddGroup E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Time reversal is Borel**, jointly in the reversal time and the path. -/
theorem measurable_reverseAt₂ : Measurable fun p : ℝ≥0 × Cadlag E ↦ reverseAt p.1 p.2 := by
  refine measurable_iff_eval.2 fun s ↦ ?_
  simp only [reverseAt_apply]
  have hval : Measurable fun p : ℝ≥0 × Cadlag E ↦ p.2 p.1 :=
    measurable_eval₂.comp (measurable_snd.prodMk measurable_fst)
  refine Measurable.ite (measurableSet_lt measurable_const measurable_fst) ?_ hval
  exact hval.sub (measurable_leftLim₂.comp (measurable_snd.prodMk (measurable_fst.sub_const s)))

/-- Time reversal at a fixed time is Borel. -/
theorem measurable_reverseAt (t : ℝ≥0) : Measurable (reverseAt (E := E) t) :=
  measurable_reverseAt₂.comp (measurable_const.prodMk measurable_id)

end Measurable

end TauCeti.Cadlag
