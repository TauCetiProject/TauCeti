/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.Convergence
public import TauCeti.Probability.Process.SkorokhodSpace.Measurable

import TauCeti.Topology.Instances.NNReal.OrderIso
import TauCeti.Topology.Order.Cadlag
import TauCeti.Topology.Order.LeftRightLim

/-!
# Shift, stopping and concatenation of càdlàg paths

For a time `s` and half-line càdlàg paths `x` and `y`, this module defines the shifted path
`TauCeti.Cadlag.shift s x = x (s + ·)`, the stopped path `TauCeti.Cadlag.stop s x = x (min · s)`
and the concatenation `TauCeti.Cadlag.concat s x y`, which follows `x` before `s` and then `y`
restarted at `s`. The three formulas are càdlàg for all inputs, so no junk value is needed. Every
path is the concatenation of its stopped path and its shift (`TauCeti.Cadlag.concat_stop_shift`).
A concatenation is continuous at its cut time `s` exactly when `x` tends to `y 0` from the left
at `s` (`TauCeti.Cadlag.continuousAt_coe_concat_iff`), so freezing `x` at its left limit at `s`
removes the jump there.

The three maps are Borel measurable for a second-countable state space, since each evaluation of
an image is an evaluation of an input. They are continuous for the J1 topology at every path that
is continuous at `s` (`TauCeti.Cadlag.continuousAt_shift`, `TauCeti.Cadlag.continuousAt_stop`,
`TauCeti.Cadlag.continuousAt_concat`). They rest on the fact that J1 convergence towards a path
continuous at `s` can be realized by time changes fixing `s`
(`TauCeti.Cadlag.exists_orderIso_apply_eq_of_continuousAt`, in
`TauCeti.Probability.Process.SkorokhodSpace.Convergence`). Continuity at `s` is needed:
`x n = 1_{[1 + 1/n, ∞)}` converges to `x = 1_{[1, ∞)}`, but `shift 1 (x n) = 1_{[1/n, ∞)}` does
not converge to `shift 1 x`, the constant path at `1`, since the values at `0` do not.

Stopping at `s` moves a path by at most `e^{-s}` in the J1 distance, so J1 convergence can be tested
on paths stopped at arbitrarily large times (`TauCeti.Cadlag.tendsto_of_frequently_tendsto_stop`).

## Main declarations

* `TauCeti.Cadlag.shift`, `TauCeti.Cadlag.stop`, `TauCeti.Cadlag.concat`: the three maps.
* `TauCeti.Cadlag.concat_stop_shift`: `concat s (stop s x) (shift s x) = x`.
* `TauCeti.Cadlag.continuousAt_coe_concat_iff`: continuity of a concatenated path at the cut time.
* `TauCeti.Cadlag.jumpSize_concat_of_lt`, `TauCeti.Cadlag.jumpSize_concat_of_tendsto`,
  `TauCeti.Cadlag.jumpSize_concat_of_gt`: the jumps of a concatenation before, at and after the cut
  time.
* `TauCeti.Cadlag.measurable_shift`, `TauCeti.Cadlag.measurable_stop`,
  `TauCeti.Cadlag.measurable_concat`: Borel measurability.
* `TauCeti.Cadlag.continuousAt_shift`, `TauCeti.Cadlag.continuousAt_stop`,
  `TauCeti.Cadlag.continuousAt_concat`: J1 continuity at paths continuous at the cut time.
* `TauCeti.Cadlag.j1EDist_stop_le`, `TauCeti.Cadlag.tendsto_of_frequently_tendsto_stop`: the J1
  distance to a stopped path, and J1 convergence through stopped paths.
* `TauCeti.Cadlag.tendsto_stop_atTop`: the stopped paths converge to the path.

## References

* P. Billingsley, *Convergence of Probability Measures*, second edition, Wiley, 1999, §16,
  Lemma 1, p. 167.
* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley,
  1986, Chapter 3, Proposition 5.3, pp. 119–120.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Cadlag

variable {E : Type*}

section Defs

variable [TopologicalSpace E]

/-- The path shifted by `s`: `shift s x = x (s + ·)`. -/
def shift (s : ℝ≥0) (x : Cadlag E) : Cadlag E :=
  ⟨fun t ↦ x (s + t), x.isCadlag.comp_strictMono (fun _ _ h ↦ by gcongr)
    (continuous_const.add continuous_id)⟩

/-- The path stopped at `s`: `stop s x = x (min · s)`. -/
def stop (s : ℝ≥0) (x : Cadlag E) : Cadlag E :=
  ⟨fun t ↦ x (min t s), x.isCadlag.comp_min_const s⟩

/-- The concatenation at `s` of `x` and `y`: it follows `x` before `s` and `y` restarted at `s`,
`concat s x y t = y (t - s)` for `s ≤ t`. -/
noncomputable def concat (s : ℝ≥0) (x y : Cadlag E) : Cadlag E :=
  ⟨fun t ↦ if t < s then x t else y (t - s), x.isCadlag.ite_lt_tsub y.isCadlag s⟩

variable {s t : ℝ≥0} {x y : Cadlag E}

/-- The shifted path at `t` is the path at `s + t`. -/
@[simp] theorem shift_apply (s : ℝ≥0) (x : Cadlag E) (t : ℝ≥0) : shift s x t = x (s + t) := (rfl)

/-- The stopped path at `t` is the path at `min t s`. -/
@[simp] theorem stop_apply (s : ℝ≥0) (x : Cadlag E) (t : ℝ≥0) : stop s x t = x (min t s) := (rfl)

/-- The concatenation at `t` reads the first path before `s` and the second one restarted at `s`
afterwards. -/
theorem concat_apply (s : ℝ≥0) (x y : Cadlag E) (t : ℝ≥0) :
    concat s x y t = if t < s then x t else y (t - s) := (rfl)

/-- Before the cut time, the concatenation follows the first path. -/
@[simp] theorem concat_apply_of_lt (h : t < s) : concat s x y t = x t := by
  rw [concat_apply, ite_eq_left h]

/-- From the cut time on, the concatenation follows the second path restarted at the cut time. -/
@[simp] theorem concat_apply_of_le (h : s ≤ t) : concat s x y t = y (t - s) := by
  rw [concat_apply, ite_eq_right (not_lt.2 h)]

/-- Every path is the concatenation at `s` of its stopped path and its shift. -/
@[simp] theorem concat_stop_shift (s : ℝ≥0) (x : Cadlag E) :
    concat s (stop s x) (shift s x) = x := by
  ext t
  rcases lt_or_ge t s with h | h
  · simp [h, h.le]
  · simp [h, add_tsub_cancel_of_le h]

/-- Shifting a concatenation at its cut time recovers the second path. -/
@[simp] theorem shift_concat (s : ℝ≥0) (x y : Cadlag E) : shift s (concat s x y) = y := by
  ext t
  simp

/-- Shifting by `0` does nothing. -/
@[simp] theorem shift_zero (x : Cadlag E) : shift 0 x = x := by
  ext t
  simp

/-- Successive shifts add up. -/
@[simp] theorem shift_shift (s s' : ℝ≥0) (x : Cadlag E) :
    shift s (shift s' x) = shift (s' + s) x := by
  ext t
  simp [add_assoc]

/-- Stopping twice is stopping at the earlier time. -/
@[simp] theorem stop_stop (s s' : ℝ≥0) (x : Cadlag E) :
    stop s (stop s' x) = stop (min s s') x := by
  ext t
  simp [min_assoc]

/-- Stopping is idempotent. -/
theorem stop_stop_self (s : ℝ≥0) (x : Cadlag E) : stop s (stop s x) = stop s x := by
  rw [stop_stop, min_self]

/-- Shifting a constant path leaves it unchanged. -/
@[simp] theorem shift_const (s : ℝ≥0) (e : E) : shift s (const e) = const e := by
  ext t
  simp

/-- Stopping a constant path leaves it unchanged. -/
@[simp] theorem stop_const (s : ℝ≥0) (e : E) : stop s (const e) = const e := by
  ext t
  simp

/-- After its stopping time, a stopped path is constant at its value at that time. -/
@[simp] theorem shift_stop_self (s : ℝ≥0) (x : Cadlag E) : shift s (stop s x) = const (x s) := by
  ext t
  simp

/-- Stopping at time `0` gives the constant path at the initial value. -/
@[simp] theorem stop_zero (x : Cadlag E) : stop 0 x = const (x 0) := by
  ext t
  simp

/-- Concatenation at time `0` is the second path. -/
@[simp] theorem concat_zero (x y : Cadlag E) : concat 0 x y = y := by
  ext t
  simp

/-- Concatenating twice at the same time forgets the middle path. -/
@[simp] theorem concat_concat_self (s : ℝ≥0) (x y z : Cadlag E) :
    concat s (concat s x y) z = concat s x z := by
  ext t
  rcases lt_or_ge t s with h | h <;> simp [h]

/-- The concatenation is continuous at the cut time exactly when the first path tends there, from
the left, to the initial value of the second one. -/
theorem continuousAt_coe_concat_iff :
    ContinuousAt (concat s x y) s ↔ Tendsto x (𝓝[<] s) (𝓝 (y 0)) := by
  rw [continuousAt_iff_continuous_left'_right',
    and_iff_left ((concat s x y).isCadlag.isRightContinuous s), ContinuousWithinAt,
    concat_apply_of_le le_rfl, tsub_self]
  exact tendsto_congr' (eventually_nhdsWithin_of_forall fun _ ↦ concat_apply_of_lt)

/-- Freezing a path at its left limit at `s` makes it continuous at `s`. -/
@[simp] theorem continuousAt_coe_concat_const_leftLim (s : ℝ≥0) (x : Cadlag E) :
    ContinuousAt (concat s x (const (Function.leftLim x s))) s := by
  rw [continuousAt_coe_concat_iff, const_apply]
  exact x.isCadlag.tendsto_nhdsLT_leftLim s

/-- Continuing a path by the constant path at its value at `s` stops it at `s`. -/
theorem concat_const_eq_stop (s : ℝ≥0) (x : Cadlag E) : concat s x (const (x s)) = stop s x := by
  ext t
  rcases lt_or_ge t s with h | h
  · simp [h, h.le]
  · simp [h]

end Defs

section JumpSize

variable [PseudoMetricSpace E] {s t : ℝ≥0}

/-- Before the cut time, the jumps of a concatenation are those of the first path. -/
@[simp] theorem jumpSize_concat_of_lt (x y : Cadlag E) (h : t < s) :
    (concat s x y).jumpSize t = x.jumpSize t := by
  rw [jumpSize_eq_dist, jumpSize_eq_dist, concat_apply_of_lt h,
    leftLim_congr fun _ hu ↦ concat_apply_of_lt (lt_of_le_of_lt hu h)]

/-- After the cut time `s`, the jumps of a concatenation are those of the second path restarted at
`s`. At `s` itself, see `TauCeti.Cadlag.jumpSize_concat_of_tendsto`. -/
@[simp] theorem jumpSize_concat_of_gt (x y : Cadlag E) (h : s < t) :
    (concat s x y).jumpSize t = y.jumpSize (t - s) := by
  have hsub : Tendsto (· - s) (𝓝[<] t) (𝓝[<] (t - s)) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuous_sub_right s).continuousAt.mono_left nhdsWithin_le_nhds, by
      filter_upwards [Ico_mem_nhdsLT h] with u hu using tsub_lt_tsub_right_of_le hu.1 hu.2⟩
  have hlim : Tendsto (concat s x y) (𝓝[<] t) (𝓝 (Function.leftLim y (t - s))) :=
    ((y.isCadlag.tendsto_nhdsLT_leftLim (t - s)).comp hsub).congr' <| by
      filter_upwards [Ico_mem_nhdsLT h] with u hu using (concat_apply_of_le hu.1).symm
  rw [jumpSize_eq_dist_of_tendsto (pos_of_gt h) hlim, concat_apply_of_le h.le, jumpSize_eq_dist]

/-- If `x` tends to `e` from the left at the cut time `s > 0`, the jump of `concat s x y` at `s` is
the distance from `e` to the initial value of `y`. -/
theorem jumpSize_concat_of_tendsto {x : Cadlag E} {e : E} (hs : 0 < s)
    (hx : Tendsto x (𝓝[<] s) (𝓝 e)) (y : Cadlag E) :
    (concat s x y).jumpSize s = dist e (y 0) := by
  have hlim : Tendsto (concat s x y) (𝓝[<] s) (𝓝 e) :=
    hx.congr' (eventually_nhdsWithin_of_forall fun _ ht ↦ (concat_apply_of_lt ht).symm)
  rw [jumpSize_eq_dist_of_tendsto hs hlim, concat_apply_of_le le_rfl, tsub_self]

end JumpSize

section Measurable

variable [PseudoEMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

/-- The shift is Borel measurable on half-line càdlàg paths. -/
theorem measurable_shift (s : ℝ≥0) : Measurable (shift (E := E) s) :=
  measurable_iff_eval.2 fun t ↦ measurable_eval (s + t)

/-- Stopping is Borel measurable on half-line càdlàg paths. -/
theorem measurable_stop (s : ℝ≥0) : Measurable (stop (E := E) s) :=
  measurable_iff_eval.2 fun t ↦ measurable_eval (min t s)

/-- Concatenation is Borel measurable on pairs of half-line càdlàg paths. -/
theorem measurable_concat (s : ℝ≥0) :
    Measurable fun p : Cadlag E × Cadlag E ↦ concat s p.1 p.2 := by
  refine measurable_iff_eval.2 fun t ↦ ?_
  rcases lt_or_ge t s with h | h
  · simp only [concat_apply_of_lt h]
    exact (measurable_eval t).comp measurable_fst
  · simp only [concat_apply_of_le h]
    exact (measurable_eval (t - s)).comp measurable_snd

end Measurable

section Continuity

variable [PseudoEMetricSpace E] {ι : Type*} {l : Filter ι} {s : ℝ≥0}

/-- Stopping at `s` is J1 continuous at every path continuous at `s`. -/
theorem continuousAt_stop {x : Cadlag E} (hx : ContinuousAt x s) : ContinuousAt (stop s) x := by
  obtain ⟨r, hrs, hr, hxr⟩ := exists_orderIso_apply_eq_of_continuousAt
    (tendsto_id (x := 𝓝 x)) hx
  refine tendsto_iff_exists_orderIso.2 ⟨r, hr, fun T ↦ ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hxr T) (fun _ ↦ zero_le)
    fun z ↦ iSup₂_le fun t ht ↦ ?_
  have hmin : min (r z t) s = r z (min t s) := by
    rw [(r z).monotone.map_min, hrs]
  rw [stop_apply, stop_apply, hmin]
  exact le_iSup₂ (f := fun u (_ : u ∈ Iic T) ↦ edist (id z (r z u)) (x u)) (min t s)
    ((min_le_left t s).trans ht)

/-- Stopping a path at `s` moves it by at most `e^{-s}` in the J1 distance. -/
theorem j1EDist_stop_le (s : ℝ≥0) (x : Cadlag E) :
    j1EDist x (stop s x) ≤ ENNReal.ofReal (Real.exp (-s)) := by
  refine (j1EDist_le_max_of_forall_stoppedEDist_le (l := OrderIso.refl ℝ≥0) (T := s) (c := 0)
    MeasurableSet.empty fun u _ hus _ ↦ ?_).trans (by simp)
  have hus : u.toNNReal ≤ s := Real.toNNReal_le_iff_le_coe.2 hus
  refine (stoppedEDist_le_iff ..).2 fun t ↦ ?_
  simp [min_assoc, min_eq_left hus]

/-- J1 convergence follows from that of the paths stopped at arbitrarily large times. -/
theorem tendsto_of_frequently_tendsto_stop {x : ι → Cadlag E} {y : Cadlag E}
    (h : ∃ᶠ s in atTop, Tendsto (fun i ↦ stop s (x i)) l (𝓝 (stop s y))) : Tendsto x l (𝓝 y) := by
  rw [tendsto_iff_j1EDist_tendsto_zero, ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε3 : 0 < ε / 3 := ENNReal.div_pos hε.ne' (by simp)
  have hexp : Tendsto (fun s : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-s))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (NNReal.tendsto_coe_atTop.2 tendsto_id))
  obtain ⟨s, hs, hsε⟩ := (h.and_eventually (hexp.eventually_le_const hε3)).exists
  filter_upwards [(tendsto_iff_j1EDist_tendsto_zero.1 hs).eventually_le_const hε3] with i hi
  calc j1EDist (x i) y
      ≤ j1EDist (x i) (stop s (x i)) + j1EDist (stop s (x i)) (stop s y) + j1EDist (stop s y) y :=
        (j1EDist_triangle _ (stop s y) _).trans (add_le_add (j1EDist_triangle ..) le_rfl)
    _ ≤ ε / 3 + ε / 3 + ε / 3 := by
        refine add_le_add (add_le_add ((j1EDist_stop_le s _).trans hsε) hi) ?_
        rw [j1EDist_comm]
        exact (j1EDist_stop_le s y).trans hsε
    _ = ε := ENNReal.add_thirds ε

/-- The paths stopped at `s` converge to the path as `s → ∞`. -/
theorem tendsto_stop_atTop (x : Cadlag E) : Tendsto (fun s ↦ stop s x) atTop (𝓝 x) :=
  tendsto_of_frequently_tendsto_stop <| .of_forall fun T ↦ tendsto_const_nhds.congr' <|
    (eventually_ge_atTop T).mono fun s hs ↦ by simp [min_eq_left hs]

/-- Shifting by `s` is J1 continuous at every path continuous at `s`. -/
theorem continuousAt_shift {x : Cadlag E} (hx : ContinuousAt x s) :
    ContinuousAt (shift s) x := by
  obtain ⟨r, hrs, hr, hxr⟩ := exists_orderIso_apply_eq_of_continuousAt
    (tendsto_id (x := 𝓝 x)) hx
  -- The clock of the shifted paths is `t ↦ r z (s + t) - s`.
  choose c hc using fun z ↦ (r z).exists_shift (hrs z)
  refine tendsto_of_tendsto_orderIso (r := c) (fun t ↦ ?_) fun T ↦ ?_
  · simpa [hc] using (OrderIso.tendsto_apply_of_tendsto_iSup_edist hr (s + t)).sub_const s
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hxr (s + T))
    (fun _ ↦ zero_le) fun z ↦ iSup₂_le fun t ht ↦ ?_
  have hs : s ≤ r z (s + t) := (hrs z).symm.le.trans ((r z).monotone le_self_add)
  rw [shift_apply, shift_apply, hc, add_tsub_cancel_of_le hs]
  exact le_iSup₂ (f := fun u (_ : u ∈ Iic (s + T)) ↦ edist (id z (r z u)) (x u)) (s + t)
    (mem_Iic.2 (by gcongr; exact mem_Iic.1 ht))

/-- Concatenation at `s` is J1 continuous at every pair whose first path is continuous at `s`. -/
theorem continuousAt_concat {x y : Cadlag E} (hx : ContinuousAt x s) :
    ContinuousAt (fun p : Cadlag E × Cadlag E ↦ concat s p.1 p.2) (x, y) := by
  obtain ⟨r, hrs, hr, hxr⟩ := exists_orderIso_apply_eq_of_continuousAt
    (continuousAt_fst (p := (x, y))) hx
  obtain ⟨q, hq, hyq⟩ := tendsto_iff_exists_orderIso.1 (continuousAt_snd (p := (x, y)))
  -- Concatenate the two clocks at `s`.
  choose c hc₁ hc₂ using fun p : Cadlag E × Cadlag E ↦ (r p).exists_concat (q p) (hrs p)
  refine tendsto_of_tendsto_orderIso (r := c) (fun t ↦ ?_) fun T ↦ ?_
  · rcases le_total t s with ht | ht
    · simpa [hc₁ _ t ht] using OrderIso.tendsto_apply_of_tendsto_iSup_edist hr t
    · have := (OrderIso.tendsto_apply_of_tendsto_iSup_edist hq (t - s)).const_add s
      simpa [hc₂ _ t ht, add_tsub_cancel_of_le ht] using this
  have hsum := (hxr T).add (hyq T)
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
    fun p ↦ iSup₂_le fun t ht ↦ ?_
  rcases lt_or_ge t s with hts | hst
  · have hrt : r p t < s := hrs p ▸ (r p).strictMono hts
    rw [hc₁ p t hts.le, concat_apply_of_lt hrt, concat_apply_of_lt hts]
    exact (le_iSup₂ (f := fun u (_ : u ∈ Iic T) ↦ edist (p.1 (r p u)) (x u)) t ht).trans
      le_self_add
  · rw [hc₂ p t hst, concat_apply_of_le le_self_add, concat_apply_of_le hst, add_tsub_cancel_left]
    exact (le_iSup₂ (f := fun u (_ : u ∈ Iic T) ↦ edist (p.2 (q p u)) (y u)) (t - s)
      (mem_Iic.2 (tsub_le_self.trans (mem_Iic.1 ht)))).trans le_add_self

end Continuity

end TauCeti.Cadlag
