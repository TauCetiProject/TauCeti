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
removes the jump there. For a state space with a continuous subtraction,
`TauCeti.Cadlag.restart s x` is the path `x (s + ·) - x s` of the increments of `x` after `s`.

The three maps are Borel measurable for a second-countable state space, since each evaluation of an
image is an evaluation of an input. They are continuous for the J1 topology at every path that is
continuous at `s` (`TauCeti.Cadlag.continuousAt_shift`, `TauCeti.Cadlag.continuousAt_stop`,
`TauCeti.Cadlag.continuousAt_concat`), and the shift is then jointly continuous in the time and the
path (`TauCeti.Cadlag.continuousAt_shift₂`). They rest on the fact that J1 convergence towards a
path continuous at `s` can be realized by time changes fixing `s`, or sending `s > 0` to nearby
times (`TauCeti.Cadlag.exists_orderIso_apply_eq_of_continuousAt` and
`TauCeti.Cadlag.exists_orderIso_apply_eq_of_tendsto_of_continuousAt`, in
`TauCeti.Probability.Process.SkorokhodSpace.Convergence`). Continuity at `s` is needed:
`x n = 1_{[1 + 1/n, ∞)}` converges to `x = 1_{[1, ∞)}`, but `shift 1 (x n) = 1_{[1/n, ∞)}` does not
converge to `shift 1 x`, the constant path at `1`, since the values at `0` do not.

Stopping at `s` moves a path by at most `e^{-s}` in the J1 distance, so J1 convergence can be tested
on paths stopped at arbitrarily large times (`TauCeti.Cadlag.tendsto_of_frequently_tendsto_stop`).

## Main declarations

* `TauCeti.Cadlag.shift`, `TauCeti.Cadlag.stop`, `TauCeti.Cadlag.concat`: the three maps.
* `TauCeti.Cadlag.restart`: the path `s ↦ x (τ + s) - x τ` of the increments of `x` after `τ`.
* `TauCeti.Cadlag.concat_stop_shift`: `concat s (stop s x) (shift s x) = x`.
* `TauCeti.Cadlag.continuousAt_coe_concat_iff`: continuity of a concatenated path at the cut time.
* `TauCeti.Cadlag.continuousAt_coe_concat_iff_of_lt`,
  `TauCeti.Cadlag.continuousAt_coe_concat_iff_of_gt`: its continuity before and after the cut time.
* `TauCeti.Cadlag.jumpSize_concat_of_lt`, `TauCeti.Cadlag.jumpSize_concat_of_tendsto`,
  `TauCeti.Cadlag.jumpSize_concat_of_gt`: the jumps of a concatenation before, at and after the cut
  time.
* `TauCeti.Cadlag.measurable_shift`, `TauCeti.Cadlag.measurable_stop`,
  `TauCeti.Cadlag.measurable_concat`: Borel measurability.
* `TauCeti.Cadlag.measurable_shift₂`, `TauCeti.Cadlag.measurable_restart₂`: joint Borel
  measurability of the shift and of the restarted path in the time and the path.
* `TauCeti.Cadlag.continuousAt_shift`, `TauCeti.Cadlag.continuousAt_stop`,
  `TauCeti.Cadlag.continuousAt_concat`: J1 continuity at paths continuous at the cut time.
* `TauCeti.Cadlag.continuousAt_shift₂`: joint continuity of the shift in the time and the path.
* `TauCeti.Cadlag.tendsto_concat_of_orderIso`: convergence of concatenations whose first paths are
  aligned uniformly before the cut time by time changes that fix it and tend pointwise to the
  identity before it; the limit path may jump at the cut time.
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

/-- Before the cut time, the concatenation is continuous exactly where the first path is. -/
theorem continuousAt_coe_concat_iff_of_lt (h : t < s) :
    ContinuousAt (concat s x y) t ↔ ContinuousAt x t :=
  continuousAt_congr <| by
    filter_upwards [Iio_mem_nhds h] with u hu using concat_apply_of_lt hu

/-- After the cut time, the concatenation is continuous exactly where the second path, restarted at
the cut time, is. -/
theorem continuousAt_coe_concat_iff_of_gt (h : s < t) :
    ContinuousAt (concat s x y) t ↔ ContinuousAt y (t - s) := by
  constructor <;> intro hc
  · have hc' : ContinuousAt (concat s x y) (s + (t - s)) := by rwa [add_tsub_cancel_of_le h.le]
    simpa [Function.comp_def] using hc'.comp (f := fun u ↦ s + u) (by fun_prop)
  · refine (hc.comp (f := fun u ↦ u - s) (by fun_prop)).congr ?_
    filter_upwards [Ioi_mem_nhds h] with u hu using (concat_apply_of_le (le_of_lt hu)).symm

/-- If `x` is continuous at `s + t`, then its shift by `s` is continuous at `t`. The converse fails
at `t = 0`, where every shifted path is continuous. -/
theorem continuousAt_coe_shift (hx : ContinuousAt x (s + t)) : ContinuousAt (shift s x) t :=
  (hx.comp (f := fun u ↦ s + u) (by fun_prop)).congr (.of_forall fun u ↦ (shift_apply s x u).symm)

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

/-- The path `x` **restarted at time `τ`**: the path `s ↦ x (τ + s) - x τ` of its increments after
`τ`. -/
def restart [Sub E] [ContinuousSub E] (τ : ℝ≥0) (x : Cadlag E) : Cadlag E :=
  ⟨fun s ↦ x (τ + s) - x τ, by
    simpa only [Pi.sub_def, shift_apply] using (shift τ x).isCadlag.sub (.const (c := x τ))⟩

/-- The restarted path at `s` is the increment of the path from `τ` to `τ + s`. -/
@[simp] theorem restart_apply [Sub E] [ContinuousSub E] (x : Cadlag E) (τ s : ℝ≥0) :
    restart τ x s = x (τ + s) - x τ := (rfl)

/-- Restarting at `τ` and then at `s` is restarting at `τ + s`. -/
@[simp] theorem restart_restart [AddGroup E] [ContinuousSub E] (x : Cadlag E) (τ s : ℝ≥0) :
    restart s (restart τ x) = restart (τ + s) x := by
  ext t
  simp [add_assoc]

/-- Restarting the constant path at `e` gives the constant path at `e - e`, which is `0` in a group
and for the truncated subtraction of `ℝ≥0`. -/
@[simp] theorem restart_const [Sub E] [ContinuousSub E] (τ : ℝ≥0) (e : E) :
    restart τ (const e) = const (e - e) := by
  ext t
  simp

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

omit [MeasurableSpace E] [BorelSpace E] in
/-- The shift is jointly Borel measurable in the time and the path. -/
theorem measurable_shift₂ : Measurable fun p : ℝ≥0 × Cadlag E ↦ shift p.1 p.2 := by
  borelize E
  exact measurable_iff_eval.2 fun t ↦
    measurable_eval₂.comp (measurable_snd.prodMk (measurable_fst.add_const t))

omit [MeasurableSpace E] [BorelSpace E] in
/-- The restarted path is jointly Borel measurable in the time and the path. -/
theorem measurable_restart₂ [Sub E] [ContinuousSub E] :
    Measurable fun p : ℝ≥0 × Cadlag E ↦ restart p.1 p.2 := by
  borelize E
  refine measurable_iff_eval.2 fun t ↦ ?_
  simpa only [restart_apply, shift_apply, Pi.sub_def, Function.comp_def, Prod.swap] using
    (measurable_iff_eval.1 measurable_shift₂ t).sub (measurable_eval₂.comp measurable_swap)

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

/-- If the time changes `r i` fix `s`, tend pointwise to the identity before `s` and align `x i`
with `x₀` uniformly before `s`, and if `y i → y₀` in the J1 topology, then the concatenations at `s`
converge in the J1 topology. The paths `x i` need not converge to `x₀` in the J1 topology, and `x₀`
may jump at `s`. -/
theorem tendsto_concat_of_orderIso {x y : ι → Cadlag E} {x₀ y₀ : Cadlag E} {r : ι → ℝ≥0 ≃o ℝ≥0}
    (hrs : ∀ i, r i s = s) (hr : ∀ t < s, Tendsto (fun i ↦ r i t) l (𝓝 t))
    (hx : Tendsto (fun i ↦ ⨆ t ∈ Iio s, edist (x i (r i t)) (x₀ t)) l (𝓝 0))
    (hy : Tendsto y l (𝓝 y₀)) :
    Tendsto (fun i ↦ concat s (x i) (y i)) l (𝓝 (concat s x₀ y₀)) := by
  obtain ⟨q, hq, hyq⟩ := tendsto_iff_exists_orderIso.1 hy
  -- Concatenate the two clocks at `s`.
  choose c hc₁ hc₂ using fun i ↦ (r i).exists_concat (q i) (hrs i)
  refine tendsto_of_tendsto_orderIso (r := c) (fun t ↦ ?_) fun T ↦ ?_
  · rcases lt_or_ge t s with ht | ht
    · simpa [hc₁ _ t ht.le] using hr t ht
    · have := (OrderIso.tendsto_apply_of_tendsto_iSup_edist hq (t - s)).const_add s
      simpa [hc₂ _ t ht, add_tsub_cancel_of_le ht] using this
  refine tendsto_nhds_bot_mono' (by simpa using hx.add (hyq T)) fun i ↦ iSup₂_le fun t ht ↦ ?_
  rcases lt_or_ge t s with hts | hst
  · have hrt : r i t < s := hrs i ▸ (r i).strictMono hts
    rw [hc₁ i t hts.le, concat_apply_of_lt hrt, concat_apply_of_lt hts]
    exact (le_iSup₂ (f := fun u (_ : u ∈ Iio s) ↦ edist (x i (r i u)) (x₀ u)) t hts).trans
      le_self_add
  · rw [hc₂ i t hst, concat_apply_of_le le_self_add, concat_apply_of_le hst, add_tsub_cancel_left]
    exact (le_iSup₂ (f := fun u (_ : u ∈ Iic T) ↦ edist (y i (q i u)) (y₀ u)) (t - s)
      (mem_Iic.2 (tsub_le_self.trans (mem_Iic.1 ht)))).trans le_add_self

/-- Concatenation at `s` is J1 continuous at every pair whose first path is continuous at `s`. -/
theorem continuousAt_concat {x y : Cadlag E} (hx : ContinuousAt x s) :
    ContinuousAt (fun p : Cadlag E × Cadlag E ↦ concat s p.1 p.2) (x, y) := by
  obtain ⟨r, hrs, hr, hxr⟩ := exists_orderIso_apply_eq_of_continuousAt
    (continuousAt_fst (p := (x, y))) hx
  exact tendsto_concat_of_orderIso hrs
    (fun t _ ↦ OrderIso.tendsto_apply_of_tendsto_iSup_edist hr t)
    (tendsto_nhds_bot_mono' (hxr s) fun _ ↦ biSup_mono fun _ ht ↦ le_of_lt ht) continuousAt_snd

/-- Joint continuity of the shift at positive times. -/
private theorem tendsto_shift_of_pos {x : ι → Cadlag E} {x₀ : Cadlag E} {u : ι → ℝ≥0} (hs : 0 < s)
    (hu0 : ∀ i, 0 < u i) (hu : Tendsto u l (𝓝 s)) (hx : Tendsto x l (𝓝 x₀))
    (hx₀ : ContinuousAt x₀ s) : Tendsto (fun i ↦ shift (u i) (x i)) l (𝓝 (shift s x₀)) := by
  obtain ⟨r, hrs, hr, hxr⟩ :=
    exists_orderIso_apply_eq_of_tendsto_of_continuousAt
      (fun i ↦ iff_of_false (hu0 i).ne' hs.ne') hu hx hx₀
  -- The clock of the shifted paths is `t ↦ r i (s + t) - u i`.
  choose c hc using fun i ↦ (r i).exists_shift (hrs i)
  refine tendsto_of_tendsto_orderIso (r := c) (fun t ↦ ?_) fun T ↦ ?_
  · simpa [hc] using (OrderIso.tendsto_apply_of_tendsto_iSup_edist hr (s + t)).sub hu
  refine tendsto_nhds_bot_mono' (hxr (s + T)) fun i ↦ iSup₂_le fun t ht ↦ ?_
  have hs : u i ≤ r i (s + t) := (hrs i).symm.le.trans ((r i).monotone le_self_add)
  rw [shift_apply, shift_apply, hc, add_tsub_cancel_of_le hs]
  exact le_iSup₂ (f := fun u (_ : u ∈ Iic (s + T)) ↦ edist (x i (r i u)) (x₀ u)) (s + t)
    (mem_Iic.2 (by gcongr; exact mem_Iic.1 ht))

/-- **Joint continuity of the shift.** The shift is jointly J1 continuous in the time and the path
at every `(s, x)` with `x` continuous at `s`; in particular at every `(0, x)`. -/
theorem continuousAt_shift₂ {x : Cadlag E} (hx : ContinuousAt x s) :
    ContinuousAt (fun p : ℝ≥0 × Cadlag E ↦ shift p.1 p.2) (s, x) := by
  -- Prepending an initial piece of length `1`, constant at `x 0`, makes the shift times positive.
  have hx0 : ContinuousAt x 0 := (x.isCadlag.isRightContinuous 0).continuousAt_of_isBot isBot_zero
  have hconst : ⇑(stop 0 x) = fun _ ↦ x 0 := by
    ext t
    simp
  have hsnd : Tendsto Prod.snd (𝓝 (s, x)) (𝓝 x) := continuousAt_snd
  have hY : Tendsto (fun p : ℝ≥0 × Cadlag E ↦ concat 1 (stop 0 p.2) p.2) (𝓝 (s, x))
      (𝓝 (concat 1 (stop 0 x) x)) :=
    (continuousAt_concat (hconst ▸ continuousAt_const)).tendsto.comp
      (((continuousAt_stop hx0).tendsto.comp hsnd).prodMk_nhds hsnd)
  have hYs : ContinuousAt (concat 1 (stop 0 x) x) (1 + s) := by
    rcases eq_zero_or_pos s with rfl | hs
    · rw [add_zero, continuousAt_coe_concat_iff, hconst]
      exact tendsto_const_nhds
    · rwa [continuousAt_coe_concat_iff_of_gt (lt_add_of_pos_right 1 hs), add_tsub_cancel_left]
  have hshift (u : ℝ≥0) (y : Cadlag E) : shift (1 + u) (concat 1 (stop 0 y) y) = shift u y := by
    ext t
    simp [add_assoc]
  simpa only [ContinuousAt, hshift] using tendsto_shift_of_pos
    (u := fun p : ℝ≥0 × Cadlag E ↦ 1 + p.1) (add_pos_of_pos_of_nonneg one_pos zero_le)
    (fun _ ↦ add_pos_of_pos_of_nonneg one_pos zero_le) (continuousAt_fst.const_add 1) hY hYs

/-- Shifting by `s` is J1 continuous at every path continuous at `s`. -/
theorem continuousAt_shift {x : Cadlag E} (hx : ContinuousAt x s) :
    ContinuousAt (shift s) x :=
  (continuousAt_shift₂ hx).comp (f := fun x ↦ (s, x)) (by fun_prop)

end Continuity

end TauCeti.Cadlag
