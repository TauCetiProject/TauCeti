/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.Convergence
public import TauCeti.Probability.Process.SkorokhodSpace.Measurable

import TauCeti.Probability.Process.SkorokhodSpace.Evaluation
import TauCeti.Topology.Instances.NNReal.OrderIso
import TauCeti.Topology.Order.Cadlag
import TauCeti.Topology.Order.LeftRightLim
import TauCeti.Topology.Order.Monotone.GeneralizedInverse
import TauCeti.Topology.Order.Monotone.JointContinuity
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Shift, stopping and concatenation of càdlàg paths

For a time `s` and half-line càdlàg paths `x` and `y`, this module defines the shifted path
`TauCeti.Cadlag.shift s x = x (s + ·)`, the stopped path `TauCeti.Cadlag.stop s x = x (min · s)`
and the concatenation `TauCeti.Cadlag.concat s x y`, which follows `x` before `s` and then `y`
restarted at `s`. The three formulas are càdlàg for all inputs, so no junk value is needed. Every
path is the concatenation of its stopped path and its shift (`TauCeti.Cadlag.concat_stop_shift`).
A concatenation is continuous at its cut time `s` exactly when `x` tends to `y 0` from the left
at `s` (`TauCeti.Cadlag.continuousAt_coe_concat_iff`), so freezing `x` at its left limit at `s`
removes the jump there (`TauCeti.Cadlag.freeze`). For a state space with a continuous subtraction,
`TauCeti.Cadlag.restart s x` is the path `x (s + ·) - x s` of the increments of `x` after `s`.

The three maps are Borel measurable for a second-countable state space, since each evaluation of an
image is an evaluation of an input. They are continuous for the J1 topology at every path that is
continuous at `s` (`TauCeti.Cadlag.continuousAt_shift`, `TauCeti.Cadlag.continuousAt_stop`,
`TauCeti.Cadlag.continuousAt_concat`), and the shift is then jointly continuous in the time and the
path (`TauCeti.Cadlag.continuousAt_shift₂`). These results rest on the fact that J1 convergence
towards a path continuous at `s` can be realized by time changes fixing `s`, or sending `s > 0` to
nearby times (`TauCeti.Cadlag.exists_orderIso_apply_eq_of_continuousAt` and
`TauCeti.Cadlag.exists_orderIso_apply_eq_of_tendsto_of_continuousAt`, in
`TauCeti.Probability.Process.SkorokhodSpace.Convergence`).

For the shift and for stopping, continuity at `s` is also necessary
(`TauCeti.Cadlag.continuousAt_shift_iff`, `TauCeti.Cadlag.continuousAt_shift₂_iff`,
`TauCeti.Cadlag.continuousAt_stop_iff`): `x n = 1_{[1 + 1/n, ∞)}` converges to `x = 1_{[1, ∞)}`,
but `shift 1 (x n) = 1_{[1/n, ∞)}` does not converge to `shift 1 x`, the constant path at `1`, since
the values at `0` do not. Concatenation at `s` is continuous at `(x, y)` in exactly one more case:
`x` may jump at `s` if `y` starts from the value `x s`, up to inseparability
(`TauCeti.Cadlag.continuousAt_concat_iff`). The jump of `concat s x y` at `s` is then that of `x`.
If the jump of a path close to `x` comes slightly after `s`, the concatenation jumps at `s` instead,
to a value close to `x s`; if it comes slightly before `s`, the concatenation is close to `x s` from
that jump until `s`, where it passes to a path starting close to `x s`.

Stopping at `s` moves a path by at most `e^{-s}` in the J1 distance, so J1 convergence can be tested
on paths stopped at arbitrarily large times (`TauCeti.Cadlag.tendsto_of_frequently_tendsto_stop`).

## Main declarations

* `TauCeti.Cadlag.shift`, `TauCeti.Cadlag.stop`, `TauCeti.Cadlag.concat`: the three maps.
* `TauCeti.Cadlag.restart`: the path `s ↦ x (τ + s) - x τ` of the increments of `x` after `τ`.
* `TauCeti.Cadlag.concat_stop_shift`: `concat s (stop s x) (shift s x) = x`.
* `TauCeti.Cadlag.continuousAt_coe_concat_iff`: continuity of a concatenated path at the cut time.
* `TauCeti.Cadlag.continuousAt_coe_concat_iff_of_lt`,
  `TauCeti.Cadlag.continuousAt_coe_concat_iff_of_gt`: its continuity before and after the cut time.
* `TauCeti.Cadlag.freeze`: the path that stays at its left limit at `t` from time `t` on, which is
  continuous at `t`.
* `TauCeti.Cadlag.jumpSize_concat_of_lt`, `TauCeti.Cadlag.jumpSize_concat_of_tendsto`,
  `TauCeti.Cadlag.jumpSize_concat_of_gt`: the jumps of a concatenation before, at and after the cut
  time.
* `TauCeti.Cadlag.leftLim_shift`: the left limits of a shifted path.
* `TauCeti.Cadlag.measurable_shift`, `TauCeti.Cadlag.measurable_stop`,
  `TauCeti.Cadlag.measurable_concat`, `TauCeti.Cadlag.measurable_freeze`: Borel measurability.
* `TauCeti.Cadlag.measurable_shift₂`, `TauCeti.Cadlag.measurable_restart₂`: joint Borel
  measurability of the shift and of the restarted path in the time and the path.
* `TauCeti.Cadlag.continuousAt_shift`, `TauCeti.Cadlag.continuousAt_stop`,
  `TauCeti.Cadlag.continuousAt_concat`: J1 continuity at paths continuous at the cut time.
* `TauCeti.Cadlag.continuousAt_shift₂`: joint continuity of the shift in the time and the path.
* `TauCeti.Cadlag.continuousAt_shift_iff`, `TauCeti.Cadlag.continuousAt_shift₂_iff`,
  `TauCeti.Cadlag.continuousAt_stop_iff`, `TauCeti.Cadlag.continuousAt_concat_iff`: the exact points
  of J1 continuity.
* `Filter.Tendsto.cadlagConcat_of_inseparable`: convergence of concatenations when the second
  limit path starts from the value of the first one at the cut time.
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
open scoped ENNReal NNReal Topology Uniformity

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

/-- The left limits of a shifted path after time `0` are those of the path. -/
@[simp] theorem leftLim_shift [T2Space E] (t : ℝ≥0) (x : Cadlag E) {s : ℝ≥0} (hs : 0 < s) :
    Function.leftLim (shift t x) s = Function.leftLim x (t + s) := by
  have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs⟩
  refine leftLim_eq_of_tendsto ?_
  refine Tendsto.congr (fun u ↦ (shift_apply t x u).symm) <|
    (x.isCadlag.tendsto_nhdsLT_leftLim (t + s)).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · exact ((continuous_const_add t).tendsto s).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with u (hu : u < s) using by simpa using hu

/-- Freezing a path at its left limit at `s` makes it continuous at `s`. -/
@[simp] theorem continuousAt_coe_concat_const_leftLim (s : ℝ≥0) (x : Cadlag E) :
    ContinuousAt (concat s x (const (Function.leftLim x s))) s := by
  rw [continuousAt_coe_concat_iff, const_apply]
  exact x.isCadlag.tendsto_nhdsLT_leftLim s

/-- The path `x` frozen at its left limit at `t`: it follows `x` before time `t` and stays at the
left limit of `x` at `t` from then on. This removes the jump at `t`, so it is an element of the
subtype of the paths continuous at `t`. For `t = 0` it is the constant path at `x 0`. -/
noncomputable def freeze (t : ℝ≥0) (x : Cadlag E) : {y : Cadlag E // ContinuousAt y t} :=
  ⟨concat t x (const (Function.leftLim x t)), continuousAt_coe_concat_const_leftLim t x⟩

/-- The frozen path is the concatenation at `t` of the path and of the constant path at its left
limit. -/
@[simp] theorem coe_freeze (t : ℝ≥0) (x : Cadlag E) :
    (freeze t x : Cadlag E) = concat t x (const (Function.leftLim x t)) := (rfl)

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
/-- A path shifted by a time, both depending measurably on a parameter, depends measurably on the
parameter. -/
@[fun_prop]
theorem _root_.Measurable.cadlagShift {α : Type*} [MeasurableSpace α] {f : α → ℝ≥0}
    {g : α → Cadlag E} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a ↦ shift (f a) (g a) :=
  measurable_shift₂.comp (hf.prodMk hg)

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

omit [MeasurableSpace E] [BorelSpace E] in
/-- For a second-countable state space, freezing at the left limit at `t` is Borel measurable on
half-line càdlàg paths. -/
theorem measurable_freeze (t : ℝ≥0) : Measurable (freeze (E := E) t) := by
  borelize E
  have hlim : Measurable fun x : Cadlag E ↦ const (Function.leftLim x t) :=
    measurable_iff_eval.2 fun _ ↦ by simpa using measurable_leftLim t
  exact measurable_comap_iff.2 <| by
    simpa [Function.comp_def] using (measurable_concat t).comp (measurable_id.prodMk hlim)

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

/-- Shifting by `s` is J1 continuous at a path exactly when the path is continuous at `s`. -/
@[simp] theorem continuousAt_shift_iff {x : Cadlag E} :
    ContinuousAt (shift s) x ↔ ContinuousAt x s := by
  refine ⟨fun h ↦ continuousAt_eval_iff.1 ?_, continuousAt_shift⟩
  simpa [Function.comp_def] using (continuous_eval_zero (E := E)).continuousAt.comp h

/-- The shift is jointly J1 continuous in the time and the path at `(s, x)` exactly when `x` is
continuous at `s`. -/
@[simp] theorem continuousAt_shift₂_iff {x : Cadlag E} :
    ContinuousAt (fun p : ℝ≥0 × Cadlag E ↦ shift p.1 p.2) (s, x) ↔ ContinuousAt x s :=
  ⟨fun h ↦ continuousAt_shift_iff.1 (h.comp (f := fun x ↦ (s, x)) (by fun_prop)),
    continuousAt_shift₂⟩

/-- Stopping at `s` is J1 continuous at a path exactly when the path is continuous at `s`. -/
@[simp] theorem continuousAt_stop_iff {x : Cadlag E} :
    ContinuousAt (stop s) x ↔ ContinuousAt x s := by
  refine ⟨fun h ↦ continuousAt_eval_iff.1 ?_, continuousAt_stop⟩
  -- The stopped path is constant after `s`, hence continuous at `s + 1`, where its value is `x s`.
  have hc : ContinuousAt (stop s x) (s + 1) := by
    rw [← concat_const_eq_stop, continuousAt_coe_concat_iff_of_gt (lt_add_one s), coe_const]
    exact continuousAt_const
  simpa [Function.comp_def] using (continuousAt_eval_iff.2 hc).comp h

/-- If concatenation at `s` is J1 continuous at `(x, y)` and `x` jumps at `s`, then `y` starts from
the value of `x` at `s`, up to inseparability. -/
private theorem inseparable_of_continuousAt_concat {x y : Cadlag E}
    (h : ContinuousAt (fun p : Cadlag E × Cadlag E ↦ concat s p.1 p.2) (x, y))
    (hx : ¬ContinuousAt x s) : Inseparable (x s) (y 0) := by
  rcases eq_zero_or_pos s with rfl | hs
  · exact absurd x.continuousAt_zero hx
  have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs⟩
  -- The dilation of ratio `c n > 1` moves the time `s` of `x` to the earlier time `(c n)⁻¹ * s`.
  obtain ⟨c, -, hc1, hc⟩ := exists_seq_strictAnti_tendsto (1 : ℝ≥0)
  have hc0 (n : ℕ) : 0 < c n := one_pos.trans (hc1 n)
  have hxc : Tendsto (fun n ↦ x.timeChange (.mulLeft₀ (c n) (hc0 n))) atTop (𝓝 x) :=
    tendsto_timeChange (fun t ↦ by simpa using hc.mul_const t) x
  have hu : Tendsto (fun n ↦ (c n)⁻¹ * s) atTop (𝓝 s) := by
    simpa using (hc.inv₀ one_ne_zero).mul_const s
  have hlt (n : ℕ) : (c n)⁻¹ * s < s :=
    mul_lt_of_lt_one_left hs (inv_lt_one_of_one_lt₀ (hc1 n))
  by_contra hy
  -- The complement of the closure of `x s` contains the value `y 0` of the concatenation at `s` and
  -- its left limit there, so it contains the values near `s` of the concatenations close to it.
  have hU : ∀ b, ¬Inseparable (x s) b → (closure {x s})ᶜ ∈ 𝓝 b := fun b hb ↦
    isClosed_closure.compl_mem_nhds fun h ↦ hb (specializes_iff_mem_closure.2 h).inseparable
  have hlim : Function.leftLim (concat s x y) s = Function.leftLim x s :=
    leftLim_congr_of_lt ⟨_, (concat s x y).isCadlag.tendsto_nhdsLT_leftLim s⟩
      fun _ ↦ concat_apply_of_lt
  have hleft : ¬Inseparable (x s) (Function.leftLim (concat s x y) s) := fun h ↦
    hx (x.isCadlag.inseparable_leftLim_iff.1 (hlim ▸ h.symm))
  have hev := eventually_nhds_apply_mem (x := concat s x y) (t := s) (hU _ hleft)
    (by simpa using hU _ hy)
  have hval (n : ℕ) : concat s (x.timeChange (.mulLeft₀ (c n) (hc0 n))) y ((c n)⁻¹ * s) = x s := by
    simp [hlt, (hc0 n).ne']
  have hout : ∀ᶠ n in atTop, concat s (x.timeChange (.mulLeft₀ (c n) (hc0 n))) y ((c n)⁻¹ * s) ∈
      (closure {x s})ᶜ :=
    ((h.tendsto.comp (hxc.prodMk_nhds tendsto_const_nhds)).prodMk_nhds hu).eventually hev
  obtain ⟨n, hn⟩ := hout.exists
  rw [hval] at hn
  exact hn (subset_closure (mem_singleton (x s)))

section Inseparable

variable {x y : ι → Cadlag E} {x₀ y₀ : Cadlag E} {r φ : ι → ℝ≥0 ≃o ℝ≥0}

/-- Let `r` align `x i` with `x₀`, let `φ i` send `s` to `min s (r i s)`, and let
`(r i)⁻¹ (φ i t) → s` jointly in `i` and `t → s`. Then just before `s` the concatenation of `x i`
and `y i` read through `φ i` is close to that of `x₀` and `y₀`: both are close to the left limit of
`x₀`. -/
private theorem tendsto_concat_nhdsLT
    (hxr : TendstoLocallyUniformly (fun i t ↦ x i (r i t)) x₀ l)
    (hφs : ∀ i, φ i s = min s (r i s))
    (hσ : Tendsto (fun p : ι × ℝ≥0 ↦ (r p.1).symm (φ p.1 p.2)) (l ×ˢ 𝓝 s) (𝓝 s)) :
    Tendsto (fun p : ι × ℝ≥0 ↦ (concat s x₀ y₀ p.2, concat s (x p.1) (y p.1) (φ p.1 p.2)))
      (l ×ˢ 𝓝[<] s) (𝓤 E) := by
  have hx₀ := x₀.isCadlag.tendsto_nhdsLT_leftLim s
  have hlt : ∀ᶠ p : ι × ℝ≥0 in l ×ˢ 𝓝[<] s, p.2 < s := tendsto_snd.eventually self_mem_nhdsWithin
  have hφlt {p : ι × ℝ≥0} (hp : p.2 < s) : φ p.1 p.2 < min s (r p.1 s) :=
    hφs p.1 ▸ (φ p.1).strictMono hp
  have hσ' := hσ.mono_left (prod_mono le_rfl (nhdsWithin_le_nhds (s := Iio s)))
  have hσlt : ∀ᶠ p : ι × ℝ≥0 in l ×ˢ 𝓝[<] s, (r p.1).symm (φ p.1 p.2) ∈ Iio s := by
    filter_upwards [hlt] with p hp
    exact (r p.1).symm_apply_lt.2 ((hφlt hp).trans_le (min_le_right _ _))
  have hx := hxr.tendsto_apply_of_tendsto tendsto_fst hσ'
    (hx₀.comp (tendsto_nhdsWithin_iff.2 ⟨hσ', hσlt⟩))
  refine (((hx₀.comp tendsto_snd).prodMk_nhds hx).congr' ?_).mono_right (nhds_le_uniformity _)
  filter_upwards [hlt] with p hp
  simp [hp, (hφlt hp).trans_le (min_le_left _ _)]

/-- Let `r` align `x i` with `x₀`, let `y i → y₀`, let `y₀` start from the value of `x₀` at `s`, up
to inseparability, let `φ i` send `s` to `min s (r i s)`, and let `φ i t → s` and
`(r i)⁻¹ (φ i t) → s` jointly in `i` and `t → s`. Then just after `s`, and at `s`, the concatenation
of `x i` and `y i` read through `φ i` is close to that of `x₀` and `y₀`: both are close to the value
of `x₀` at `s`. -/
private theorem tendsto_concat_nhdsGE
    (hxr : TendstoLocallyUniformly (fun i t ↦ x i (r i t)) x₀ l) (hy : Tendsto y l (𝓝 y₀))
    (h : Inseparable (x₀ s) (y₀ 0)) (hφs : ∀ i, φ i s = min s (r i s))
    (hφ : Tendsto (fun p : ι × ℝ≥0 ↦ φ p.1 p.2) (l ×ˢ 𝓝 s) (𝓝 s))
    (hσ : Tendsto (fun p : ι × ℝ≥0 ↦ (r p.1).symm (φ p.1 p.2)) (l ×ˢ 𝓝 s) (𝓝 s)) :
    Tendsto (fun p : ι × ℝ≥0 ↦ (concat s x₀ y₀ p.2, concat s (x p.1) (y p.1) (φ p.1 p.2)))
      (l ×ˢ 𝓝[≥] s) (𝓤 E) := by
  have hle : l ×ˢ 𝓝[≥] s ≤ l ×ˢ 𝓝 s := prod_mono le_rfl nhdsWithin_le_nhds
  have hge : ∀ᶠ p : ι × ℝ≥0 in l ×ˢ 𝓝[≥] s, s ≤ p.2 := tendsto_snd.eventually self_mem_nhdsWithin
  have h₁ : Tendsto (fun p : ι × ℝ≥0 ↦ concat s x₀ y₀ p.2) (l ×ˢ 𝓝[≥] s) (𝓝 (y₀ 0)) := by
    simpa [Function.comp_def] using (isRightContinuous_iff_continuousWithinAt_Ici.1
      (concat s x₀ y₀).isCadlag.isRightContinuous s).tendsto.comp tendsto_snd
  refine (h₁.prodMk_nhds ?_).mono_right (nhds_le_uniformity _)
  simp only [concat_apply]
  refine Tendsto.if ?_ ?_
  · -- While the clock `φ i` is before `s`, it is after `r i s`: read `x₀` from `s` on.
    have hσ' := hσ.mono_left ((inf_le_left (b := 𝓟 {p | φ p.1 p.2 < s})).trans hle)
    have hσge : ∀ᶠ p in l ×ˢ 𝓝[≥] s ⊓ 𝓟 {p | φ p.1 p.2 < s},
        (r p.1).symm (φ p.1 p.2) ∈ Ici s := by
      filter_upwards [hge.filter_mono inf_le_left, mem_inf_of_right (mem_principal_self _)]
        with p hp hp'
      have hmin : min s (r p.1 s) ≤ φ p.1 p.2 := hφs p.1 ▸ (φ p.1).monotone hp
      exact (r p.1).le_symm_apply.2 ((min_le_iff.1 hmin).resolve_left (not_le.2 hp'))
    simpa [← h.nhds_eq] using hxr.tendsto_apply_of_tendsto (tendsto_fst.mono_left inf_le_left) hσ'
      ((isRightContinuous_iff_continuousWithinAt_Ici.1 x₀.isCadlag.isRightContinuous
        s).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hσ', hσge⟩))
  · have h₂ : Tendsto (fun p : ι × ℝ≥0 ↦ (y p.1, φ p.1 p.2 - s)) (l ×ˢ 𝓝[≥] s) (𝓝 (y₀, 0)) := by
      refine (hy.comp tendsto_fst).prodMk_nhds ?_
      simpa using (hφ.mono_left hle).sub_const s
    exact ((continuousAt_eval₂_iff.2 y₀.continuousAt_zero).tendsto.comp h₂).mono_left inf_le_left

/-- **Concatenation at a jump.** If `x i → x₀` and `y i → y₀` in the J1 topology and `y₀` starts
from the value of `x₀` at `s`, up to inseparability, then the concatenations at `s` converge, even
if `x₀` jumps at `s`. -/
theorem _root_.Filter.Tendsto.cadlagConcat_of_inseparable (hx : Tendsto x l (𝓝 x₀))
    (hy : Tendsto y l (𝓝 y₀)) (h : Inseparable (x₀ s) (y₀ 0)) :
    Tendsto (fun i ↦ concat s (x i) (y i)) l (𝓝 (concat s x₀ y₀)) := by
  rcases eq_zero_or_pos s with rfl | hs
  · simpa using hy
  obtain ⟨r, hr, hxr⟩ := tendsto_iff_exists_orderIso_tendstoLocallyUniformly.1 hx
  obtain ⟨q, hq, hyq⟩ := tendsto_iff_exists_orderIso_tendstoLocallyUniformly.1 hy
  -- The clock `φ i` follows `r i`, then `q i` from the time `min s (r i s)` on.
  obtain ⟨φ, hφs, hφ, hφr, hφq⟩ := OrderIso.exists_tendsto_splice (c := fun i ↦ min s (r i s)) hs
    (fun t _ ↦ hr t) hq (fun i ↦ lt_min hs (pos_of_gt ((r i).strictMono hs)))
    (by simpa using (tendsto_const_nhds (x := s)).min (hr s))
  have hφ' (t : ℝ≥0) : Tendsto (fun p : ι × ℝ≥0 ↦ φ p.1 p.2) (l ×ˢ 𝓝 t) (𝓝 t) :=
    Eventually.tendsto_prod_nhds_of_monotone (.of_forall fun i ↦ (φ i).monotone) hφ continuousAt_id
  refine tendsto_iff_exists_orderIso_tendstoLocallyUniformly.2 ⟨φ, hφ,
    tendstoLocallyUniformly_iff_forall_tendsto.2 fun t ↦ ?_⟩
  rcases lt_trichotomy t s with ht | rfl | ht
  · refine (tendstoLocallyUniformly_iff_forall_tendsto.1 hxr t).congr' ?_
    filter_upwards [hφr t ht, tendsto_snd.eventually (Iio_mem_nhds ht),
      (hφ' t).eventually_lt_const ht] with p h₁ h₂ h₃
    rw [concat_apply_of_lt h₂, concat_apply_of_lt h₃, h₁]
  · have hr' : Tendsto (fun p : ι × ℝ≥0 ↦ (r p.1).symm p.2) (l ×ˢ 𝓝 t) (𝓝 t) :=
      Eventually.tendsto_prod_nhds_of_monotone (.of_forall fun i ↦ (r i).symm.monotone)
        (OrderIso.tendsto_symm_apply (e₀ := .refl _) hr) continuousAt_id
    have hσ := hr'.comp (tendsto_fst.prodMk (hφ' t))
    rw [← nhdsLT_sup_nhdsGE, prod_sup, tendsto_sup]
    exact ⟨tendsto_concat_nhdsLT hxr hφs hσ, tendsto_concat_nhdsGE hxr hy h hφs (hφ' t) hσ⟩
  · refine ((tendstoLocallyUniformly_iff_forall_tendsto.1 hyq (t - s)).comp
      (tendsto_fst.prodMk (tendsto_snd.sub_const s))).congr' ?_
    filter_upwards [hφq t ht, tendsto_snd.eventually (Ioi_mem_nhds ht)] with p h₁ h₂
    simp [h₁, concat_apply_of_le (mem_Ioi.1 h₂).le]

end Inseparable

/-- Concatenation at `s` is J1 continuous at `(x, y)` exactly when `x` is continuous at `s` or `y`
starts from the value of `x` at `s`, up to inseparability. -/
@[simp] theorem continuousAt_concat_iff {x y : Cadlag E} :
    ContinuousAt (fun p : Cadlag E × Cadlag E ↦ concat s p.1 p.2) (x, y) ↔
      ContinuousAt x s ∨ Inseparable (x s) (y 0) :=
  ⟨fun h ↦ or_iff_not_imp_left.2 (inseparable_of_continuousAt_concat h),
    fun h ↦ h.elim continuousAt_concat
      ((continuousAt_fst (p := (x, y))).tendsto.cadlagConcat_of_inseparable continuousAt_snd)⟩

end Continuity

end TauCeti.Cadlag
