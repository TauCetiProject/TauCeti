/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.HittingTime
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import TauCeti.Topology.ContinuousMap.RunningInf
public import TauCeti.Topology.PathSpace.Moore
import TauCeti.Probability.Process.HittingTime
import TauCeti.Topology.ContinuousMap.Stopped

/-!
# Continuous explorations by Moore paths

A **run** in a topological space `X` is a continuous family `s ↦ W s` of Moore paths in `X`,
indexed by an exploration time `s ∈ [0, ∞)`: an element of `C([0, ∞), MoorePath X)` with the
compact-open topology (for metric `X`, local uniform convergence in the exploration time for the
distance of stopped paths). The length
`W.life s` of the path `W s` is the **lifetime** at time `s`, and its endpoint `W.tip s` is the
**tip**. Path-valued processes such as the Brownian snake, which erase and regrow a path along a
lifetime process, are random runs.

For two exploration times `s, t`, the **minimal lifetime** `W.lifeMin s t` is the least lifetime on
the interval between them. A run is **coherent**, or has the *snake property*, when any two of its
paths agree up to the minimal lifetime between their exploration times: whatever was erased between
them was regrown from the common part. The minimal lifetime depends continuously on the run and on
both times (`TauCeti.BrownianSnake.Run.continuous_lifeMin`), and for Hausdorff `X` coherence is a
closed condition (`TauCeti.BrownianSnake.Run.isClosed_setOf_coherent`). Freezing a run at a time
and shifting its origin of time are continuous operations that preserve coherence; more generally,
reparametrizing time by any continuous map does (`TauCeti.BrownianSnake.Run.Coherent.comp`).

The **duration** `W.duration` is the supremum of the times of positive lifetime; when these times
are bounded, the lifetime is `0` from the duration on. The **first zero**
`W.firstZero` is the first time of zero lifetime, `∞` if there is none, that is, the hitting time
of `0` by the lifetime (`Function.hittingAfter`); its finite-valued version is the **erasure time**
`W.erasure`. All three are Borel functions of the run.
In `ℝ≥0` the supremum of an unbounded set is `0`, so a duration of `0` does not by itself say that
the lifetime returns to `0`.

When `X` is Polish, so is the space of runs (`ContinuousMap.instPolishSpace`), and runs carry the
Borel σ-algebra (`ContinuousMap.measurableSpace`).

## Main declarations

* `TauCeti.BrownianSnake.Run`: continuous families of Moore paths.
* `TauCeti.BrownianSnake.Run.life`, `TauCeti.BrownianSnake.Run.tip`,
  `TauCeti.BrownianSnake.Run.lifeMin`: the lifetime, the tip and the minimal lifetime between two
  times.
* `TauCeti.BrownianSnake.Run.Coherent`: the snake property, and
  `TauCeti.BrownianSnake.Run.isClosed_setOf_coherent`.
* `TauCeti.BrownianSnake.Run.freeze`, `TauCeti.BrownianSnake.Run.shift`: freezing and shifting.
* `TauCeti.BrownianSnake.Run.duration`, with `TauCeti.BrownianSnake.Run.le_duration` and
  `TauCeti.BrownianSnake.Run.life_duration`.
* `TauCeti.BrownianSnake.Run.measurable_duration`, `TauCeti.BrownianSnake.Run.measurable_firstZero`,
  `TauCeti.BrownianSnake.Run.measurable_erasure`.

## References

* J.-F. Le Gall, *Spatial Branching Processes, Random Snakes and Partial Differential
  Equations*, Lectures in Mathematics ETH Zürich, Birkhäuser, 1999, §IV.1.
-/

public noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace TauCeti.BrownianSnake

/-- A **run** in `X`: a continuous family `s ↦ W s` of Moore paths in `X`, indexed by the
exploration time `s ∈ [0, ∞)`, with the compact-open topology. -/
abbrev Run (X : Type*) [TopologicalSpace X] := C(ℝ≥0, MoorePath X)

namespace Run

variable {X : Type*} [TopologicalSpace X] {W : Run X} {s t u : ℝ≥0}

/-! ### Lifetime, tip and evaluation -/

/-- The **lifetime** of a run: the length of its path at each exploration time. -/
def life (W : Run X) : C(ℝ≥0, ℝ≥0) where
  toFun s := (W s).length
  continuous_toFun := by fun_prop

@[simp]
theorem life_apply (W : Run X) (s : ℝ≥0) : W.life s = (W s).length :=
  (rfl)

/-- The **tip** of a run: the endpoint of its path at each exploration time. -/
def tip (W : Run X) : C(ℝ≥0, X) where
  toFun s := (W s).target
  continuous_toFun := by fun_prop

@[simp]
theorem tip_apply (W : Run X) (s : ℝ≥0) : W.tip s = (W s).target :=
  (rfl)

/-- The lifetime depends continuously on the run. -/
@[fun_prop]
theorem continuous_life : Continuous (life : Run X → C(ℝ≥0, ℝ≥0)) :=
  ContinuousMap.continuous_of_continuous_uncurry _ <| by
    simpa only [Function.uncurry_def, life_apply] using
      (by fun_prop : Continuous fun p : Run X × ℝ≥0 ↦ (p.1 p.2).length)

/-- The tip depends continuously on the run. -/
@[fun_prop]
theorem continuous_tip : Continuous (tip : Run X → C(ℝ≥0, X)) :=
  ContinuousMap.continuous_of_continuous_uncurry _ <| by
    simpa only [Function.uncurry_def, tip_apply] using
      (by fun_prop : Continuous fun p : Run X × ℝ≥0 ↦ (p.1 p.2).target)

/-- A run evaluated at an exploration time and a spatial parameter is jointly continuous in the
run, the time and the parameter. -/
theorem continuous_eval_eval : Continuous fun p : Run X × ℝ≥0 × ℝ≥0 ↦ p.1 p.2.1 p.2.2 := by
  fun_prop

/-! ### The minimal lifetime between two exploration times -/

/-- The **minimal lifetime** between two exploration times: the least lifetime on the interval
between them. In a coherent run, the paths at the two times agree up to this length. -/
def lifeMin (W : Run X) (s t : ℝ≥0) : ℝ≥0 :=
  W.life.uIccInf s t

theorem lifeMin_def (W : Run X) (s t : ℝ≥0) : W.lifeMin s t = sInf (W.life '' uIcc s t) :=
  W.life.uIccInf_def s t

theorem lifeMin_of_le (W : Run X) (h : s ≤ t) : W.lifeMin s t = sInf (W.life '' Icc s t) := by
  rw [lifeMin_def, uIcc_of_le h]

theorem lifeMin_comm (W : Run X) (s t : ℝ≥0) : W.lifeMin s t = W.lifeMin t s :=
  W.life.uIccInf_comm s t

@[simp]
theorem lifeMin_self (W : Run X) (s : ℝ≥0) : W.lifeMin s s = W.life s :=
  W.life.uIccInf_self s

/-- The minimal lifetime is attained between the two times. -/
theorem exists_mem_uIcc_life_eq_lifeMin (W : Run X) (s t : ℝ≥0) :
    ∃ r ∈ uIcc s t, W.life r = W.lifeMin s t :=
  W.life.exists_mem_uIcc_eq_uIccInf s t

theorem lifeMin_le (W : Run X) {r : ℝ≥0} (hr : r ∈ uIcc s t) : W.lifeMin s t ≤ W.life r :=
  W.life.uIccInf_le hr

/-- The minimal lifetime is the greatest lower bound of the lifetimes between the two times. -/
theorem le_lifeMin_iff {a : ℝ≥0} : a ≤ W.lifeMin s t ↔ ∀ r ∈ uIcc s t, a ≤ W.life r :=
  ContinuousMap.le_uIccInf_iff

theorem lifeMin_le_life_left (W : Run X) (s t : ℝ≥0) : W.lifeMin s t ≤ W.life s :=
  W.lifeMin_le left_mem_uIcc

theorem lifeMin_le_life_right (W : Run X) (s t : ℝ≥0) : W.lifeMin s t ≤ W.life t :=
  W.lifeMin_le right_mem_uIcc

/-- The minimal lifetime from time `0` is the running infimum of the lifetime. -/
theorem lifeMin_zero_left (W : Run X) (t : ℝ≥0) : W.lifeMin 0 t = W.life.runningInf t := by
  rw [lifeMin_def, ← ContinuousMap.uIccInf_def, ← bot_eq_zero, ContinuousMap.uIccInf_bot_left]

/-- The minimal lifetime is jointly continuous in the run and both exploration times. -/
theorem continuous_lifeMin : Continuous fun p : Run X × ℝ≥0 × ℝ≥0 ↦ p.1.lifeMin p.2.1 p.2.2 :=
  (continuous_life.comp continuous_fst).uIccInf (by fun_prop) (by fun_prop)

/-- The minimal lifetime of a continuous family of runs between continuously varying times is
continuous. -/
@[fun_prop]
protected theorem _root_.Continuous.run_lifeMin {Y : Type*} [TopologicalSpace Y] {f : Y → Run X}
    {a b : Y → ℝ≥0} (hf : Continuous f) (ha : Continuous a) (hb : Continuous b) :
    Continuous fun y ↦ (f y).lifeMin (a y) (b y) :=
  continuous_lifeMin.comp (f := fun y ↦ (f y, a y, b y)) (by fun_prop)

/-- The lifetime of a run reparametrized by `φ` is the lifetime reparametrized by `φ`. -/
@[simp]
theorem life_comp (W : Run X) (φ : C(ℝ≥0, ℝ≥0)) : life (W.comp φ) = W.life.comp φ := by
  ext1 s
  simp

/-- Reparametrizing time by a continuous map can only lower the minimal lifetime. -/
theorem lifeMin_comp_le (W : Run X) (φ : C(ℝ≥0, ℝ≥0)) (a b : ℝ≥0) :
    lifeMin (W.comp φ) a b ≤ W.lifeMin (φ a) (φ b) := by
  refine le_lifeMin_iff.2 fun r hr ↦ ?_
  -- By the intermediate value theorem, `φ` covers the interval between `φ a` and `φ b`.
  obtain ⟨r', hr', rfl⟩ := intermediate_value_uIcc φ.continuous.continuousOn hr
  simpa only [life_comp, ContinuousMap.comp_apply] using lifeMin_le (W.comp φ) hr'

/-- The minimal lifetime of a run reparametrized by a continuous nondecreasing map `φ` is the
minimal lifetime between the reparametrized times. -/
theorem lifeMin_comp_of_monotone (W : Run X) {φ : C(ℝ≥0, ℝ≥0)} (hφ : Monotone φ) (a b : ℝ≥0) :
    lifeMin (W.comp φ) a b = W.lifeMin (φ a) (φ b) := by
  have h : φ '' uIcc a b = uIcc (φ a) (φ b) :=
    φ.continuous.continuousOn.image_uIcc_of_monotoneOn (hφ.monotoneOn _)
  rw [lifeMin_def, lifeMin_def, ← h, ← image_comp, life_comp, ContinuousMap.coe_comp]

/-! ### Freezing and shifting -/

/-- The run `W` **frozen** at time `s`: it follows `W` up to time `s` and stays at `W s`. -/
def freeze (W : Run X) (s : ℝ≥0) : Run X :=
  stopAt s W

@[simp]
theorem freeze_apply (W : Run X) (s u : ℝ≥0) : W.freeze s u = W (min u s) :=
  stopAt_apply s W u

private theorem freeze_eq_comp (W : Run X) (s : ℝ≥0) :
    W.freeze s = W.comp ⟨fun u ↦ min u s, by fun_prop⟩ := by
  ext1 u
  simp

/-- The run `W` **shifted** by `s`: the run `W` observed from time `s` on. -/
def shift (W : Run X) (s : ℝ≥0) : Run X :=
  W.comp ⟨fun u ↦ s + u, by fun_prop⟩

@[simp]
theorem shift_apply (W : Run X) (s u : ℝ≥0) : W.shift s u = W (s + u) :=
  (rfl)

private theorem shift_eq_comp (W : Run X) (s : ℝ≥0) :
    W.shift s = W.comp ⟨fun u ↦ s + u, by fun_prop⟩ :=
  (rfl)

@[simp]
theorem freeze_freeze (W : Run X) (s t : ℝ≥0) : (W.freeze s).freeze t = W.freeze (min t s) :=
  stopAt_stopAt t s W

@[simp]
theorem shift_shift (W : Run X) (s t : ℝ≥0) : (W.shift s).shift t = W.shift (s + t) := by
  ext1 u
  simp [add_assoc]

@[simp]
theorem shift_zero (W : Run X) : W.shift 0 = W := by
  ext1 u
  simp

/-- Freezing is jointly continuous in the run and the time. -/
theorem continuous_freeze : Continuous fun p : Run X × ℝ≥0 ↦ p.1.freeze p.2 :=
  continuous_uncurry_stopAt.comp continuous_swap

/-- Shifting is jointly continuous in the run and the time. -/
theorem continuous_shift : Continuous fun p : Run X × ℝ≥0 ↦ p.1.shift p.2 :=
  ContinuousMap.continuous_of_continuous_uncurry _ <| by
    simpa only [Function.uncurry_def, shift_apply] using
      (by fun_prop : Continuous fun q : (Run X × ℝ≥0) × ℝ≥0 ↦ q.1.1 (q.1.2 + q.2))

/-- A continuous family of runs frozen at continuously varying times is continuous. -/
@[fun_prop]
protected theorem _root_.Continuous.run_freeze {Y : Type*} [TopologicalSpace Y] {f : Y → Run X}
    {a : Y → ℝ≥0} (hf : Continuous f) (ha : Continuous a) : Continuous fun y ↦ (f y).freeze (a y) :=
  continuous_freeze.comp (f := fun y ↦ (f y, a y)) (by fun_prop)

/-- A continuous family of runs shifted by continuously varying times is continuous. -/
@[fun_prop]
protected theorem _root_.Continuous.run_shift {Y : Type*} [TopologicalSpace Y] {f : Y → Run X}
    {a : Y → ℝ≥0} (hf : Continuous f) (ha : Continuous a) : Continuous fun y ↦ (f y).shift (a y) :=
  continuous_shift.comp (f := fun y ↦ (f y, a y)) (by fun_prop)

/-- The minimal lifetime of a frozen run is the minimal lifetime between the frozen times. -/
@[simp]
theorem lifeMin_freeze (W : Run X) (s a b : ℝ≥0) :
    (W.freeze s).lifeMin a b = W.lifeMin (min a s) (min b s) := by
  rw [freeze_eq_comp, lifeMin_comp_of_monotone W fun _ _ h ↦ min_le_min_right s h]
  simp only [ContinuousMap.coe_mk]

/-- The minimal lifetime of a shifted run is the minimal lifetime between the shifted times. -/
@[simp]
theorem lifeMin_shift (W : Run X) (s a b : ℝ≥0) :
    (W.shift s).lifeMin a b = W.lifeMin (s + a) (s + b) := by
  rw [shift_eq_comp, lifeMin_comp_of_monotone W fun _ _ h ↦ add_le_add_right h s]
  simp only [ContinuousMap.coe_mk]

/-! ### Coherence -/

/-- A run is **coherent**, or has the *snake property*, if the paths at any two exploration times
agree up to the minimal lifetime between these times. -/
def Coherent (W : Run X) : Prop :=
  ∀ s t u, u ≤ W.lifeMin s t → W s u = W t u

theorem coherent_def : W.Coherent ↔ ∀ s t u, u ≤ W.lifeMin s t → W s u = W t u :=
  Iff.rfl

theorem Coherent.apply_eq (hW : W.Coherent) (hu : u ≤ W.lifeMin s t) : W s u = W t u :=
  hW s t u hu

/-- All the paths of a coherent run start at the same point. -/
theorem Coherent.source_eq (hW : W.Coherent) (s t : ℝ≥0) : (W s).source = (W t).source := by
  rw [MoorePath.source_def, MoorePath.source_def]
  exact hW.apply_eq zero_le

/-- Coherence tested at the spatial parameters `min u (W.lifeMin s t)`, which depend continuously on
the run. -/
theorem coherent_iff_apply_min_lifeMin :
    W.Coherent ↔ ∀ s t u, W s (min u (W.lifeMin s t)) = W t (min u (W.lifeMin s t)) :=
  ⟨fun hW _ _ _ ↦ hW.apply_eq (min_le_right _ _), fun h s t u hu ↦ by
    simpa only [min_eq_left hu] using h s t u⟩

/-- Coherence is a closed condition on runs in a Hausdorff space. -/
theorem isClosed_setOf_coherent [T2Space X] : IsClosed {W : Run X | W.Coherent} := by
  have h : {W : Run X | W.Coherent} = ⋂ (s) (t) (u),
      {W : Run X | W s (min u (W.lifeMin s t)) = W t (min u (W.lifeMin s t))} := by
    ext W
    simp only [mem_ofPred_eq, mem_iInter, coherent_iff_apply_min_lifeMin]
  rw [h]
  refine isClosed_iInter fun s ↦ isClosed_iInter fun t ↦ isClosed_iInter fun u ↦ ?_
  exact isClosed_eq (by fun_prop) (by fun_prop)

/-- A constant run is coherent. -/
theorem coherent_const (w : MoorePath X) : Coherent (ContinuousMap.const ℝ≥0 w) :=
  fun _ _ _ _ ↦ rfl

/-- A coherent run reparametrized by any continuous map of time is coherent. -/
theorem Coherent.comp (hW : W.Coherent) (φ : C(ℝ≥0, ℝ≥0)) : Coherent (W.comp φ) :=
  fun a b _ hu ↦ hW.apply_eq (hu.trans (W.lifeMin_comp_le φ a b))

/-- A frozen coherent run is coherent. -/
theorem Coherent.freeze (hW : W.Coherent) (s : ℝ≥0) : (W.freeze s).Coherent := by
  rw [freeze_eq_comp]
  exact hW.comp _

/-- A shifted coherent run is coherent. -/
theorem Coherent.shift (hW : W.Coherent) (s : ℝ≥0) : (W.shift s).Coherent := by
  rw [shift_eq_comp]
  exact hW.comp _

/-! ### Duration and first zero -/

/-- The **duration** of a run: the supremum of the times of positive lifetime. When these times are
bounded, the lifetime is `0` from the duration on. By the convention for suprema in `ℝ≥0`, the
duration is `0` when the lifetime is never positive and when it is positive at arbitrarily large
times. -/
def duration (W : Run X) : ℝ≥0 :=
  sSup {s | 0 < W.life s}

theorem duration_def (W : Run X) : W.duration = sSup {s | 0 < W.life s} :=
  (rfl)

/-- If the times of positive lifetime are bounded, they all come before the duration. -/
theorem le_duration (hW : BddAbove {s | 0 < W.life s}) (hs : 0 < W.life s) : s ≤ W.duration :=
  le_csSup hW hs

/-- The duration is at most any upper bound of the times of positive lifetime. -/
theorem duration_le (h : ∀ s, 0 < W.life s → s ≤ t) : W.duration ≤ t := by
  rw [duration_def]
  exact csSup_le' fun s hs ↦ h s hs

/-- If the times of positive lifetime are bounded, the duration is their least upper bound. -/
theorem duration_le_iff (hW : BddAbove {s | 0 < W.life s}) :
    W.duration ≤ t ↔ ∀ s, 0 < W.life s → s ≤ t :=
  ⟨fun h _ hs ↦ (le_duration hW hs).trans h, duration_le⟩

/-- If the times of positive lifetime are unbounded, the duration is `0`. -/
theorem duration_eq_zero_of_not_bddAbove (hW : ¬BddAbove {s | 0 < W.life s}) : W.duration = 0 := by
  rw [duration_def, csSup_of_not_bddAbove hW, sSup_empty, bot_eq_zero]

/-- If the times of positive lifetime are bounded, the lifetime vanishes at the duration. -/
theorem life_duration (hW : BddAbove {s | 0 < W.life s}) : W.life W.duration = 0 := by
  -- The times of positive lifetime form an open set, which does not contain its supremum.
  by_contra h
  obtain ⟨u, hdu, hu⟩ := exists_Ico_subset_of_mem_nhds
    ((isOpen_lt continuous_const W.life.continuous).mem_nhds (pos_iff_ne_zero.2 h)) (exists_gt _)
  obtain ⟨v, hdv, hvu⟩ := exists_between hdu
  exact hdv.not_ge (le_duration hW (hu ⟨hdv.le, hvu⟩))

/-- If the times of positive lifetime are bounded, the lifetime vanishes after the duration. -/
theorem life_eq_zero_of_duration_lt (hW : BddAbove {s | 0 < W.life s}) (hs : W.duration < s) :
    W.life s = 0 := by
  by_contra h
  exact hs.not_ge (le_duration hW (pos_iff_ne_zero.2 h))

/-- The duration is the supremum of the rational times of positive lifetime. -/
private theorem duration_eq_iSup_rat (W : Run X) :
    W.duration = ⨆ q : ℚ, if 0 < W.life (q : ℝ).toNNReal then (q : ℝ).toNNReal else 0 := by
  rcases eq_empty_or_nonempty {s | 0 < W.life s} with h | ⟨x₀, hx₀⟩
  · have h' (q : ℚ) : ¬0 < W.life (q : ℝ).toNNReal := fun hq ↦ h.subset hq
    rw [duration_def, h, sSup_empty, bot_eq_zero]
    simp only [h', ↓reduceIte, ciSup_const]
  -- The times of positive lifetime form an open set, so rational ones approximate each of them.
  have hopen : IsOpen {s | 0 < W.life s} := isOpen_lt continuous_const W.life.continuous
  rw [duration_def, ← sSup_range]
  refine csSup_eq_csSup_of_forall_exists_le (fun x hx ↦ ?_) ?_
  · obtain ⟨u, hxu, hu⟩ := exists_Ico_subset_of_mem_nhds (hopen.mem_nhds hx) (exists_gt x)
    obtain ⟨q, -, hxq, hqu⟩ := (NNReal.lt_iff_exists_rat_btwn x u).1 hxu
    have hq : 0 < W.life (q : ℝ).toNNReal := hu ⟨hxq.le, hqu⟩
    refine ⟨_, mem_range_self q, ?_⟩
    simp only [hq, ↓reduceIte]
    exact hxq.le
  · rintro _ ⟨q, rfl⟩
    dsimp only
    split_ifs with hq
    · exact ⟨_, hq, le_rfl⟩
    · exact ⟨x₀, hx₀, zero_le⟩

/-- The duration is a Borel function of the run. -/
@[fun_prop]
theorem measurable_duration : Measurable (duration : Run X → ℝ≥0) := by
  have hlife (t : ℝ≥0) : Measurable fun W : Run X ↦ W.life t :=
    ((continuous_eval_const t).comp continuous_life).measurable
  simp_rw [funext duration_eq_iSup_rat]
  exact .iSup fun q ↦ .ite (measurableSet_lt measurable_const (hlife _)) measurable_const
    measurable_const

/-- The **first zero** of the lifetime of a run, `∞` if the lifetime never vanishes: the hitting
time of `0` by the lifetime. -/
def firstZero (W : Run X) : ℝ≥0∞ :=
  Function.hittingAfter W.life {0} 0

theorem firstZero_def (W : Run X) : W.firstZero = Function.hittingAfter W.life {0} 0 :=
  (rfl)

-- `ℝ≥0∞` is by definition `WithTop ℝ≥0`, with the same order, top element, coercion from `ℝ≥0`
-- and Borel σ-algebra. The next proofs use this identification to apply lemmas on
-- `Function.hittingAfter`, whose values lie in `WithTop ℝ≥0`, to the first zero.

/-- The first zero is `∞` exactly when the lifetime never vanishes. -/
theorem firstZero_eq_top_iff : W.firstZero = ⊤ ↔ ∀ s, W.life s ≠ 0 := by
  rw [firstZero_def]
  exact Function.hittingAfter_eq_top_iff.trans (by simp)

/-- The first zero is at most `t` exactly when the lifetime vanishes by time `t`. -/
theorem firstZero_le_coe_iff : W.firstZero ≤ t ↔ ∃ s ≤ t, W.life s = 0 := by
  rw [firstZero_def, ← ENNReal.withTopSome_eq_ofNNReal]
  exact (isClosed_singleton.hittingAfter_le_iff_of_isRightContinuous
    (X := fun s (_ : Unit) ↦ W.life s) (ω := ()) W.life.continuous.isRightContinuous).trans
    (by simp)

/-- If the lifetime vanishes, it vanishes at its first zero. -/
theorem exists_firstZero_eq (h : ∃ s, W.life s = 0) :
    ∃ s : ℝ≥0, W.firstZero = s ∧ W.life s = 0 := by
  obtain ⟨s, hs, -, h0⟩ := isClosed_singleton.exists_hittingAfter_eq_of_isRightContinuous
    (X := fun s (_ : Unit) ↦ W.life s) (a := 0) (ω := ()) W.life.continuous.isRightContinuous
    (Function.hittingAfter_eq_top_iff.not.2 (by simpa using h))
  exact ⟨s, by rw [firstZero_def, ← ENNReal.withTopSome_eq_ofNNReal]; exact hs, h0⟩

/-- The **erasure time** of a run: the first zero of its lifetime, `0` if the lifetime never
vanishes. -/
def erasure (W : Run X) : ℝ≥0 :=
  W.firstZero.toNNReal

theorem erasure_def (W : Run X) : W.erasure = W.firstZero.toNNReal :=
  (rfl)

/-- If the lifetime vanishes, the first zero is the erasure time. -/
theorem coe_erasure (h : ∃ s, W.life s = 0) : (W.erasure : ℝ≥0∞) = W.firstZero := by
  obtain ⟨s, hs, -⟩ := exists_firstZero_eq h
  rw [erasure_def, hs, ENNReal.toNNReal_coe]

theorem erasure_le (hs : W.life s = 0) : W.erasure ≤ s := by
  rw [← ENNReal.coe_le_coe, coe_erasure ⟨s, hs⟩]
  exact firstZero_le_coe_iff.2 ⟨s, le_rfl, hs⟩

/-- If the lifetime vanishes, it vanishes at the erasure time. -/
theorem life_erasure (h : ∃ s, W.life s = 0) : W.life W.erasure = 0 := by
  obtain ⟨s, hs, h0⟩ := exists_firstZero_eq h
  rwa [erasure_def, hs, ENNReal.toNNReal_coe]

/-- The first zero is a Borel function of the run. -/
@[fun_prop]
theorem measurable_firstZero : Measurable (firstZero : Run X → ℝ≥0∞) := by
  simp only [funext firstZero_def]
  -- The Borel σ-algebra of `ℝ≥0∞` is by definition that of `WithTop ℝ≥0`.
  exact measurable_hittingAfter_of_isClosed (X := fun t (W : Run X) ↦ W.life t)
    (fun t ↦ ((continuous_eval_const t).comp continuous_life).measurable)
    (fun W ↦ W.life.continuous) isClosed_singleton 0

/-- The erasure time is a Borel function of the run. -/
@[fun_prop]
theorem measurable_erasure : Measurable (erasure : Run X → ℝ≥0) :=
  measurable_firstZero.ennreal_toNNReal

end Run

end TauCeti.BrownianSnake
