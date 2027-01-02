/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.TimeChange
public import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Topology.Order.Cadlag
import TauCeti.Topology.Order.LeftRightLim
import TauCeti.Data.Real.Supremum

/-!
# The running supremum of a real càdlàg path

For a real càdlàg path `x` on `ℝ≥0`, the running supremum `S t = sup_{s ≤ t} x s` is again a
càdlàg path, `TauCeti.Cadlag.runningSup x`. It is nondecreasing, starts at `x 0`, dominates `x`,
and at every time it is the larger of its own left limit and the current value of `x`
(`TauCeti.Cadlag.runningSup_eq_max_leftLim`). At a time in the closure of `{u | S u = x u}`, the
path reaches its running supremum, as a value or as a left limit
(`TauCeti.Cadlag.max_leftLim_eq_runningSup_of_mem_closure`).

The uniform path distance bounds the distance between running suprema
(`TauCeti.Cadlag.dist_runningSup_le`), including in extended distance
(`TauCeti.Cadlag.edist_runningSup_le`), and running suprema commute with evaluation after a time
change (`TauCeti.Cadlag.runningSup_timeChange_apply`). The path `x.runningSup` is continuous in
its time variable at `t` exactly when `x t` is at most the left limit of `x.runningSup` at `t`
(`TauCeti.Cadlag.continuousAt_runningSup_iff`), hence wherever `x` has no positive jump
(`TauCeti.Cadlag.continuousAt_runningSup_of_le_leftLim`), in particular wherever `x` is continuous
(`TauCeti.Cadlag.continuousAt_runningSup`).

The difference `S - x` is the *drawdown* of `x`, the distance of the path below its running
supremum. When `x` has no negative jumps (`x (u-) ≤ x u` for every `u`), the drawdown is lower
semicontinuous (`TauCeti.Cadlag.lowerSemicontinuous_runningSup_sub`): it is right-continuous, and
its left limit at a time is at least its value there, since the drawdown can only move up by a
downward jump of `x`. Consequently the zero set `{u | S u = x u}` of the drawdown, the set of
times at which `x` is at its supremum, is closed (`TauCeti.Cadlag.isClosed_setOf_runningSup_eq`),
and on a compact interval the drawdown attains its infimum, so the interval meets the zero set
exactly when that infimum vanishes (`TauCeti.Cadlag.exists_runningSup_eq_iff_sInf_eq_zero`). The
path itself is upper semicontinuous, so it attains its supremum over `[0, t]`, and `S t < a` exactly
when `x s < a` for every `s ≤ t` (`TauCeti.Cadlag.runningSup_lt_iff`).
These are the path properties underlying the excursion theory of a Lévy process without negative
jumps below its supremum.

Without the hypothesis on the jumps the zero set need not be closed: for
`x s = s - 2 · 1_{[1, ∞)}(s)` it contains `[0, 1)` but not `1`.

## References

* J. Bertoin, *Lévy Processes*, Cambridge University Press, 1996, Chapter VI.
* T. Duquesne and J.-F. Le Gall, *Random trees, Lévy processes and spatial branching
  processes*, Astérisque 281, 2002, §1.1, p. 20.
-/

public section

open Filter Function Set
open scoped ENNReal NNReal Topology

namespace TauCeti

namespace Cadlag

variable (x : Cadlag ℝ) {s t : ℝ≥0}

/-- A real càdlàg path is bounded above on every initial segment `[0, t]`. -/
theorem bddAbove_image_Iic (t : ℝ≥0) : BddAbove (x '' Iic t) :=
  (isBounded_image_of_isCadlag_of_isCompact x.isCadlag
    (Set.Icc_bot (a := t) ▸ isCompact_Icc)).bddAbove

private theorem monotone_sSup_image_Iic : Monotone fun t : ℝ≥0 ↦ sSup (x '' Iic t) :=
  fun _ t hst ↦ csSup_le_csSup (x.bddAbove_image_Iic t) ((nonempty_Iic).image _)
    (image_mono (Iic_subset_Iic.2 hst))

private theorem isRightContinuous_sSup_image_Iic :
    IsRightContinuous fun t : ℝ≥0 ↦ sSup (x '' Iic t) := by
  intro t
  have hmono := x.monotone_sSup_image_Iic
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with v hv using ha.trans_le (hmono (le_of_lt hv))
  · -- Choose `c` between the current supremum and `a`; right-continuity of `x` keeps `x` below
    -- `c` on some `(t, b)`, and then the supremum up to any time there is at most `c`.
    obtain ⟨c, hSc, hca⟩ := exists_between ha
    have hxt : x t < c := (le_csSup (x.bddAbove_image_Iic t) ⟨t, le_rfl, rfl⟩).trans_lt hSc
    have hev : ∀ᶠ v in 𝓝[>] t, x v < c := (x.isCadlag.isRightContinuous t).eventually
      (Iio_mem_nhds hxt)
    obtain ⟨b, hb, hbsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
    filter_upwards [Ioo_mem_nhdsGT hb] with v hv
    refine lt_of_le_of_lt (csSup_le ((nonempty_Iic).image _) ?_) hca
    rintro _ ⟨s, hs, rfl⟩
    rcases le_or_gt s t with hst | hts
    · exact (le_csSup (x.bddAbove_image_Iic t) ⟨s, hst, rfl⟩).trans hSc.le
    · exact (hbsub ⟨hts, (mem_Iic.1 hs).trans_lt hv.2⟩).le

/-- The **running supremum** `S t = sup_{s ≤ t} x s` of a real càdlàg path `x`, again a càdlàg
path: it is nondecreasing and right-continuous. -/
noncomputable def runningSup : Cadlag ℝ :=
  ⟨fun t ↦ sSup (x '' Iic t),
    x.monotone_sSup_image_Iic.isCadlag x.isRightContinuous_sSup_image_Iic⟩

/-- The running supremum at `t` is the supremum of the path over `[0, t]`. -/
theorem runningSup_apply (t : ℝ≥0) : x.runningSup t = sSup (x '' Iic t) := by rfl

/-- The running supremum is bounded by `a` exactly when the path is, up to the same time. -/
theorem runningSup_le_iff {a : ℝ} : x.runningSup t ≤ a ↔ ∀ s ≤ t, x s ≤ a := by
  rw [runningSup_apply, csSup_le_iff (x.bddAbove_image_Iic t) ((nonempty_Iic).image _)]
  simp

/-- The running supremum exceeds `a` exactly when the path does at some earlier time. -/
theorem lt_runningSup_iff {a : ℝ} : a < x.runningSup t ↔ ∃ s ≤ t, a < x s := by
  rw [runningSup_apply, lt_csSup_iff (x.bddAbove_image_Iic t) ((nonempty_Iic).image _)]
  simp

/-- The running supremum at `t` dominates the path at every earlier time. -/
theorem le_runningSup (hst : s ≤ t) : x s ≤ x.runningSup t :=
  le_csSup (x.bddAbove_image_Iic t) ⟨s, hst, rfl⟩

/-- The running supremum dominates the path. -/
theorem self_le_runningSup (t : ℝ≥0) : x t ≤ x.runningSup t :=
  x.le_runningSup le_rfl

/-- The running supremum is nondecreasing. -/
theorem monotone_runningSup : Monotone x.runningSup :=
  x.monotone_sSup_image_Iic

/-- The running supremum starts at the initial value of the path. -/
@[simp] theorem runningSup_zero : x.runningSup 0 = x 0 :=
  le_antisymm ((x.runningSup_le_iff).2 fun s hs ↦ by rw [nonpos_iff_eq_zero.1 hs])
    (x.self_le_runningSup 0)

/-- The running supremum at `t` depends only on the path on `[0, t]`. -/
theorem runningSup_congr {x y : Cadlag ℝ} (h : ∀ s ≤ t, x s = y s) :
    x.runningSup t = y.runningSup t := by
  rw [runningSup_apply, runningSup_apply, image_congr fun s (hs : s ∈ Iic t) ↦ h s hs]

/-- The running supremum of a constant path is the same constant path. -/
@[simp] theorem runningSup_const (a : ℝ) : (const a).runningSup = const a := by
  ext t
  refine le_antisymm ((runningSup_le_iff _).2 fun _ _ ↦ by simp) ?_
  simpa using (const a).self_le_runningSup t

/-- A path is its own running supremum exactly when it is nondecreasing. -/
theorem runningSup_eq_self_iff : x.runningSup = x ↔ Monotone x := by
  refine ⟨fun h ↦ h ▸ x.monotone_runningSup, fun hx ↦ Cadlag.ext fun t ↦ ?_⟩
  exact le_antisymm ((x.runningSup_le_iff).2 fun _ hs ↦ hx hs) (x.self_le_runningSup t)

/-- The running supremum of a path is its own running supremum. -/
@[simp] theorem runningSup_runningSup : x.runningSup.runningSup = x.runningSup :=
  (runningSup_eq_self_iff _).2 x.monotone_runningSup

/-- At every time, the running supremum is the larger of its own left limit and the current value
of the path: it moves at `t` only when the path jumps above its earlier supremum. -/
theorem runningSup_eq_max_leftLim (t : ℝ≥0) :
    x.runningSup t = max (leftLim x.runningSup t) (x t) := by
  refine le_antisymm ((x.runningSup_le_iff).2 fun s hs ↦ ?_)
    (max_le (x.monotone_runningSup.leftLim_le le_rfl) (x.self_le_runningSup t))
  rcases hs.lt_or_eq with hst | rfl
  · exact ((x.self_le_runningSup s).trans (x.monotone_runningSup.le_leftLim hst)).trans
      (le_max_left _ _)
  · exact le_max_right _ _

/-- The left limit of the running supremum dominates the left limit of the path. -/
theorem leftLim_le_leftLim_runningSup (t : ℝ≥0) :
    leftLim x t ≤ leftLim x.runningSup t := by
  rcases eq_or_neBot (𝓝[<] t) with ht | ht
  · rw [leftLim_eq_of_eq_bot _ ht, leftLim_eq_of_eq_bot _ ht]
    exact x.self_le_runningSup t
  · exact le_of_tendsto_of_tendsto (x.isCadlag.tendsto_nhdsLT_leftLim t)
      (x.runningSup.isCadlag.tendsto_nhdsLT_leftLim t)
      (Eventually.of_forall x.self_le_runningSup)

/-- The value and the left limit of a path at a time `s ≤ t` are at most its running supremum
at `t`. -/
theorem max_leftLim_le_runningSup (hst : s ≤ t) : max (leftLim x s) (x s) ≤ x.runningSup t :=
  max_le (leftLim_le_of_forall_le fun _ hu ↦ x.le_runningSup (hu.trans hst)) (x.le_runningSup hst)

variable {x} in
/-- For `s ≤ t`, the larger of the left limit and the value of the path at `s` is its running
supremum at `t` exactly when one of the two is. -/
theorem max_leftLim_eq_runningSup_iff (hst : s ≤ t) :
    max (leftLim x s) (x s) = x.runningSup t ↔
      leftLim x s = x.runningSup t ∨ x s = x.runningSup t := by
  have h := max_le_iff.1 (x.max_leftLim_le_runningSup hst)
  grind

variable {x} in
/-- At a time in the closure of the set of times at which the path equals its running supremum, the
path reaches its running supremum, as a value or as a left limit. The converse fails at `t = 1` for
the path equal to `u ↦ -u (1 - u)` on `[0, 1)` and to `-1` from `1` on, which equals its running
supremum only at time `0`. -/
theorem max_leftLim_eq_runningSup_of_mem_closure
    (h : t ∈ closure {u | x.runningSup u = x u}) :
    max (leftLim x t) (x t) = x.runningSup t := by
  rw [mem_closure_iff_frequently, ← nhdsLT_sup_nhdsGE t, frequently_sup] at h
  rcases h with h | h
  · -- Such times accumulate from the left: the left limits of `x` and `S` agree.
    rw [x.runningSup_eq_max_leftLim, tendsto_nhds_unique_of_frequently_eq
      (x.runningSup.isCadlag.tendsto_nhdsLT_leftLim t) (x.isCadlag.tendsto_nhdsLT_leftLim t) h]
  · -- Such times accumulate from the right: `t` is one of them.
    have h0 : x.runningSup t = x t := tendsto_nhds_unique_of_frequently_eq
      (isRightContinuous_iff_continuousWithinAt_Ici.1 x.runningSup.isCadlag.isRightContinuous t)
      (isRightContinuous_iff_continuousWithinAt_Ici.1 x.isCadlag.isRightContinuous t) h
    exact le_antisymm (x.max_leftLim_le_runningSup le_rfl) (h0.le.trans (le_max_right _ _))

/-- A uniform bound on path distances on `[0, t]` bounds the distance between running
suprema. -/
theorem dist_runningSup_le {x y : Cadlag ℝ} {t : ℝ≥0} {C : ℝ}
    (h : ∀ s ≤ t, dist (x s) (y s) ≤ C) :
    dist (x.runningSup t) (y.runningSup t) ≤ C := by
  rw [runningSup_apply, runningSup_apply, Real.dist_eq]
  apply Real.abs_sSup_image_sub_sSup_image_le_of_abs_le (dist_nonneg.trans (h 0 bot_le))
  intro u hu
  simpa only [Real.dist_eq] using h u hu

/-- The extended distance between running suprema is bounded by the uniform extended path
distance on the same initial segment. -/
theorem edist_runningSup_le (x y : Cadlag ℝ) (t : ℝ≥0) :
    edist (x.runningSup t) (y.runningSup t) ≤ ⨆ s, ⨆ (_ : s ≤ t), edist (x s) (y s) := by
  by_cases htop : (⨆ s, ⨆ (_ : s ≤ t), edist (x s) (y s)) = ∞
  · rw [htop]
    exact le_top
  rw [edist_dist, ENNReal.ofReal_le_iff_le_toReal htop]
  apply dist_runningSup_le
  intro s hs
  apply (ENNReal.ofReal_le_iff_le_toReal htop).1
  simpa only [edist_dist] using
    (le_iSup₂_of_le s hs le_rfl : edist (x s) (y s) ≤ ⨆ s, ⨆ (_ : s ≤ t), edist (x s) (y s))

/-- Running suprema commute with evaluation after a time order isomorphism. -/
@[simp] theorem runningSup_timeChange_apply (x : Cadlag ℝ) (c : ℝ≥0 ≃o ℝ≥0) (t : ℝ≥0) :
    (x.timeChange c).runningSup t = x.runningSup (c t) := by
  simp only [runningSup_apply, coe_timeChange, Set.image_comp, c.image_Iic]

/-- Running suprema commute with time order isomorphisms. -/
theorem runningSup_timeChange (x : Cadlag ℝ) (c : ℝ≥0 ≃o ℝ≥0) :
    (x.timeChange c).runningSup = x.runningSup.timeChange c := by
  apply Cadlag.ext
  intro t
  exact (runningSup_timeChange_apply x c t).trans (timeChange_apply x.runningSup c t).symm

/-- The path `x.runningSup`, considered in its time variable, is continuous at `t` exactly when
the left limit of `x.runningSup` at `t` is at least `x t`: the running supremum is right-continuous,
and it jumps only when `x` jumps above its earlier supremum. -/
theorem continuousAt_runningSup_iff {x : Cadlag ℝ} {t : ℝ≥0} :
    ContinuousAt x.runningSup t ↔ x t ≤ leftLim x.runningSup t := by
  rw [← x.runningSup.isCadlag.inseparable_leftLim_iff, inseparable_iff_eq,
    x.runningSup_eq_max_leftLim t, left_eq_sup]

/-- The path `x.runningSup`, considered in its time variable, is continuous at every time at which
`x` has no positive jump. -/
theorem continuousAt_runningSup_of_le_leftLim {x : Cadlag ℝ} {t : ℝ≥0} (h : x t ≤ leftLim x t) :
    ContinuousAt x.runningSup t :=
  continuousAt_runningSup_iff.2 (h.trans (x.leftLim_le_leftLim_runningSup t))

/-- The path `x.runningSup`, considered in its time variable, is continuous at every continuity
time of `x`. -/
theorem continuousAt_runningSup {x : Cadlag ℝ} {t : ℝ≥0} (hx : ContinuousAt x t) :
    ContinuousAt x.runningSup t :=
  continuousAt_runningSup_of_le_leftLim hx.continuousWithinAt.leftLim_eq.ge

section NoNegativeJumps

variable {x}

/-- On a path without negative jumps, for instance a continuous path, the running supremum at `t` is
strictly below `a` exactly when the path is, at every time up to `t`: the supremum is attained,
since the path is upper semicontinuous. For a general path only the forward implication holds:
before a downward jump its values can approach the supremum without reaching it. -/
theorem runningSup_lt_iff (hx : ∀ u : ℝ≥0, leftLim x u ≤ x u) {a : ℝ} :
    x.runningSup t < a ↔ ∀ s ≤ t, x s < a := by
  refine ⟨fun h s hs ↦ (x.le_runningSup hs).trans_lt h, fun h ↦ ?_⟩
  have husc : UpperSemicontinuous x := by
    intro u b hb
    rw [← nhdsLT_sup_nhdsGE u, eventually_sup]
    exact ⟨(x.isCadlag.tendsto_nhdsLT_leftLim u).eventually (gt_mem_nhds ((hx u).trans_lt hb)),
      (isRightContinuous_iff_continuousWithinAt_Ici.1 x.isCadlag.isRightContinuous u).eventually
        (gt_mem_nhds hb)⟩
  obtain ⟨s, hs, hmax⟩ := (husc.upperSemicontinuousOn (Iic t)).exists_isMaxOn nonempty_Iic
    (Icc_bot (a := t) ▸ isCompact_Icc)
  exact (x.runningSup_le_iff.2 fun _ hr ↦ hmax hr).trans_lt (h s hs)

/-- On a path without negative jumps, the left limit of the drawdown `S - x` at any time is at
least its value there: the drawdown can only increase across a downward jump of `x`. -/
theorem runningSup_sub_le_leftLim_sub (hx : ∀ u : ℝ≥0, leftLim x u ≤ x u) (t : ℝ≥0) :
    x.runningSup t - x t ≤ leftLim x.runningSup t - leftLim x t := by
  rcases max_cases (leftLim x.runningSup t) (x t) with ⟨hmax, -⟩ | ⟨hmax, -⟩
  · rw [x.runningSup_eq_max_leftLim t, hmax]
    exact sub_le_sub_left (hx t) _
  · rw [x.runningSup_eq_max_leftLim t, hmax, sub_self]
    exact sub_nonneg.2 (x.leftLim_le_leftLim_runningSup t)

/-- On a path without negative jumps, the drawdown `u ↦ S u - x u` below the running supremum is
lower semicontinuous. -/
theorem lowerSemicontinuous_runningSup_sub (hx : ∀ u : ℝ≥0, leftLim x u ≤ x u) :
    LowerSemicontinuous fun u ↦ x.runningSup u - x u := by
  intro t a ha
  rw [← nhdsLT_sup_nhdsGE t, eventually_sup]
  constructor
  · -- From the left, the drawdown tends to `S (t-) - x (t-)`, which is at least its value at `t`.
    have hlim : Tendsto (fun u ↦ x.runningSup u - x u) (𝓝[<] t)
        (𝓝 (leftLim x.runningSup t - leftLim x t)) :=
      (x.runningSup.isCadlag.tendsto_nhdsLT_leftLim t).sub (x.isCadlag.tendsto_nhdsLT_leftLim t)
    exact hlim.eventually (lt_mem_nhds (ha.trans_le (runningSup_sub_le_leftLim_sub hx t)))
  · -- From the right, the drawdown is right-continuous.
    have hrc : Tendsto (fun u ↦ x.runningSup u - x u) (𝓝[≥] t) (𝓝 (x.runningSup t - x t)) :=
      (isRightContinuous_iff_continuousWithinAt_Ici.1
        (x.runningSup.isCadlag.isRightContinuous.sub x.isCadlag.isRightContinuous) t).tendsto
    exact hrc.eventually (lt_mem_nhds ha)

/-- **The zero set of the drawdown is closed.** On a path without negative jumps, the set of times
at which the path equals its running supremum is closed. -/
theorem isClosed_setOf_runningSup_eq (hx : ∀ u : ℝ≥0, leftLim x u ≤ x u) :
    IsClosed {u : ℝ≥0 | x.runningSup u = x u} := by
  convert (lowerSemicontinuous_runningSup_sub hx).isClosed_preimage 0 using 1
  ext u
  simpa [sub_eq_zero] using (sub_nonneg.2 (x.self_le_runningSup u)).ge_iff_eq'.symm

/-- On a path without negative jumps, a compact interval `[r, r']` with `r ≤ r'` meets the zero set
of the drawdown exactly when the infimum of the drawdown over it vanishes: the infimum is attained
by lower semicontinuity. -/
theorem exists_runningSup_eq_iff_sInf_eq_zero (hx : ∀ u : ℝ≥0, leftLim x u ≤ x u)
    {r r' : ℝ≥0} (hr : r ≤ r') :
    (∃ u ∈ Icc r r', x.runningSup u = x u) ↔
      sInf ((fun u ↦ x.runningSup u - x u) '' Icc r r') = 0 := by
  have hbdd : BddBelow ((fun u ↦ x.runningSup u - x u) '' Icc r r') :=
    ⟨0, by rintro _ ⟨u, -, rfl⟩; exact sub_nonneg.2 (x.self_le_runningSup u)⟩
  constructor
  · rintro ⟨u, hu, hSu⟩
    refine le_antisymm ?_ (le_csInf ((nonempty_Icc.2 hr).image _) ?_)
    · exact (csInf_le hbdd ⟨u, hu, rfl⟩).trans_eq (sub_eq_zero.2 hSu)
    · rintro _ ⟨v, -, rfl⟩
      exact sub_nonneg.2 (x.self_le_runningSup v)
  · intro h
    obtain ⟨u, hu, hmin⟩ := (lowerSemicontinuous_runningSup_sub hx).lowerSemicontinuousOn
      _ |>.exists_isMinOn (nonempty_Icc.2 hr) isCompact_Icc
    refine ⟨u, hu, sub_eq_zero.1 (le_antisymm ?_ (sub_nonneg.2 (x.self_le_runningSup u)))⟩
    rw [← h]
    exact le_csInf ((nonempty_Icc.2 hr).image _) (by rintro _ ⟨v, hv, rfl⟩; exact hmin hv)

end NoNegativeJumps

end Cadlag

end TauCeti
