/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.HittingTime
public import Mathlib.Probability.Process.Stopping
public import TauCeti.Probability.Process.SkorokhodSpace.Concat
public import TauCeti.Probability.Process.SkorokhodSpace.Filtration

import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.HittingTime.Countable
import TauCeti.Probability.Process.Stopping
import TauCeti.Topology.Order.LeftRight

/-!
# The lifetime of a càdlàg path

This file defines two lifetimes: `TauCeti.Cadlag.life`, the first time at which a real path
approaches zero or becomes nonpositive, and `TauCeti.Cadlag.lifetime`, the supremum of the times at
which a path is not zero.

For a real càdlàg path `w` and `n : ℕ`, `TauCeti.Cadlag.entrance n w` is the first entrance time
of `w` into the open half-line below `1 / (n + 1)`, that is the infimum of the times `t` with
`w t < 1 / (n + 1)`, and `∞` when there are none. These times increase with `n`, and their supremum
is the lifetime `TauCeti.Cadlag.life w ∈ [0, ∞]`, defined for every path. A path is
`TauCeti.Cadlag.Regular` when it is strictly positive before its lifetime and vanishes from its
lifetime onwards. These are the path functionals underlying positive Markov processes absorbed at
zero, such as positive self-similar Markov processes and the cells of growth-fragmentations.
Every path stays away from zero on compact intervals before its lifetime, so regularity says that
the path is absorbed at zero: it vanishes at every finite time from its lifetime on. For a regular
path the lifetime is therefore its first zero, and `∞` if it never vanishes. A path that is not
regular can have a finite lifetime without ever vanishing.

For a càdlàg path `x` with values in a topological space with a zero,
`TauCeti.Cadlag.lifetime x ∈ [0, ∞]` is the supremum of the times at which `x` is not zero. If the
space is T₁, then `x` vanishes at every finite time from `lifetime x` on, by right-continuity. This
is the length of an excursion away from zero, which may start from zero. In contrast, `life` is `0`
for a path started from zero, whatever its later values. For a real path `w`,
`life w ≤ lifetime w`, with equality exactly when `w` is regular.

## Main results

* `TauCeti.Cadlag.apply_entrance_le`: by right continuity, a path takes a value at most
  `1 / (n + 1)` at a finite entrance time `entrance n w`.
* `TauCeti.Cadlag.exists_pos_le_apply_of_lt_life`: every path, regular or not, is bounded below
  by a positive constant on `[0, t]` whenever `t < life w`, and `TauCeti.Cadlag.coe_lt_life_iff`:
  conversely such a bound gives `t < life w`. Hence a path is regular exactly when it vanishes from
  its lifetime onwards (`TauCeti.Cadlag.regular_iff`).
* `TauCeti.Cadlag.life_shift`: a path seen from a time `s` before its lifetime
  (`TauCeti.Cadlag.shift`) has the remaining lifetime `life w - s`, with no regularity assumption.
* `TauCeti.Cadlag.life_eq_of_apply_nonpos_of_separated` and
  `TauCeti.Cadlag.regular_iff_exists_apply_eq_zero_and_separated`: a path is regular exactly when
  some `ζ ∈ [0, ∞]` has the path vanishing at every finite time from `ζ` on and bounded below by a
  positive constant on each `[0, t]` with `t < ζ`; such a `ζ` is the lifetime.
* `TauCeti.Cadlag.measurable_entrance`, `TauCeti.Cadlag.measurable_life` and
  `TauCeti.Cadlag.measurableSet_regular`: the entrance times and the lifetime are Borel functions
  on the Skorokhod space, and regular paths form a Borel set.
* `TauCeti.Cadlag.isStoppingTime_entrance` and `TauCeti.Cadlag.isStoppingTime_life`: the entrance
  times and the lifetime are stopping times for the right-continuous hull
  `(canonicalFiltration ℝ).rightCont` of the canonical filtration.
* `TauCeti.Cadlag.apply_eq_zero_of_lifetime_le` and `TauCeti.Cadlag.lifetime_le_coe_iff`: a path in
  a T₁ space vanishes from `lifetime x` on, and `lifetime x` is the least such time.
* `Dense.lt_cadlag_lifetime_iff`: whether `lifetime x` exceeds a given time can be tested on a dense
  set of times. Hence `TauCeti.Cadlag.measurable_lifetime`: `lifetime` is a Borel function.
* `TauCeti.Cadlag.life_le_lifetime` and `TauCeti.Cadlag.regular_iff_lifetime_eq_life`: the
  comparison of `life` with `lifetime`.

## Implementation notes

The entrance time is Mathlib's hitting time `Function.hittingAfter` of the open half-line from
time `0`. It is valued in `WithTop ℝ≥0`, which is the definition of `ℝ≥0∞`; times are read in
`ℝ≥0∞` so that lifetimes can be infinite. By right continuity, a path enters the open half-line
strictly before time `t` exactly when it does so at some time of a countable dense set before `t`,
so `{entrance n < t}` is observed at time `t`. Right continuity of the filtration turns this into
the stopping-time property, and the lifetime is a countable supremum of stopping times.

## References

* J. Lamperti, *Semi-stable Markov processes. I*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 22
  (1972), 205–225, §§2–3.
* A. E. Kyprianou, *Fluctuations of Lévy Processes with Applications*, second edition, Springer,
  2014, §13.3.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti

namespace Cadlag

variable {w : Cadlag ℝ} {n : ℕ} {t : ℝ≥0} {τ ζ : ℝ≥0∞} {c : ℝ}

/-- The first entrance time of a real càdlàg path into the open half-line below `1 / (n + 1)`:
the infimum of the times `t` with `w t < 1 / (n + 1)`, and `∞` when there are none. It is the
hitting time `Function.hittingAfter` of that half-line from time `0`, read in
`ℝ≥0∞ = WithTop ℝ≥0`. -/
noncomputable def entrance (n : ℕ) (w : Cadlag ℝ) : ℝ≥0∞ :=
  Function.hittingAfter (fun t ↦ w t) (Iio (1 / ((n : ℝ) + 1))) 0

/-- The lifetime of a real càdlàg path in the sense of absorption at zero, the supremum over `n` of
its first entrance times below `1 / (n + 1)`. The supremum of the times at which the path is not
zero is `TauCeti.Cadlag.lifetime`. -/
noncomputable def life (w : Cadlag ℝ) : ℝ≥0∞ :=
  ⨆ n : ℕ, entrance n w

/-- A real càdlàg path is *regular* if it is strictly positive before its lifetime and zero at
every finite time from its lifetime onwards. -/
def Regular (w : Cadlag ℝ) : Prop :=
  ∀ t : ℝ≥0, ((t : ℝ≥0∞) < life w → 0 < w t) ∧ (life w ≤ t → w t = 0)

/-! ### Entrance times -/

/-- The first entrance time below `1 / (n + 1)` is the hitting time of the open half-line below
`1 / (n + 1)` from time `0`. -/
theorem entrance_def (n : ℕ) (w : Cadlag ℝ) :
    entrance n w = Function.hittingAfter (fun t ↦ w t) (Iio (1 / ((n : ℝ) + 1))) 0 := (rfl)

/-- A time is at most the first entrance time below `1 / (n + 1)` exactly when it is at most every
time at which the path is below `1 / (n + 1)`. -/
theorem le_entrance_iff : τ ≤ entrance n w ↔ ∀ t : ℝ≥0, w t < 1 / ((n : ℝ) + 1) → τ ≤ t :=
  Function.le_hittingAfter_iff.trans <| forall_congr' fun _ ↦ ⟨fun h ↦ h zero_le, fun h _ ↦ h⟩

/-- The first entrance time below `1 / (n + 1)` is before `τ` exactly when the path is below
`1 / (n + 1)` at some time before `τ`. -/
theorem entrance_lt_iff :
    entrance n w < τ ↔ ∃ t : ℝ≥0, (t : ℝ≥0∞) < τ ∧ w t < 1 / ((n : ℝ) + 1) :=
  Function.hittingAfter_lt_iff_exists.trans <| exists_congr fun _ ↦ and_iff_right zero_le

/-- The first entrance time below `1 / (n + 1)` is at most any time at which the path is below
`1 / (n + 1)`. -/
theorem entrance_le_of_apply_lt (h : w t < 1 / ((n : ℝ) + 1)) : entrance n w ≤ t :=
  Function.hittingAfter_le_of_mem zero_le h

/-- Before its first entrance time below `1 / (n + 1)`, a path stays at least `1 / (n + 1)`. -/
theorem one_div_le_apply_of_lt_entrance (h : (t : ℝ≥0∞) < entrance n w) :
    1 / ((n : ℝ) + 1) ≤ w t :=
  not_lt.1 (Function.notMem_of_lt_hittingAfter zero_le h)

/-- The first entrance times below `1 / (n + 1)` increase with `n`. -/
theorem entrance_mono (w : Cadlag ℝ) : Monotone fun n ↦ entrance n w := fun _ _ hmn ↦
  Function.hittingAfter_set_antitone _ _ (Iio_subset_Iio (by gcongr))

/-- At a finite first entrance time below `1 / (n + 1)`, the path is at most `1 / (n + 1)`, by
right continuity. It need not be strictly below `1 / (n + 1)` there. -/
theorem apply_entrance_le (h : entrance n w ≠ ⊤) :
    w (entrance n w).toNNReal ≤ 1 / ((n : ℝ) + 1) := by
  set τ := (entrance n w).toNNReal
  have hcoe : (τ : ℝ≥0∞) = entrance n w := ENNReal.coe_toNNReal h
  by_contra! hlt
  -- Right continuity keeps the path above `1 / (n + 1)` on some `[τ, b)`, which contradicts
  -- `τ` being the infimum of the times where the path is below `1 / (n + 1)`.
  obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    ((w.isCadlag.isRightContinuous τ).eventually (Ioi_mem_nhds hlt))
  obtain ⟨t, htb, ht⟩ := entrance_lt_iff.1 (hcoe ▸ ENNReal.coe_lt_coe.2 hb : entrance n w < b)
  rcases lt_or_ge τ t with hτt | htτ
  · exact (lt_asymm ht) (hsub ⟨hτt, ENNReal.coe_lt_coe.1 htb⟩)
  · rcases htτ.lt_or_eq with htτ | rfl
    · exact (one_div_le_apply_of_lt_entrance (hcoe ▸ ENNReal.coe_lt_coe.2 htτ)).not_gt ht
    · exact (lt_asymm ht) hlt

/-- Each first entrance time below `1 / (n + 1)` is a Borel function on the Skorokhod space, as
an open-set hitting time of the right-continuous coordinate process. -/
theorem measurable_entrance (n : ℕ) : Measurable (entrance n) :=
  Probability.measurable_hittingAfter_of_isOpen_of_isRightContinuous
    (X := fun t (w : Cadlag ℝ) ↦ w t) measurable_eval (fun w ↦ w.isCadlag.isRightContinuous)
    isOpen_Iio 0

/-! ### The lifetime -/

/-- The lifetime is the supremum of the first entrance times below `1 / (n + 1)`. -/
theorem life_def (w : Cadlag ℝ) : life w = ⨆ n : ℕ, entrance n w := (rfl)

/-- Every first entrance time below `1 / (n + 1)` is at most the lifetime. -/
theorem entrance_le_life (n : ℕ) (w : Cadlag ℝ) : entrance n w ≤ life w :=
  le_iSup (fun n ↦ entrance n w) n

/-- The lifetime is at most `τ` exactly when every first entrance time is. -/
theorem life_le_iff : life w ≤ τ ↔ ∀ n, entrance n w ≤ τ :=
  iSup_le_iff

/-- A time is before the lifetime exactly when it is before some first entrance time. -/
theorem lt_life_iff : τ < life w ↔ ∃ n, τ < entrance n w :=
  lt_iSup_iff

/-- The lifetime is at most any finite time at which the path is nonpositive. -/
theorem life_le_of_apply_nonpos (h : w t ≤ 0) : life w ≤ t :=
  iSup_le fun _ ↦ entrance_le_of_apply_lt (h.trans_lt (by positivity))

/-- Before its lifetime, every path is bounded below on `[0, t]` by a positive constant. -/
theorem exists_pos_le_apply_of_lt_life (h : (t : ℝ≥0∞) < life w) :
    ∃ ε > 0, ∀ s ≤ t, ε ≤ w s := by
  obtain ⟨n, hn⟩ := lt_life_iff.1 h
  exact ⟨1 / ((n : ℝ) + 1), by positivity, fun s hs ↦
    one_div_le_apply_of_lt_entrance ((ENNReal.coe_le_coe.2 hs).trans_lt hn)⟩

/-- Every path is strictly positive before its lifetime. -/
theorem pos_of_lt_life (h : (t : ℝ≥0∞) < life w) : 0 < w t := by
  obtain ⟨ε, hε, hle⟩ := exists_pos_le_apply_of_lt_life h
  exact hε.trans_le (hle t le_rfl)

/-- A finite time is before the lifetime exactly when the path is bounded below on `[0, t]` by a
positive constant. Unlike the definition, this description does not refer to the thresholds
`1 / (n + 1)`. -/
theorem coe_lt_life_iff : (t : ℝ≥0∞) < life w ↔ ∃ ε > 0, ∀ s ≤ t, ε ≤ w s := by
  refine ⟨exists_pos_le_apply_of_lt_life, fun ⟨ε, hε, hle⟩ ↦ ?_⟩
  -- By right continuity the path stays above `ε / 2` on some `[t, b)` with `t < b`, so the first
  -- entrance below a threshold smaller than `ε / 2` happens at or after `b`.
  obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    ((w.isCadlag.isRightContinuous t).eventually
      (Ioi_mem_nhds ((half_lt_self hε).trans_le (hle t le_rfl))))
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  refine (ENNReal.coe_lt_coe.2 hb).trans_le
    ((le_entrance_iff.2 fun s hs ↦ ?_).trans (entrance_le_life n w))
  by_contra! hsb
  rcases le_or_gt s t with hst | hts
  · linarith [hle s hst]
  · linarith [show ε / 2 < w s from hsub ⟨hts, ENNReal.coe_lt_coe.1 hsb⟩]

/-- If a path is nonpositive at `ζ` when `ζ` is finite, and bounded below by a positive constant
on each `[0, t]` with `t < ζ`, then its lifetime is `ζ`. -/
theorem life_eq_of_apply_nonpos_of_separated (hzero : ∀ t : ℝ≥0, (t : ℝ≥0∞) = ζ → w t ≤ 0)
    (hsep : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ → ∃ ε > 0, ∀ s ≤ t, ε ≤ w s) : life w = ζ := by
  refine le_antisymm ?_ (ENNReal.le_of_forall_nnreal_lt fun t ht ↦ ?_)
  · induction ζ using ENNReal.recTopCoe with
    | top => exact le_top
    | coe ζ => exact life_le_of_apply_nonpos (hzero ζ rfl)
  · exact (coe_lt_life_iff.2 (hsep t ht)).le

/-- The lifetime is a Borel function on the Skorokhod space. -/
theorem measurable_life : Measurable life := by
  simp_rw [funext life_def]
  exact .iSup measurable_entrance

/-! ### The lifetime after a shift -/

/-- If `s` is before the lifetime of `w`, then a time `t` is before the lifetime of the path seen
from time `s` exactly when `s + t` is before the lifetime of `w`. -/
theorem coe_lt_life_shift_iff {s : ℝ≥0} (h : (s : ℝ≥0∞) < life w) (t : ℝ≥0) :
    (t : ℝ≥0∞) < life (shift s w) ↔ ((s + t : ℝ≥0) : ℝ≥0∞) < life w := by
  simp only [coe_lt_life_iff, shift_apply]
  constructor
  · rintro ⟨ε₁, hε₁, h₁⟩
    obtain ⟨ε₀, hε₀, h₀⟩ := coe_lt_life_iff.1 h
    refine ⟨min ε₀ ε₁, lt_min hε₀ hε₁, fun r hr ↦ ?_⟩
    rcases le_total r s with hrs | hsr
    · exact (min_le_left _ _).trans (h₀ r hrs)
    · have hr' := h₁ (r - s) (tsub_le_iff_left.2 hr)
      rw [add_tsub_cancel_of_le hsr] at hr'
      exact (min_le_right _ _).trans hr'
  · rintro ⟨ε, hε, h'⟩
    exact ⟨ε, hε, fun r hr ↦ h' _ (add_le_add le_rfl hr)⟩

/-- A path seen from a time `s` before its lifetime has the remaining lifetime `life w - s`. No
regularity of the path is needed. -/
theorem life_shift {s : ℝ≥0} (h : (s : ℝ≥0∞) < life w) : life (shift s w) = life w - s := by
  have key (t : ℝ≥0) : (t : ℝ≥0∞) < life (shift s w) ↔ (t : ℝ≥0∞) < life w - s := by
    rw [coe_lt_life_shift_iff h, ENNReal.coe_add, lt_tsub_iff_left]
  exact le_antisymm (ENNReal.le_of_forall_nnreal_lt fun t ht ↦ ((key t).1 ht).le)
    (ENNReal.le_of_forall_nnreal_lt fun t ht ↦ ((key t).2 ht).le)

/-! ### Stopping times -/

/-- The first entrance time below `1 / (n + 1)` is a stopping time for the right-continuous hull
of the canonical filtration. -/
theorem isStoppingTime_entrance (n : ℕ) :
    IsStoppingTime (canonicalFiltration ℝ).rightCont (entrance n) := by
  simp_rw [funext (entrance_def n)]
  have h := canonicalFiltration_le_iff.1 (Filtration.le_rightCont (canonicalFiltration ℝ))
  rw [coord_def] at h
  exact h.isStoppingTime_hittingAfter_of_isOpen_of_isRightContinuous
    (fun w ↦ w.isCadlag.isRightContinuous) isOpen_Iio 0

/-- The lifetime is a stopping time for the right-continuous hull of the canonical filtration. -/
theorem isStoppingTime_life : IsStoppingTime (canonicalFiltration ℝ).rightCont life := by
  simp_rw [funext life_def]
  exact .iSup isStoppingTime_entrance

/-! ### Regular paths -/

/-- Positivity before the lifetime is automatic, so a path is regular exactly when it vanishes
from its lifetime onwards. -/
theorem regular_iff : Regular w ↔ ∀ t : ℝ≥0, life w ≤ t → w t = 0 :=
  ⟨fun h t ↦ (h t).2, fun h t ↦ ⟨pos_of_lt_life, h t⟩⟩

/-- A regular path vanishes at every finite time from its lifetime onwards. -/
theorem Regular.apply_eq_zero (hw : Regular w) (ht : life w ≤ t) : w t = 0 :=
  (hw t).2 ht

/-- A regular path is nonnegative. -/
theorem Regular.nonneg (hw : Regular w) (t : ℝ≥0) : 0 ≤ w t := by
  rcases lt_or_ge (t : ℝ≥0∞) (life w) with ht | ht
  · exact (pos_of_lt_life ht).le
  · exact (hw.apply_eq_zero ht).ge

/-- A path is regular exactly when some time `ζ ∈ [0, ∞]` has the path vanishing at every finite
time from `ζ` on and bounded below by a positive constant on each `[0, t]` with `t < ζ`. Such a
`ζ` is the lifetime, by `TauCeti.Cadlag.life_eq_of_apply_nonpos_of_separated`. -/
theorem regular_iff_exists_apply_eq_zero_and_separated : Regular w ↔ ∃ ζ : ℝ≥0∞,
    (∀ t : ℝ≥0, ζ ≤ t → w t = 0) ∧ ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ → ∃ ε > 0, ∀ s ≤ t, ε ≤ w s := by
  refine ⟨fun h ↦ ⟨life w, fun t ↦ h.apply_eq_zero, fun t ↦ exists_pos_le_apply_of_lt_life⟩, ?_⟩
  rintro ⟨ζ, hzero, hsep⟩
  rw [regular_iff, life_eq_of_apply_nonpos_of_separated (fun t ht ↦ (hzero t ht.ge).le) hsep]
  exact hzero

/-- Regularity only needs observations at rational times after the lifetime. -/
theorem regular_iff_forall_rat :
    Regular w ↔ ∀ q : ℚ, life w < (q : ℝ).toNNReal → w (q : ℝ).toNNReal = 0 := by
  refine ⟨fun h q hq ↦ h.apply_eq_zero hq.le, fun h ↦ regular_iff.2 fun t ht ↦ ?_⟩
  by_contra hne
  -- By right continuity the path stays nonzero just after `t`, in particular at a rational time.
  have hD : Dense (range fun q : ℚ ↦ (q : ℝ).toNNReal) := dense_of_exists_between fun a b hab ↦ by
    obtain ⟨q, -, haq, hqb⟩ := (NNReal.lt_iff_exists_rat_btwn a b).1 hab
    exact ⟨_, mem_range_self q, haq, hqb⟩
  obtain ⟨-, ⟨q, rfl⟩, ⟨htq, -⟩, hq⟩ := hD.exists_mem_Ioo_apply_mem (lt_add_one t)
    (w.isCadlag.isRightContinuous t) (isOpen_ne.mem_nhds hne)
  exact hq (h q (ht.trans_lt (ENNReal.coe_lt_coe.2 htq)))

/-- Regular paths form a Borel subset of the Skorokhod space. -/
theorem measurableSet_regular : MeasurableSet {w : Cadlag ℝ | Regular w} := by
  simp_rw [regular_iff_forall_rat, ofPred_forall]
  exact .iInter fun q ↦ (measurableSet_lt measurable_life measurable_const).imp
    (measurableSet_eq_fun (measurable_eval _) measurable_const)

/-! ### Constant paths -/

/-- A strictly positive constant path has infinite lifetime. -/
@[simp] theorem life_const_of_pos (hc : 0 < c) : life (const c) = ⊤ := by
  refine life_eq_of_apply_nonpos_of_separated (fun t ht ↦ by simp at ht)
    fun _ _ ↦ ⟨c, hc, fun _ _ ↦ ?_⟩
  simp

/-- A nonpositive constant path has lifetime zero. -/
@[simp] theorem life_const_of_nonpos (hc : c ≤ 0) : life (const c) = 0 :=
  nonpos_iff_eq_zero.1 (life_le_of_apply_nonpos (t := 0) (by simpa using hc))

/-- A constant path is regular exactly when its value is nonnegative. -/
@[simp] theorem regular_const_iff : Regular (const c) ↔ 0 ≤ c := by
  refine ⟨fun h ↦ by simpa using h.nonneg 0, fun hc ↦ regular_iff.2 fun t ht ↦ ?_⟩
  rcases hc.lt_or_eq with hc | rfl
  · simp [life_const_of_pos hc] at ht
  · exact const_apply 0 t

/-! ### The supremum of the times at which a path is not zero -/

section Lifetime

variable {E : Type*} [TopologicalSpace E] [Zero E] {x : Cadlag E}

/-- The lifetime of a càdlàg path, the supremum in `[0, ∞]` of the times at which it is not zero.
It is `0` for the zero path. -/
noncomputable def lifetime (x : Cadlag E) : ℝ≥0∞ :=
  ⨆ (t : ℝ≥0) (_ : x t ≠ 0), (t : ℝ≥0∞)

/-- The lifetime is the supremum of the times at which the path is not zero. -/
theorem lifetime_def (x : Cadlag E) : lifetime x = ⨆ (t : ℝ≥0) (_ : x t ≠ 0), (t : ℝ≥0∞) := (rfl)

/-- The lifetime is at most `τ` exactly when every time at which the path is not zero is. -/
theorem lifetime_le_iff : lifetime x ≤ τ ↔ ∀ t : ℝ≥0, x t ≠ 0 → (t : ℝ≥0∞) ≤ τ :=
  iSup₂_le_iff

/-- The lifetime exceeds `τ` exactly when the path is not zero at some time after `τ`. -/
theorem lt_lifetime_iff : τ < lifetime x ↔ ∃ t : ℝ≥0, τ < t ∧ x t ≠ 0 := by
  simp only [lifetime_def, lt_iSup_iff, exists_prop, and_comm]

/-- The lifetime is infinite exactly when the path is not zero at arbitrarily large times. -/
theorem lifetime_eq_top_iff : lifetime x = ⊤ ↔ ∀ s : ℝ≥0, ∃ t, s < t ∧ x t ≠ 0 := by
  simp only [lifetime_def, iSup₂_eq_top, lt_top_iff_ne_top, ENNReal.forall_ne_top, exists_prop,
    ENNReal.coe_lt_coe, and_comm]

/-- The lifetime is finite exactly when the path vanishes from some finite time on. -/
theorem lifetime_lt_top_iff : lifetime x < ⊤ ↔ ∃ T, ∀ t, T ≤ t → x t = 0 := by
  rw [lt_top_iff_ne_top, ne_eq, lifetime_eq_top_iff, ← frequently_atTop', not_frequently]
  simp only [not_not, eventually_atTop]

/-- A path vanishing after `t`, and not zero at the times of `(0, t)` which belong to some dense
set, has lifetime `t`. -/
theorem _root_.Dense.cadlag_lifetime_eq_coe {S : Set ℝ≥0} (hS : Dense S)
    (hzero : ∀ s, t < s → x s = 0) (hne : ∀ s ∈ S, 0 < s → s < t → x s ≠ 0) : lifetime x = t := by
  refine le_antisymm (lifetime_le_iff.2 fun s hs ↦ ?_)
    (ENNReal.le_of_forall_nnreal_lt fun s hs ↦ ?_)
  · exact ENNReal.coe_le_coe.2 (not_lt.1 fun hts ↦ hs (hzero s hts))
  · obtain ⟨u, huS, hsu, hut⟩ := hS.exists_between (ENNReal.coe_lt_coe.1 hs)
    exact (lt_lifetime_iff.2 ⟨u, ENNReal.coe_lt_coe.2 hsu, hne u huS (zero_le.trans_lt hsu) hut⟩).le

section T1Space

variable [T1Space E]

/-- In a T₁ space, the lifetime exceeds `τ` exactly when the path is not zero at some time after `τ`
in a given dense set. -/
theorem _root_.Dense.lt_cadlag_lifetime_iff {S : Set ℝ≥0} (hS : Dense S) :
    τ < lifetime x ↔ ∃ t ∈ S, τ < (t : ℝ≥0∞) ∧ x t ≠ 0 := by
  refine lt_lifetime_iff.trans ⟨fun ⟨t, hτt, ht⟩ ↦ ?_, fun ⟨t, _, h⟩ ↦ ⟨t, h⟩⟩
  -- By right-continuity the path is not zero just after `t` either.
  obtain ⟨s, hsS, hs, hxs⟩ := hS.exists_mem_Ioo_apply_mem (lt_add_one t)
    (x.isCadlag.isRightContinuous t) (isOpen_ne.mem_nhds ht)
  exact ⟨s, hsS, hτt.trans (ENNReal.coe_lt_coe.2 hs.1), hxs⟩

/-- A path in a T₁ space vanishes at every finite time from its lifetime on. -/
theorem apply_eq_zero_of_lifetime_le (h : lifetime x ≤ t) : x t = 0 := by
  by_contra ht
  -- By right-continuity the path is not zero just after `t` either.
  obtain ⟨s, hxs, hs⟩ := (((x.isCadlag.isRightContinuous t).eventually
    (isOpen_ne.mem_nhds ht)).and self_mem_nhdsWithin).exists
  exact h.not_gt (lt_lifetime_iff.2 ⟨s, ENNReal.coe_lt_coe.2 hs, hxs⟩)

/-- Every time at which a path in a T₁ space is not zero is strictly before its lifetime. -/
theorem coe_lt_lifetime_of_apply_ne_zero (h : x t ≠ 0) : (t : ℝ≥0∞) < lifetime x :=
  not_le.1 fun hle ↦ h (apply_eq_zero_of_lifetime_le hle)

/-- In a T₁ space, the lifetime is at most a finite time `t` exactly when the path vanishes from `t`
on. -/
theorem lifetime_le_coe_iff : lifetime x ≤ t ↔ ∀ s, t ≤ s → x s = 0 :=
  ⟨fun h _ hs ↦ apply_eq_zero_of_lifetime_le (h.trans (ENNReal.coe_le_coe.2 hs)),
    fun h ↦ lifetime_le_iff.2 fun s hs ↦
      ENNReal.coe_le_coe.2 (not_lt.1 fun hts ↦ hs (h s hts.le))⟩

/-- In a T₁ space, the lifetime is `0` exactly for the zero path. -/
@[simp] theorem lifetime_eq_zero_iff : lifetime x = 0 ↔ x = const 0 := by
  rw [← nonpos_iff_eq_zero, ← ENNReal.coe_zero, lifetime_le_coe_iff, Cadlag.ext_iff]
  simp

end T1Space

/-- The zero path has lifetime `0`. -/
@[simp] theorem lifetime_const_zero : lifetime (const (0 : E)) = 0 :=
  nonpos_iff_eq_zero.1 (lifetime_le_iff.2 fun _ ht ↦ absurd (const_apply 0 _) ht)

/-- A nonzero constant path has infinite lifetime. -/
@[simp] theorem lifetime_const_of_ne_zero {e : E} (he : e ≠ 0) : lifetime (const e) = ⊤ :=
  lifetime_eq_top_iff.2 fun s ↦ ⟨s + 1, lt_add_one s, by simpa using he⟩

end Lifetime

/-- For values in a T₁ space, the lifetime is a Borel function on the Skorokhod space. -/
@[fun_prop]
theorem measurable_lifetime {E : Type*} [PseudoEMetricSpace E] [T1Space E] [Zero E] :
    Measurable (lifetime : Cadlag E → ℝ≥0∞) := by
  borelize E
  obtain ⟨S, hSc, hS⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  refine measurable_of_Ioi fun τ ↦ ?_
  have h : lifetime ⁻¹' Ioi τ =
      ⋃ t ∈ S, {x : Cadlag E | τ < (t : ℝ≥0∞) ∧ x t ≠ 0} := by
    ext x
    simp only [mem_preimage, mem_Ioi, hS.lt_cadlag_lifetime_iff, mem_iUnion, mem_ofPred_eq,
      exists_prop]
  rw [h]
  exact .biUnion hSc fun t _ ↦ (MeasurableSet.const _).inter
    (measurable_eval t (measurableSet_singleton 0).compl)

/-- The first time at which a real path approaches zero or becomes nonpositive is at most its
lifetime. -/
theorem life_le_lifetime (w : Cadlag ℝ) : life w ≤ lifetime w :=
  ENNReal.le_of_forall_nnreal_lt fun _ ht ↦
    (coe_lt_lifetime_of_apply_ne_zero (pos_of_lt_life ht).ne').le

/-- A real path is regular, that is absorbed at zero from `life w` on, exactly when `life w` is its
lifetime. -/
theorem regular_iff_lifetime_eq_life : Regular w ↔ lifetime w = life w := by
  refine ⟨fun h ↦ (life_le_lifetime w).antisymm' (lifetime_le_iff.2 fun t ht ↦ ?_),
    fun h ↦ regular_iff.2 fun t ht ↦ apply_eq_zero_of_lifetime_le (h.trans_le ht)⟩
  exact (not_le.1 fun hle ↦ ht (h.apply_eq_zero hle)).le

end Cadlag

end TauCeti
