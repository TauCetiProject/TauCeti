/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.HittingTime
public import Mathlib.Probability.Process.Stopping
public import TauCeti.Probability.Process.SkorokhodSpace.Filtration

import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.HittingTime.Countable
import TauCeti.Probability.Process.Stopping
import TauCeti.Topology.Order.LeftRight

/-!
# The lifetime of a real càdlàg path

For a real càdlàg path `w` and `n : ℕ`, `TauCeti.Cadlag.entrance n w` is the first entrance time
of `w` into the open half-line below `1 / (n + 1)`, that is the infimum of the times `t` with
`w t < 1 / (n + 1)`, and `∞` when there are none. These times increase with `n`, and their supremum
is the *lifetime* `TauCeti.Cadlag.life w ∈ [0, ∞]`, defined for every path. A path is
`TauCeti.Cadlag.Regular` when it is strictly positive before its lifetime and vanishes from its
lifetime onwards. These are the path functionals underlying positive Markov processes absorbed at
zero, such as positive self-similar Markov processes and the cells of growth-fragmentations.
Every path stays away from zero on compact intervals before its lifetime, so regularity says that
the path is absorbed at zero: it vanishes at every finite time from its lifetime on. For a regular
path the lifetime is therefore its first zero, and `∞` if it never vanishes. A path that is not
regular can have a finite lifetime without ever vanishing.

## Main results

* `TauCeti.Cadlag.apply_entrance_le`: by right continuity, a path takes a value at most
  `1 / (n + 1)` at a finite entrance time `entrance n w`.
* `TauCeti.Cadlag.exists_pos_le_apply_of_lt_life`: every path, regular or not, is bounded below
  by a positive constant on `[0, t]` whenever `t < life w`, and `TauCeti.Cadlag.coe_lt_life_iff`:
  conversely such a bound gives `t < life w`. Hence a path is regular exactly when it vanishes from
  its lifetime onwards (`TauCeti.Cadlag.regular_iff`).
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

/-- The lifetime of a real càdlàg path, the supremum over `n` of its first entrance times below
`1 / (n + 1)`. -/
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
    entrance n w < τ ↔ ∃ t : ℝ≥0, (t : ℝ≥0∞) < τ ∧ w t < 1 / ((n : ℝ) + 1) := by
  simp only [lt_iff_not_ge, le_entrance_iff, not_forall, exists_prop]
  exact exists_congr fun _ ↦ and_comm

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

/-! ### Stopping times -/

/-- The first entrance time below `1 / (n + 1)` is a stopping time for the right-continuous hull
of the canonical filtration. -/
theorem isStoppingTime_entrance (n : ℕ) :
    IsStoppingTime (canonicalFiltration ℝ).rightCont (entrance n) := by
  simp_rw [funext (entrance_def n)]
  exact Adapted.isStoppingTime_hittingAfter_of_isOpen_of_isRightContinuous
    (canonicalFiltration_le_iff.1 (Filtration.le_rightCont _))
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

end Cadlag

end TauCeti
