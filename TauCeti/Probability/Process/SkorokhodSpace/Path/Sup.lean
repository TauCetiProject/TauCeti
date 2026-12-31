/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.Reflected
import TauCeti.Probability.Process.SkorokhodSpace.Extrema

/-!
# The supremum of a real càdlàg path over an interval

For a real càdlàg path `x` and times `s ≤ t`, `TauCeti.Cadlag.pathSup x s t = sup_{[s,t]} x` is the
supremum of `x` over the compact interval `[s, t]`, on which a càdlàg path is bounded. For `s > t`
the interval is empty and `pathSup x s t` is the junk value `sSup ∅ = 0`
(`TauCeti.Cadlag.pathSup_of_lt`). It is the negated infimum `TauCeti.Cadlag.pathInf` of the negated
path (`TauCeti.Cadlag.pathInf_negPath`), from which its order properties follow, and it extends the
running supremum, which is the case `s = 0` (`TauCeti.Cadlag.pathSup_zero_left`).

The supremum over `[s, s + u]` is the value at `s` plus the running supremum at `u` of the path
restarted at `s` (`TauCeti.Cadlag.pathSup_self_add`). So the supremum is jointly Borel measurable in
the path and both ends of the interval (`TauCeti.Cadlag.measurable_pathSup₃`).

## Main declarations

* `TauCeti.Cadlag.pathSup`: the supremum `sup_{[s,t]} x`.
* `TauCeti.Cadlag.pathInf_negPath`, `TauCeti.Cadlag.pathSup_negPath`: negating the path exchanges
  its suprema and its infima, up to sign.
* `TauCeti.Cadlag.le_pathSup`, `TauCeti.Cadlag.pathSup_le_iff`, `TauCeti.Cadlag.lt_pathSup_iff`:
  its order characterization, and `TauCeti.Cadlag.leftLim_le_pathSup`: it is also at least the left
  limits of the path inside the interval.
* `TauCeti.Cadlag.pathSup_eq_runningSup_of_max_leftLim_eq`: if the path reaches its supremum over
  `[0, t]` at a time after `r`, this is also its supremum over `[r, t]`.
* `TauCeti.Cadlag.pathSup_restart`, `TauCeti.Cadlag.pathSup_self_add`: relations with the path
  restarted at a time.
* `TauCeti.Cadlag.measurable_pathSup₃`, `TauCeti.Cadlag.measurable_pathSup`: measurability.
-/

public section

open Filter Function Set
open scoped NNReal Pointwise Topology

namespace TauCeti.Cadlag

variable (x : Cadlag ℝ) {r s t : ℝ≥0}

/-- A real càdlàg path is bounded above on every compact interval. -/
theorem bddAbove_image_Icc (s t : ℝ≥0) : BddAbove (x '' Icc s t) :=
  (x.bddAbove_image_Iic t).mono (image_mono Icc_subset_Iic_self)

/-- The supremum `sup_{[s,t]} x` of a real càdlàg path `x` over the interval `[s, t]`. It is the
junk value `0` when `t < s`. -/
noncomputable def pathSup (s t : ℝ≥0) : ℝ :=
  sSup (x '' Icc s t)

/-- The defining formula of the supremum over an interval. -/
theorem pathSup_def (s t : ℝ≥0) : x.pathSup s t = sSup (x '' Icc s t) := (rfl)

/-- The infimum of the negated path over `[s, t]` is the negated supremum of the path. -/
@[simp] theorem pathInf_negPath (s t : ℝ≥0) : (negPath x).pathInf s t = -x.pathSup s t := by
  rw [pathInf_def, coe_negPath, image_comp, image_neg_eq_neg, Real.sInf_neg, pathSup]

/-- The supremum of the negated path over `[s, t]` is the negated infimum of the path. -/
@[simp] theorem pathSup_negPath (s t : ℝ≥0) : (negPath x).pathSup s t = -x.pathInf s t := by
  rw [← neg_eq_iff_eq_neg, ← pathInf_negPath, negPath_negPath]

/-- The supremum over `[s, t]` is at least the value at any time of `[s, t]`. -/
theorem le_pathSup (hsr : s ≤ r) (hrt : r ≤ t) : x r ≤ x.pathSup s t := by
  simpa using (negPath x).pathInf_le hsr hrt

/-- The supremum over `[s, t]` is at most `a` exactly when the path is, at every time of
`[s, t]`. -/
theorem pathSup_le_iff (hst : s ≤ t) {a : ℝ} :
    x.pathSup s t ≤ a ↔ ∀ r, s ≤ r → r ≤ t → x r ≤ a := by
  simpa using (negPath x).le_pathInf_iff hst (a := -a)

/-- The supremum over `[s, t]` exceeds `a` exactly when the path does, at some time of `[s, t]`. -/
theorem lt_pathSup_iff (hst : s ≤ t) {a : ℝ} :
    a < x.pathSup s t ↔ ∃ r, s ≤ r ∧ r ≤ t ∧ a < x r := by
  simpa using (x.pathSup_le_iff hst (a := a)).not

/-- The supremum over the interval `[t, t]` is the value at `t`. -/
@[simp] theorem pathSup_self (t : ℝ≥0) : x.pathSup t t = x t := by
  rw [← neg_inj, ← pathInf_negPath, pathInf_self, negPath_apply]

/-- For `t < s` the interval `[s, t]` is empty and the supremum is the junk value `0`. -/
theorem pathSup_of_lt (hts : t < s) : x.pathSup s t = 0 := by
  simpa using (negPath x).pathInf_of_lt hts

/-- The supremum over `[0, t]` is the running supremum at `t`. -/
@[simp] theorem pathSup_zero_left (t : ℝ≥0) : x.pathSup 0 t = x.runningSup t := by
  rw [pathSup, runningSup_apply, ← Icc_bot, bot_eq_zero]

/-- The supremum over `[s, t]` is at least the left limit of the path at any time `r ∈ (s, t]`. -/
theorem leftLim_le_pathSup (hsr : s < r) (hrt : r ≤ t) : leftLim x r ≤ x.pathSup s t := by
  simpa using (negPath x).pathInf_le_leftLim hsr hrt

variable {x} in
/-- If the path reaches its supremum over `[0, t]`, as a value or as a left limit, at a time
`s ∈ (r, t]`, then this is also its supremum over `[r, t]`. -/
theorem pathSup_eq_runningSup_of_max_leftLim_eq (hrs : r < s) (hst : s ≤ t)
    (hs : max (leftLim x s) (x s) = x.runningSup t) : x.pathSup r t = x.runningSup t :=
  le_antisymm ((x.pathSup_le_iff (hrs.le.trans hst)).2 fun _ _ hu ↦ x.le_runningSup hu)
    (hs.ge.trans (max_le (x.leftLim_le_pathSup hrs hst) (x.le_pathSup hrs.le hst)))

/-- For `s ≤ t`, the supremum over `[s, t]` of the path restarted at `τ` is the supremum of the path
over `[τ + s, τ + t]`, seen from its value at `τ`. -/
theorem pathSup_restart (τ : ℝ≥0) (hst : s ≤ t) :
    (restart τ x).pathSup s t = x.pathSup (τ + s) (τ + t) - x τ := by
  have h := (negPath x).pathInf_restart τ hst
  rw [restart_negPath, pathInf_negPath, pathInf_negPath, negPath_apply] at h
  linarith

/-- The supremum over `[s, s + u]` is the value at `s` plus the running supremum at `u` of the path
restarted at `s`. -/
theorem pathSup_self_add (s u : ℝ≥0) :
    x.pathSup s (s + u) = x s + (restart s x).runningSup u := by
  rw [← pathSup_zero_left, x.pathSup_restart s zero_le, add_zero, add_sub_cancel]

/-- The supremum `sup_{[s,t]} x` is jointly Borel measurable in the path `x` and the times `s`
and `t`. -/
theorem measurable_pathSup₃ :
    Measurable fun p : Cadlag ℝ × ℝ≥0 × ℝ≥0 ↦ p.1.pathSup p.2.1 p.2.2 := by
  have hfun : (fun p : Cadlag ℝ × ℝ≥0 × ℝ≥0 ↦ p.1.pathSup p.2.1 p.2.2) = fun p ↦
      if p.2.1 ≤ p.2.2 then p.1 p.2.1 + (restart p.2.1 p.1).runningSup (p.2.2 - p.2.1) else 0 := by
    ext ⟨x, s, t⟩
    split_ifs with hst
    · rw [← pathSup_self_add, add_tsub_cancel_of_le hst]
    · exact x.pathSup_of_lt (not_le.1 hst)
  rw [hfun]
  exact Measurable.ite (measurableSet_le measurable_snd.fst measurable_snd.snd)
    ((measurable_eval₂.comp (measurable_fst.prodMk measurable_snd.fst)).add
      (measurable_runningSup₂.comp ((measurable_restart₂.comp
        (measurable_snd.fst.prodMk measurable_fst)).prodMk
          (measurable_snd.snd.sub measurable_snd.fst)))) measurable_const

/-- For fixed times, the supremum `sup_{[s,t]} x` is Borel measurable in the path. -/
theorem measurable_pathSup (s t : ℝ≥0) : Measurable fun x : Cadlag ℝ ↦ x.pathSup s t :=
  measurable_pathSup₃.comp (measurable_id.prodMk (measurable_const (a := (s, t))))

end TauCeti.Cadlag
