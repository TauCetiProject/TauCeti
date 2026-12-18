/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.Measurable

/-!
# The lifetime of a real càdlàg path

For a real càdlàg path `w` and `n : ℕ`, `TauCeti.Cadlag.entrance n w` is the first entrance time
of `w` into the open half-line below `1 / (n + 1)`, that is the infimum of the times `t` with
`w t < 1 / (n + 1)`, and `∞` when there are none. These times increase with `n`, and their supremum
is the *lifetime* `TauCeti.Cadlag.life w ∈ [0, ∞]`. A path is `TauCeti.Cadlag.Regular` when it is
strictly positive before its lifetime and vanishes from its lifetime onwards. These are the path
functionals underlying positive Markov processes absorbed at zero, such as positive self-similar
Markov processes and the cells of growth-fragmentations: the lifetime is the absorption time, and
regularity says that the path stays away from zero on compact intervals before absorption.

## Main results

* `TauCeti.Cadlag.apply_entrance_le`: by right continuity, a path takes a value at most
  `1 / (n + 1)` at a finite entrance time `entrance n w`.
* `TauCeti.Cadlag.exists_pos_le_apply_of_lt_life`: every path, regular or not, is bounded below
  by a positive constant on `[0, t]` whenever `t < life w`. Hence a path is regular exactly when it
  vanishes from its lifetime onwards (`TauCeti.Cadlag.regular_iff`).
* `TauCeti.Cadlag.life_eq_of_separated` and `TauCeti.Cadlag.regular_iff_exists_separated`:
  a path is regular exactly when some `ζ ∈ [0, ∞]` has the path vanishing at every finite time
  from `ζ` on and bounded below by a positive constant on each `[0, t]` with `t < ζ`; such a `ζ`
  is the lifetime.
* `TauCeti.Cadlag.measurable_entrance`, `TauCeti.Cadlag.measurable_life` and
  `TauCeti.Cadlag.measurableSet_regular`: the entrance times and the lifetime are Borel functions
  on the Skorokhod space, and regular paths form a Borel set. All three reduce to evaluations at
  rational times by right continuity.
* `TauCeti.Cadlag.entrance_eq_sub` and `TauCeti.Cadlag.life_eq_sub`: if `w'` is `w` translated by
  a time `s` before the entrance time (respectively the lifetime) of `w`, then the corresponding
  time of `w'` is that of `w` minus `s`. No regularity is needed.

## Implementation notes

Times are extended nonnegative reals, so that lifetimes can be infinite and translated by
truncated subtraction. Mathlib's `Function.hittingAfter` is valued in `WithTop ℝ≥0` instead; the
entrance time is the same infimum, written directly in `ℝ≥0∞`.

## References

* J. Lamperti, *Semi-stable Markov processes. I*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 22
  (1972), 205–225, §§2–3.
* A. E. Kyprianou, *Fluctuations of Lévy Processes with Applications*, second edition, Springer,
  2014, §13.3.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace TauCeti

namespace Cadlag

variable {w w' : Cadlag ℝ} {n : ℕ} {s t : ℝ≥0} {τ ζ : ℝ≥0∞} {c : ℝ}

/-- The first entrance time of a real càdlàg path into the open half-line below `1 / (n + 1)`:
the infimum of the times `t` with `w t < 1 / (n + 1)`, and `∞` when there are none. -/
noncomputable def entrance (n : ℕ) (w : Cadlag ℝ) : ℝ≥0∞ :=
  ⨅ (t : ℝ≥0) (_ : w t < 1 / ((n : ℝ) + 1)), (t : ℝ≥0∞)

/-- The lifetime of a real càdlàg path, the supremum over `n` of its first entrance times below
`1 / (n + 1)`. -/
noncomputable def life (w : Cadlag ℝ) : ℝ≥0∞ :=
  ⨆ n : ℕ, entrance n w

/-- A real càdlàg path is *regular* if it is strictly positive before its lifetime and zero at
every finite time from its lifetime onwards. -/
def Regular (w : Cadlag ℝ) : Prop :=
  ∀ t : ℝ≥0, ((t : ℝ≥0∞) < life w → 0 < w t) ∧ (life w ≤ t → w t = 0)

/-! ### Entrance times -/

/-- A time is at most the first entrance time below `1 / (n + 1)` exactly when it is at most every
time at which the path is below `1 / (n + 1)`. -/
theorem le_entrance_iff : τ ≤ entrance n w ↔ ∀ t : ℝ≥0, w t < 1 / ((n : ℝ) + 1) → τ ≤ t := by
  simp only [entrance, le_iInf_iff]

/-- The first entrance time below `1 / (n + 1)` is before `τ` exactly when the path is below
`1 / (n + 1)` at some time before `τ`. -/
theorem entrance_lt_iff :
    entrance n w < τ ↔ ∃ t : ℝ≥0, (t : ℝ≥0∞) < τ ∧ w t < 1 / ((n : ℝ) + 1) := by
  simp only [entrance, iInf_lt_iff, exists_prop]
  exact exists_congr fun _ ↦ and_comm

/-- The first entrance time below `1 / (n + 1)` is at most any time at which the path is below
`1 / (n + 1)`. -/
theorem entrance_le_of_apply_lt (h : w t < 1 / ((n : ℝ) + 1)) : entrance n w ≤ t :=
  iInf₂_le t h

/-- Before its first entrance time below `1 / (n + 1)`, a path stays at least `1 / (n + 1)`. -/
theorem one_div_le_apply_of_lt_entrance (h : (t : ℝ≥0∞) < entrance n w) :
    1 / ((n : ℝ) + 1) ≤ w t :=
  not_lt.1 fun ht ↦ (entrance_le_of_apply_lt ht).not_gt h

/-- The first entrance times below `1 / (n + 1)` increase with `n`. -/
theorem entrance_mono (w : Cadlag ℝ) : Monotone fun n ↦ entrance n w := by
  intro m n hmn
  refine le_entrance_iff.2 fun t ht ↦ entrance_le_of_apply_lt (ht.trans_le ?_)
  gcongr

/-- If `p` holds at all times just after `t`, it holds at a rational time just after `t`. -/
private theorem exists_rat_of_eventually_nhdsGT {p : ℝ≥0 → Prop} (h : ∀ᶠ s in 𝓝[>] t, p s) :
    ∃ q : ℚ, t < (q : ℝ).toNNReal ∧ p (q : ℝ).toNNReal := by
  obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  obtain ⟨q, -, htq, hqb⟩ := (NNReal.lt_iff_exists_rat_btwn t b).1 hb
  exact ⟨q, htq, hsub ⟨htq, hqb⟩⟩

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

/-- The first entrance times below `1 / (n + 1)` only need rational observation times. -/
theorem entrance_lt_iff_exists_rat :
    entrance n w < τ ↔
      ∃ q : ℚ, ((q : ℝ).toNNReal : ℝ≥0∞) < τ ∧ w (q : ℝ).toNNReal < 1 / ((n : ℝ) + 1) := by
  refine ⟨fun h ↦ ?_, fun ⟨q, hq, hw⟩ ↦ entrance_lt_iff.2 ⟨(q : ℝ).toNNReal, hq, hw⟩⟩
  obtain ⟨t, htτ, ht⟩ := entrance_lt_iff.1 h
  have hτ : ∀ᶠ s : ℝ≥0 in 𝓝[>] t, (s : ℝ≥0∞) < τ := nhdsWithin_le_nhds <|
    (ENNReal.continuous_coe.tendsto t).eventually (eventually_lt_nhds htτ)
  have hw : ∀ᶠ s in 𝓝[>] t, w s < 1 / ((n : ℝ) + 1) :=
    (w.isCadlag.isRightContinuous t).eventually (Iio_mem_nhds ht)
  obtain ⟨q, -, hq⟩ := exists_rat_of_eventually_nhdsGT (hτ.and hw)
  exact ⟨q, hq⟩

/-- Each first entrance time below `1 / (n + 1)` is a Borel function on the Skorokhod space. -/
theorem measurable_entrance (n : ℕ) : Measurable (entrance n) := by
  refine measurable_of_Iio fun τ ↦ ?_
  have : entrance n ⁻¹' Iio τ = ⋃ q : ℚ,
      {_w : Cadlag ℝ | ((q : ℝ).toNNReal : ℝ≥0∞) < τ} ∩
        {w | w (q : ℝ).toNNReal < 1 / ((n : ℝ) + 1)} := by
    ext w
    simp [entrance_lt_iff_exists_rat]
  rw [this]
  exact .iUnion fun q ↦ (MeasurableSet.const _).inter
    (measurableSet_lt (measurable_eval _) measurable_const)

/-- Translating a path by a time `s` before its first entrance below `1 / (n + 1)` translates that
entrance time by `s`. -/
theorem entrance_eq_sub (hw' : ∀ t, w' t = w (s + t)) (hs : (s : ℝ≥0∞) < entrance n w) :
    entrance n w' = entrance n w - s := by
  -- Every time at which `w` is below `1 / (n + 1)` comes after `s`.
  have hlt : ∀ r : ℝ≥0, w r < 1 / ((n : ℝ) + 1) → s ≤ r := fun r hr ↦ by
    by_contra! hrs
    exact (one_div_le_apply_of_lt_entrance
      ((ENNReal.coe_lt_coe.2 hrs).trans hs)).not_gt hr
  have key : entrance n w = s + entrance n w' := by
    refine le_antisymm (le_of_forall_gt fun τ hτ ↦ ?_) (le_entrance_iff.2 fun r hr ↦ ?_)
    · obtain ⟨t, htτ, ht⟩ := entrance_lt_iff.1 (lt_tsub_iff_left.2 hτ)
      exact entrance_lt_iff.2 ⟨s + t, by simpa using lt_tsub_iff_left.1 htτ, hw' t ▸ ht⟩
    · have hrs := hlt r hr
      have h' : w' (r - s) < 1 / ((n : ℝ) + 1) := by rwa [hw', add_tsub_cancel_of_le hrs]
      calc (s : ℝ≥0∞) + entrance n w' ≤ s + (r - s : ℝ≥0) := by
            gcongr; exact entrance_le_of_apply_lt h'
        _ = r := by rw [← ENNReal.coe_add, add_tsub_cancel_of_le hrs]
  rw [key, ENNReal.add_sub_cancel_left ENNReal.coe_ne_top]

/-! ### The lifetime -/

/-- The lifetime is the supremum of the first entrance times below `1 / (n + 1)`. -/
theorem life_def (w : Cadlag ℝ) : life w = ⨆ n : ℕ, entrance n w := (rfl)

/-- Every first entrance time below `1 / (n + 1)` is at most the lifetime. -/
theorem entrance_le_life (n : ℕ) (w : Cadlag ℝ) : entrance n w ≤ life w :=
  le_iSup (fun n ↦ entrance n w) n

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

/-- The lifetime is characterised by absorption at zero from it on and separation from zero on
each compact interval before it. -/
theorem life_eq_of_separated (hzero : ∀ t : ℝ≥0, ζ ≤ t → w t = 0)
    (hsep : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ → ∃ ε > 0, ∀ s ≤ t, ε ≤ w s) : life w = ζ := by
  refine le_antisymm ?_ (ENNReal.le_of_forall_nnreal_lt fun t ht ↦ ?_)
  · rcases eq_top_or_lt_top ζ with rfl | hζ
    · exact le_top
    · have hcoe : (ζ.toNNReal : ℝ≥0∞) = ζ := ENNReal.coe_toNNReal hζ.ne
      exact hcoe ▸ life_le_of_apply_nonpos (hzero _ hcoe.ge).le
  · obtain ⟨ε, hε, hle⟩ := hsep t ht
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    refine (le_entrance_iff.2 fun s hs ↦ ?_).trans (entrance_le_life n w)
    by_contra! hst
    exact (hn.trans_le (hle s (ENNReal.coe_lt_coe.1 hst).le)).not_gt hs

/-- Translating a path by a time `s` before its lifetime translates the lifetime by `s`. -/
theorem life_eq_sub (hw' : ∀ t, w' t = w (s + t)) (hs : (s : ℝ≥0∞) < life w) :
    life w' = life w - s := by
  obtain ⟨N, hN⟩ := lt_life_iff.1 hs
  -- From `N` on the entrance times of `w'` are those of `w` translated by `s`.
  have heq : ∀ n, N ≤ n → entrance n w' = entrance n w - s := fun n hn ↦
    entrance_eq_sub hw' (hN.trans_le (entrance_mono w hn))
  rw [life_def, life_def, ENNReal.iSup_sub]
  refine le_antisymm (iSup_le fun n ↦ ?_) (iSup_le fun n ↦ ?_)
  · calc entrance n w' ≤ entrance (max n N) w' := entrance_mono w' (le_max_left n N)
      _ = entrance (max n N) w - s := heq _ (le_max_right n N)
      _ ≤ ⨆ m, (entrance m w - s) := le_iSup (fun m ↦ entrance m w - s) _
  · calc entrance n w - s ≤ entrance (max n N) w - s := by
          gcongr; exact entrance_mono w (le_max_left n N)
      _ = entrance (max n N) w' := (heq _ (le_max_right n N)).symm
      _ ≤ ⨆ m, entrance m w' := le_iSup (fun m ↦ entrance m w') _

/-- The lifetime is a Borel function on the Skorokhod space. -/
theorem measurable_life : Measurable life := by
  simp_rw [funext life_def]
  exact .iSup measurable_entrance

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
`ζ` is the lifetime, by `TauCeti.Cadlag.life_eq_of_separated`. -/
theorem regular_iff_exists_separated : Regular w ↔ ∃ ζ : ℝ≥0∞,
    (∀ t : ℝ≥0, ζ ≤ t → w t = 0) ∧ ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ → ∃ ε > 0, ∀ s ≤ t, ε ≤ w s := by
  refine ⟨fun h ↦ ⟨life w, fun t ↦ h.apply_eq_zero, fun t ↦ exists_pos_le_apply_of_lt_life⟩, ?_⟩
  rintro ⟨ζ, hzero, hsep⟩
  rw [regular_iff, life_eq_of_separated hzero hsep]
  exact hzero

/-- Regularity only needs observations at rational times after the lifetime. -/
theorem regular_iff_forall_rat :
    Regular w ↔ ∀ q : ℚ, life w < (q : ℝ).toNNReal → w (q : ℝ).toNNReal = 0 := by
  refine ⟨fun h q hq ↦ h.apply_eq_zero hq.le, fun h ↦ regular_iff.2 fun t ht ↦ ?_⟩
  by_contra hne
  -- By right continuity the path stays nonzero just after `t`, in particular at a rational time.
  obtain ⟨q, htq, hq⟩ := exists_rat_of_eventually_nhdsGT
    ((w.isCadlag.isRightContinuous t).eventually (isOpen_ne.mem_nhds hne))
  exact hq (h q (ht.trans_lt (ENNReal.coe_lt_coe.2 htq)))

/-- Regular paths form a Borel subset of the Skorokhod space. -/
theorem measurableSet_regular : MeasurableSet {w : Cadlag ℝ | Regular w} := by
  simp_rw [regular_iff_forall_rat, ofPred_forall]
  exact .iInter fun q ↦ (measurableSet_lt measurable_life measurable_const).imp
    (measurableSet_eq_fun (measurable_eval _) measurable_const)

/-! ### Constant paths -/

/-- A strictly positive constant path has infinite lifetime. -/
theorem life_const_of_pos (hc : 0 < c) : life (const c) = ⊤ := by
  refine life_eq_of_separated (fun t ht ↦ by simp at ht) fun _ _ ↦ ⟨c, hc, fun _ _ ↦ ?_⟩
  simp

/-- A nonpositive constant path has lifetime zero. -/
theorem life_const_of_nonpos (hc : c ≤ 0) : life (const c) = 0 :=
  nonpos_iff_eq_zero.1 (life_le_of_apply_nonpos (t := 0) (by simpa using hc))

/-- A constant path is regular exactly when its value is nonnegative. -/
theorem regular_const_iff : Regular (const c) ↔ 0 ≤ c := by
  refine ⟨fun h ↦ by simpa using h.nonneg 0, fun hc ↦ regular_iff.2 fun t ht ↦ ?_⟩
  rcases hc.lt_or_eq with hc | rfl
  · simp [life_const_of_pos hc] at ht
  · exact const_apply 0 t

end Cadlag

end TauCeti
