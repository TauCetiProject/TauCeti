/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.Drawdown
import TauCeti.Examples.Probability.Process.SkorokhodSpace.FirstPassage
import TauCeti.Examples.Probability.Process.SkorokhodSpace.Reflected
import Mathlib.NumberTheory.Real.Irrational

/-!
# Checks: zeros of the drawdown of explicit paths

The drawdown of a real càdlàg path `x` is `S - x`, with `S` the running supremum of `x`. These
examples check, on three explicit paths, the test of
`TauCeti.Cadlag.exists_measurableSet_stop_iff_exists_runningSup_eq` for a zero of the drawdown in
an interval, and the hypothesis that the path has no negative jump:

* the continuous path `t ↦ -min t |t - √2|` has running supremum `0`, and `√2` is the only zero of
  its drawdown in `[1, 2]`. The drawdown is positive at every rational time of `[1, 2]`, although
  its infimum over these times is `0`: a test at rational times has to use the infimum. Every set
  `B` as in the test for `[1, 2]` contains this path stopped at `2`, but not `t ↦ -t` stopped
  at `2`;
* the path `t - 2 · 1_{[1, ∞)}(t)` has a negative jump at `1`. The zero set of its drawdown contains
  `[0, 1)` but not `1`, so it is not closed;
* the path equal to `1 - |t - 1|` on `[0, 2)`, to `t - 2` on `[2, 3)` and to `-1` from `3` on has a
  negative jump at `3`. Its drawdown has infimum `0` over `[2, 3]` and no zero there.
-/

open Function Set TauCeti.Cadlag
open TauCeti.Examples.CadlagReflected
open TauCeti.Examples.CadlagFirstPassage (linearPath)
open scoped NNReal

public noncomputable section

namespace TauCeti.Examples.CadlagDrawdown

/-- The path `t ↦ -min t |t - √2|`. -/
def irrationalZeroPath : Cadlag ℝ :=
  ofContinuous ⟨fun t : ℝ≥0 ↦ -min (t : ℝ) |(t : ℝ) - √2|, by fun_prop⟩

/-- The values of `irrationalZeroPath`. -/
@[simp] theorem irrationalZeroPath_apply (t : ℝ≥0) :
    irrationalZeroPath t = -min (t : ℝ) |(t : ℝ) - √2| := by
  simp [irrationalZeroPath]

/-- The path `t ↦ -min t |t - √2|` is continuous, so it has no negative jump. -/
theorem leftLim_irrationalZeroPath_le (t : ℝ≥0) :
    leftLim irrationalZeroPath t ≤ irrationalZeroPath t := by
  have hc : Continuous irrationalZeroPath :=
    (by fun_prop : Continuous fun t : ℝ≥0 ↦ -min (t : ℝ) |(t : ℝ) - √2|).congr
      fun t ↦ (irrationalZeroPath_apply t).symm
  exact hc.continuousWithinAt.leftLim_eq.le

/-- The running supremum of `t ↦ -min t |t - √2|` is `0` at every time. -/
@[simp] theorem runningSup_irrationalZeroPath (t : ℝ≥0) : irrationalZeroPath.runningSup t = 0 := by
  refine le_antisymm ((runningSup_le_iff _).2 fun s _ ↦ ?_) ?_
  · rw [irrationalZeroPath_apply, neg_nonpos]
    positivity
  · simpa using irrationalZeroPath.le_runningSup (zero_le (a := t))

/-- The only time of `[1, 2]` at which `t ↦ -min t |t - √2|` equals its running supremum is `√2`. -/
theorem setOf_runningSup_irrationalZeroPath_eq_inter_Icc :
    {u | irrationalZeroPath.runningSup u = irrationalZeroPath u} ∩ Icc 1 2 = {NNReal.sqrt 2} := by
  have h1 : (1 : ℝ≥0) ≤ NNReal.sqrt 2 := NNReal.le_sqrt_iff_sq_le.2 (by norm_num)
  have h2 : NNReal.sqrt 2 ≤ 2 := NNReal.sqrt_le_iff_le_sq.2 (by norm_num)
  ext u
  simp only [mem_inter_iff, mem_ofPred_eq, mem_singleton_iff, runningSup_irrationalZeroPath,
    irrationalZeroPath_apply]
  constructor
  · rintro ⟨hu, hu1, -⟩
    have hpos : (0 : ℝ) < u := by exact_mod_cast one_pos.trans_le hu1
    rcases min_choice (u : ℝ) |(u : ℝ) - √2| with h | h <;> rw [h] at hu
    · linarith
    · exact NNReal.coe_injective (by simpa [sub_eq_zero] using hu.symm)
  · rintro rfl
    exact ⟨by simp, h1, h2⟩

/-- At every rational time of `[1, 2]`, the drawdown of `t ↦ -min t |t - √2|` is positive. -/
example {u : ℝ≥0} (hu : u ∈ Icc 1 2) (hq : (u : ℝ) ∈ range ((↑) : ℚ → ℝ)) :
    0 < irrationalZeroPath.runningSup u - irrationalZeroPath u := by
  refine lt_of_le_of_ne (sub_nonneg.2 (self_le_runningSup _ _)) fun h ↦ irrational_sqrt_two ?_
  have hmem := setOf_runningSup_irrationalZeroPath_eq_inter_Icc.subset ⟨sub_eq_zero.1 h.symm, hu⟩
  simpa [mem_singleton_iff.1 hmem] using hq

/-- The infimum of the drawdown of `t ↦ -min t |t - √2|` over the rational times of `[1, 2]` is
`0`. -/
example : sInf ((fun u ↦ irrationalZeroPath.runningSup u - irrationalZeroPath u) ''
    {u ∈ Icc 1 2 | (u : ℝ) ∈ range ((↑) : ℚ → ℝ)}) = 0 := by
  have hne : {u ∈ Icc (1 : ℝ≥0) 2 | (u : ℝ) ∈ range ((↑) : ℚ → ℝ)}.Nonempty :=
    ⟨1, ⟨le_rfl, one_le_two⟩, 1, by simp⟩
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt (hne.image _)
    (forall_mem_image.2 fun u _ ↦ sub_nonneg.2 (self_le_runningSup _ u)) fun ε hε ↦ ?_
  -- A rational time just after `√2` has drawdown less than `ε`.
  have h2 : √2 < 2 := (Real.sqrt_lt' two_pos).2 (by norm_num)
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (lt_min h2 (lt_add_of_pos_right √2 hε))
  obtain ⟨u, hu⟩ : ∃ u : ℝ≥0, (u : ℝ) = q := ⟨⟨q, (Real.sqrt_nonneg 2).trans hq.le⟩, rfl⟩
  rw [← hu] at hq hq'
  have hu1 : (1 : ℝ) ≤ u := Real.one_lt_sqrt_two.le.trans hq.le
  have hu2 : (u : ℝ) ≤ 2 := hq'.le.trans (min_le_left _ _)
  refine ⟨_, mem_image_of_mem _ ⟨⟨by exact_mod_cast hu1, by exact_mod_cast hu2⟩, q, hu.symm⟩, ?_⟩
  rw [runningSup_irrationalZeroPath, irrationalZeroPath_apply, zero_sub, neg_neg]
  refine (min_le_right _ _).trans_lt ?_
  rw [abs_of_pos (sub_pos.2 hq), sub_lt_iff_lt_add']
  exact hq'.trans_le (min_le_right _ _)

/-- Every set `B` with the property of
`TauCeti.Cadlag.exists_measurableSet_stop_iff_exists_runningSup_eq` for the interval `[1, 2]`
contains the path `t ↦ -min t |t - √2|` stopped at `2`, and does not contain the path `t ↦ -t`
stopped at `2`, whose drawdown `t ↦ t` vanishes only at `0`. -/
example {B : Set (Cadlag ℝ)} (h : ∀ x : Cadlag ℝ, (∀ u : ℝ≥0, leftLim x u ≤ x u) →
      ((∃ u ∈ Icc 1 2, x.runningSup u = x u) ↔ stop 2 x ∈ B)) :
    stop 2 irrationalZeroPath ∈ B ∧ stop 2 descendingPath ∉ B := by
  refine ⟨(h _ leftLim_irrationalZeroPath_le).1 ?_, fun hmem ↦ ?_⟩
  · obtain ⟨hS, hu⟩ :=
      setOf_runningSup_irrationalZeroPath_eq_inter_Icc.superset (mem_singleton _)
    exact ⟨_, hu, hS⟩
  · obtain ⟨u, hu, hSu⟩ :=
      (h _ fun t ↦ continuous_descendingPath.continuousWithinAt.leftLim_eq.le).2 hmem
    have h0 := descendingPath.le_runningSup (zero_le (a := u))
    rw [hSu, descendingPath_apply, descendingPath_apply, NNReal.coe_zero, neg_zero,
      Left.nonneg_neg_iff] at h0
    exact (one_pos.trans_le hu.1).not_ge (by exact_mod_cast h0)

/-- The path `t - 2 · 1_{[1, ∞)}(t)`, which has a negative jump at `1`. -/
def jumpDownPath : Cadlag ℝ :=
  concat 1 linearPath (ofContinuous ⟨fun t : ℝ≥0 ↦ (t : ℝ) - 1, by fun_prop⟩)

/-- The values of `jumpDownPath`. -/
theorem jumpDownPath_apply (t : ℝ≥0) :
    jumpDownPath t = t - 2 * if 1 ≤ t then 1 else 0 := by
  rcases lt_or_ge t 1 with h | h
  · simp [jumpDownPath, h, h.not_ge]
  · simp [jumpDownPath, h]
    ring

/-- The drawdown of `t - 2 · 1_{[1, ∞)}(t)` vanishes on `[0, 1)` but not at `1`, so its zero set is
not closed: `TauCeti.Cadlag.isClosed_setOf_runningSup_eq` needs a path without negative jumps. -/
example : Ico 0 1 ⊆ {u | jumpDownPath.runningSup u = jumpDownPath u} ∧
    jumpDownPath.runningSup 1 - jumpDownPath 1 = 2 ∧
    ¬IsClosed {u | jumpDownPath.runningSup u = jumpDownPath u} := by
  have hzero : Ico 0 1 ⊆ {u | jumpDownPath.runningSup u = jumpDownPath u} := by
    refine fun u hu ↦ le_antisymm ((runningSup_le_iff _).2 fun s hs ↦ ?_) (self_le_runningSup _ u)
    simpa [jumpDownPath_apply, hu.2.not_ge, (hs.trans_lt hu.2).not_ge] using hs
  have hmem : (1 : ℝ≥0) ∈ closure (Ico 0 1) := by
    rw [closure_Ico zero_ne_one]
    exact right_mem_Icc.2 zero_le_one
  have hone : jumpDownPath.runningSup 1 = 1 := by
    refine le_antisymm ((runningSup_le_iff _).2 fun s hs ↦ ?_) ?_
    · have hs' : (s : ℝ) ≤ 1 := by exact_mod_cast hs
      rw [jumpDownPath_apply]
      split_ifs <;> linarith
    · -- The path is `t` at every `t < 1`, so its supremum up to time `1` is at least `1`.
      have hle : Ico 0 1 ⊆ {t : ℝ≥0 | (t : ℝ) ≤ jumpDownPath.runningSup 1} := fun t ht ↦ by
        simpa [jumpDownPath_apply, ht.2.not_ge] using jumpDownPath.le_runningSup ht.2.le
      simpa using closure_minimal hle (isClosed_le NNReal.continuous_coe continuous_const) hmem
  have hdraw : jumpDownPath.runningSup 1 - jumpDownPath 1 = 2 := by
    rw [hone, jumpDownPath_apply]
    norm_num
  refine ⟨hzero, hdraw, fun hclosed ↦ ?_⟩
  have h1 : jumpDownPath.runningSup 1 = jumpDownPath 1 := closure_minimal hzero hclosed hmem
  norm_num [h1] at hdraw

/-- The path equal to `1 - |t - 1|` on `[0, 2)`, to `t - 2` on `[2, 3)` and to `-1` from `3` on. It
has a negative jump at `3`. -/
def unattainedPath : Cadlag ℝ :=
  concat 3 (ofContinuous ⟨fun t : ℝ≥0 ↦ max (1 - |(t : ℝ) - 1|) (t - 2), by fun_prop⟩) (const (-1))

/-- The values of `unattainedPath`. -/
theorem unattainedPath_apply (t : ℝ≥0) :
    unattainedPath t = if t < 3 then max (1 - |(t : ℝ) - 1|) (t - 2) else -1 := by
  simp [unattainedPath, concat_apply]

/-- From time `1` on, the running supremum is `1`, the value of the path at time `1`. -/
theorem runningSup_unattainedPath {t : ℝ≥0} (ht : 1 ≤ t) : unattainedPath.runningSup t = 1 := by
  refine le_antisymm ((runningSup_le_iff _).2 fun s _ ↦ ?_) ?_
  · rw [unattainedPath_apply]
    split_ifs with h
    · have hs : (s : ℝ) < 3 := by exact_mod_cast h
      exact max_le (sub_le_self _ (abs_nonneg _)) (by linarith)
    · norm_num
  · refine le_of_eq_of_le ?_ (unattainedPath.le_runningSup ht)
    norm_num [unattainedPath_apply]

/-- On `[2, 3]` the drawdown of this path has infimum `0` and no zero. So the vanishing of the
infimum detects a zero on paths without negative jumps
(`TauCeti.Cadlag.exists_runningSup_eq_iff_sInf_eq_zero`), but not on all càdlàg paths. -/
example : sInf ((fun u ↦ unattainedPath.runningSup u - unattainedPath u) '' Icc 2 3) = 0 ∧
    ¬∃ u ∈ Icc (2 : ℝ≥0) 3, unattainedPath.runningSup u = unattainedPath u := by
  have hdraw {u : ℝ≥0} (hu : u ∈ Icc 2 3) : unattainedPath.runningSup u - unattainedPath u =
      if u < 3 then 3 - (u : ℝ) else 2 := by
    have hu2 : (2 : ℝ) ≤ u := by exact_mod_cast hu.1
    rw [runningSup_unattainedPath (one_le_two.trans hu.1), unattainedPath_apply,
      abs_of_nonneg (by linarith), max_eq_right (by linarith)]
    split_ifs <;> ring
  have hpos {u : ℝ≥0} (hu : u ∈ Icc 2 3) :
      0 < unattainedPath.runningSup u - unattainedPath u := by
    rw [hdraw hu]
    split_ifs with h
    · exact sub_pos.2 (by exact_mod_cast h)
    · exact two_pos
  refine ⟨csInf_eq_of_forall_ge_of_forall_gt_exists_lt
    ((nonempty_Icc.2 (by norm_num)).image _) (forall_mem_image.2 fun u hu ↦ (hpos hu).le)
    fun ε hε ↦ ?_, fun ⟨u, hu, h⟩ ↦ (hpos hu).ne' (sub_eq_zero.2 h)⟩
  -- A time just before `3` has drawdown less than `ε`.
  obtain ⟨u, hu, hu3⟩ := exists_between
    (max_lt (by norm_num) (sub_lt_self 3 hε) : max (2 : ℝ) (3 - ε) < 3)
  lift u to ℝ≥0 using (two_pos.trans_le ((le_max_left _ _).trans hu.le)).le
  have hu3' : u < 3 := by exact_mod_cast hu3
  have hmem : u ∈ Icc 2 3 := ⟨by exact_mod_cast (le_max_left _ _).trans hu.le, hu3'.le⟩
  refine ⟨_, mem_image_of_mem _ hmem, ?_⟩
  rw [hdraw hmem, ite_eq_left hu3']
  linarith [(le_max_right (2 : ℝ) (3 - ε)).trans_lt hu]

end TauCeti.Examples.CadlagDrawdown
