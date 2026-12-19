/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DiophantineApproximation.DuffinSchaeffer.Overlap
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# A positive Duffin–Schaeffer overlap below the single-maximum threshold

With denominators 2 and 3 and constant width 3/10, the intersection is
`[7/20,13/30] ∪ [17/30,13/20]`, of length `1/6`. The larger scaled radius is
`9/10 < gcd(2,3)`, so removing the factor two from the disjointness criterion fails.
-/

public section

open Set MeasureTheory TauCeti.DuffinSchaeffer

namespace TauCeti.Examples

private theorem two_three_inter :
    dsSet (fun _ ↦ 3 / 10) 2 ∩ dsSet (fun _ ↦ 3 / 10) 3 =
      Icc (7 / 20) (13 / 30) ∪ Icc (17 / 30) (13 / 20) := by
  ext x
  simp only [Set.mem_inter_iff, mem_dsSet, Set.mem_union]
  constructor
  · rintro ⟨⟨_, a, ha, ha', hac, hax⟩, ⟨_, b, hb, hb', hbc, hbx⟩⟩
    rw [abs_le] at hax hbx
    interval_cases a <;> interval_cases b <;> norm_num at *
    all_goals first | (left; constructor <;> linarith) | (right; constructor <;> linarith)
  · have window (a q : ℕ) (ha : 1 ≤ a) (haq : a ≤ q) (hc : a.Coprime q)
        (hx : x ∈ Icc 0 1) (hw : |x - (a : ℝ) / q| ≤ 3 / 10 / q) :
        x ∈ dsSet (fun _ ↦ 3 / 10) q := mem_dsSet.mpr ⟨hx, a, ha, haq, hc, hw⟩
    intro h
    have hx : x ∈ Icc 0 1 := by
      rcases h with ⟨hl, hu⟩ | ⟨hl, hu⟩ <;> constructor <;> linarith
    refine ⟨mem_dsSet.mp (window 1 2 (by decide) (by decide) (by decide) hx ?_), ?_⟩
    · rcases h with ⟨hl, hu⟩ | ⟨hl, hu⟩ <;> rw [abs_le] <;> norm_num <;> constructor <;> linarith
    · rcases h with ⟨hl, hu⟩ | ⟨hl, hu⟩
      · refine mem_dsSet.mp (window 1 3 (by decide) (by decide) (by decide) hx ?_)
        rw [abs_le]; norm_num; constructor <;> linarith
      · refine mem_dsSet.mp (window 2 3 (by decide) (by decide) (by decide) hx ?_)
        rw [abs_le]; norm_num; constructor <;> linarith

/-- The overlap at denominators two and three has length one sixth although the
maximum scaled radius is strictly smaller than the gcd. -/
theorem volume_dsSet_two_inter_three :
    volume (dsSet (fun _ ↦ 3 / 10) 2 ∩ dsSet (fun _ ↦ 3 / 10) 3) =
    ENNReal.ofReal (1 / 6) := by
  rw [two_three_inter, measure_union _ measurableSet_Icc, Real.volume_Icc, Real.volume_Icc]
  · rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  · exact Set.disjoint_left.mpr fun _ h h' ↦ (by linarith [h.2, h'.1])

end TauCeti.Examples
