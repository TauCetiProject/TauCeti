/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import TauCeti.MeasureTheory.Constructions.UnitInterval.Collapse
public import TauCeti.Topology.UnitInterval.Collapse

/-!
# Examples of collapsing subintervals of the unit interval

`TauCeti.exists_collapsing` collapses every family of pairwise disjoint closed subintervals of the
unit interval that does not contain the whole interval. This file computes the collapsing map for
the middle third and for the empty family, and checks that the two hypotheses are needed: the whole
interval cannot be collapsed, and neither can the two halves, which share an endpoint.
-/

public section

open Set Function MeasureTheory ProbabilityTheory Topology unitInterval

namespace TauCeti.UnitIntervalCollapse

/-- The map of the unit interval that is linear with slope `3 / 2` on `[0, 1/3]` and on `[2/3, 1]`
and constant on `[1/3, 2/3]` collapses exactly the middle third `[1/3, 2/3]`. -/
theorem exists_collapsing_middle_third :
    ∃ q : I → I, IsQuotientMap q ∧ Monotone q ∧
      (∀ s t : I, s < t → (q s = q t ↔ (1 / 3 : ℝ) ≤ s ∧ (t : ℝ) ≤ 2 / 3)) ∧
      (∀ t : I, (t : ℝ) ≤ 1 / 3 → (q t : ℝ) = 3 * t / 2) ∧
      (∀ t : I, (1 / 3 : ℝ) ≤ t → (t : ℝ) ≤ 2 / 3 → (q t : ℝ) = 1 / 2) ∧
      ∀ t : I, (2 / 3 : ℝ) ≤ t → (q t : ℝ) = (3 * t - 1) / 2 := by
  let a : Unit → I := fun _ ↦ ⟨1 / 3, by norm_num, by norm_num⟩
  let b : Unit → I := fun _ ↦ ⟨2 / 3, by norm_num, by norm_num⟩
  have hd : Pairwise (Disjoint on fun i ↦ Icc (a i) (b i)) := Subsingleton.pairwise
  have := unitInterval.isProbabilityMeasure_cond_compl_iUnion_Icc hd fun _ h ↦ by
    simpa [a] using congrArg Subtype.val h.1
  have hab : ∀ i, a i ≤ b i := fun _ ↦ Subtype.coe_le_coe.1 <| by norm_num [a, b]
  have hq (t : I) : ((volume[|(⋃ i, Icc (a i) (b i))ᶜ]).cumulative t : ℝ) =
      (t - max (min (t : ℝ) (2 / 3) - 1 / 3) 0) * (3 / 2) := by
    rw [unitInterval.coe_cumulative_cond_compl_iUnion_Icc hd hab]
    norm_num [a, b, div_eq_mul_inv]
  refine ⟨(volume[|(⋃ i, Icc (a i) (b i))ᶜ]).cumulative, Measure.isQuotientMap_cumulative _,
    Measure.monotone_cumulative _, fun s t hst ↦ ?_, fun t ht ↦ ?_, fun t ht ht' ↦ ?_,
    fun t ht ↦ ?_⟩
  · rw [unitInterval.cumulative_cond_compl_iUnion_Icc_eq_iff hd hst]
    simp [a, b, ← Subtype.coe_le_coe]
  · rw [hq, min_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  · rw [hq, min_eq_left ht', max_eq_left (by linarith)]
    ring
  · rw [hq, min_eq_right ht, max_eq_left (by norm_num)]
    ring

/-- With no intervals to collapse, collapsing by length gives the identity. -/
example (a b : Empty → I) [IsProbabilityMeasure (volume : Measure I)[|(⋃ i, Icc (a i) (b i))ᶜ]] :
    (volume[|(⋃ i, Icc (a i) (b i))ᶜ]).cumulative = id := by
  ext t
  simp

/-- The whole interval cannot be collapsed by a monotone map onto the unit interval. -/
example : ¬ ∃ q : I → I, Surjective q ∧ Monotone q ∧
    ∀ s t : I, s < t → (q s = q t ↔ ∃ _ : Unit, 0 ≤ s ∧ t ≤ 1) := fun h ↦
  (exists_collapsing_iff (a := fun _ : Unit ↦ 0) (b := fun _ ↦ 1) Subsingleton.pairwise).1 h ()
    ⟨rfl, rfl⟩

/-- A map that is constant on each of two closed intervals with a common endpoint is constant on
their union. So no map onto the unit interval is constant on `[0, 1/2]` and on `[1/2, 1]`:
the intervals to be collapsed have to be disjoint. -/
theorem not_surjective_of_const_on_halves {q : I → I} {m : I} (h₀ : ∀ t ≤ m, q t = q m)
    (h₁ : ∀ t, m ≤ t → q t = q m) : ¬ Surjective q := fun hs ↦ by
  have hc (t : I) : q t = q m := (le_total t m).elim (h₀ t) (h₁ t)
  obtain ⟨x, hx⟩ := hs 0
  obtain ⟨y, hy⟩ := hs 1
  exact zero_ne_one (hx.symm.trans ((hc x).trans ((hc y).symm.trans hy)))

end TauCeti.UnitIntervalCollapse
