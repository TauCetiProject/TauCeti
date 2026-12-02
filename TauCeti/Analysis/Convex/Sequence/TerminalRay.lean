/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Sequence.Basic
public import Mathlib.Order.Filter.EventuallyConst
import Mathlib.Tactic.Ring

/-!
# Terminal rays of height sequences

`IsTerminalRay` records agreement with a finite affine ray from a given index.
`IsTerminalRay_iff_finite_and_unitSlope_eq` is the simplification rule for the ray
predicate: it uses the intrinsic `unitSlope` rather than expanding the affine formula.
`IsTerminalRay.exists_iff_not_bddAbove_and_eventuallyConst_unitSlope` characterizes
the existence of a ray for a sequence with order-connected finite domain.
-/

public section

namespace TauCeti

/-- The heights of `h` agree on `n ≥ q` with the finite affine ray of slope `σ`
through the height at `q`. The index `q` need not be the first index of agreement. -/
def IsTerminalRay (h : ℕ → WithTop ℝ) (q : ℕ) (σ : ℝ) : Prop :=
  ∀ n ≥ q, h n = (((h q).untop₀ + σ * ((n : ℝ) - q) : ℝ) : WithTop ℝ)

/-- A ray of slope `σ` starts at `q` exactly when the heights from `q` onward are
finite and their unit slopes equal `σ`. This does not require convexity. -/
@[simp] theorem IsTerminalRay_iff_finite_and_unitSlope_eq {h : ℕ → WithTop ℝ} {q : ℕ} {σ : ℝ} :
    IsTerminalRay h q σ ↔ (∀ n ≥ q, h n ≠ ⊤) ∧ (∀ n ≥ q, unitSlope h n = σ) := by
  constructor
  · intro hray
    rw [IsTerminalRay] at hray
    refine ⟨fun n hn => ?_, fun n hn => ?_⟩
    · rw [hray n hn]
      exact WithTop.coe_ne_top
    · have hnext : q ≤ n + 1 := hn.trans n.le_succ
      rw [unitSlope_def, hray (n + 1) hnext, hray n hn]
      simp only [WithTop.untop₀_coe, Nat.cast_add, Nat.cast_one]
      ring
  · rintro ⟨hfinite, hslope⟩
    intro n hn
    have hsum : ∑ i ∈ Finset.Ico q n, unitSlope h i = σ * ((n : ℝ) - q) := calc
      _ = ∑ _i ∈ Finset.Ico q n, σ :=
        Finset.sum_congr rfl fun i hi => hslope i (Finset.mem_Ico.mp hi).1
      _ = _ := by
        simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hn]
        exact mul_comm _ _
    rw [eq_coe_add_sum_unitSlope (hfinite n hn) hn, hsum]

/-- A sequence with order-connected finite domain ends in a terminal ray exactly when
that domain is unbounded and its unit slopes are eventually constant. -/
theorem IsTerminalRay.exists_iff_not_bddAbove_and_eventuallyConst_unitSlope
    {h : ℕ → WithTop ℝ} (hh : Set.OrdConnected {n | h n ≠ ⊤}) :
    (∃ q σ, IsTerminalRay h q σ) ↔
      (¬ BddAbove {n | h n ≠ ⊤}) ∧ Filter.EventuallyConst (unitSlope h) Filter.atTop := by
  constructor
  · rintro ⟨q, σ, hray⟩
    obtain ⟨hfinite, hslope⟩ := IsTerminalRay_iff_finite_and_unitSlope_eq.mp hray
    have hunbounded : ¬ BddAbove {n | h n ≠ ⊤} := by
      refine not_bddAbove_iff.mpr fun n => ?_
      exact ⟨max q (n + 1), hfinite _ (le_max_left ..), n.lt_succ_self.trans_le (le_max_right ..)⟩
    have hconst : Filter.EventuallyConst (unitSlope h) Filter.atTop :=
      Filter.eventuallyConst_atTop.mpr ⟨q, fun n hn => (hslope n hn).trans (hslope q le_rfl).symm⟩
    exact ⟨hunbounded, hconst⟩
  · rintro ⟨hunbounded, hconst⟩
    obtain ⟨i, hi⟩ := Filter.eventuallyConst_atTop.mp hconst
    obtain ⟨q, hq, hiq⟩ := not_bddAbove_iff.mp hunbounded i
    have hfinite (n : ℕ) (hn : q ≤ n) : h n ≠ ⊤ := by
      obtain ⟨m, hm, hnm⟩ := not_bddAbove_iff.mp hunbounded n
      exact hh.out hq hm ⟨hn, hnm.le⟩
    have hslope (n : ℕ) (hn : q ≤ n) : unitSlope h n = unitSlope h i :=
      hi n (hiq.le.trans hn)
    exact ⟨q, unitSlope h i, IsTerminalRay_iff_finite_and_unitSlope_eq.mpr ⟨hfinite, hslope⟩⟩

end TauCeti
