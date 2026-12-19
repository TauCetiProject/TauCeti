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

`EqAffineFrom` records agreement with a finite affine ray from a given index, without
requiring the index to be the least one. `eqAffineFrom_iff` and `EqAffineFrom.eq` give the
height equation. `eqAffineFrom_iff_finite_and_unitSlope_eq` characterizes agreement using
`unitSlope`, and `EqAffineFrom.eventually_unitSlope_eq`
identifies the eventual slope. `exists_eqAffineFrom_iff_not_bddAbove_and_eventuallyConst_unitSlope`
characterizes the existence of an affine tail for an order-connected finite domain.
-/

public section

open scoped Filter

namespace TauCeti

/-- The heights of `h` agree on `n ≥ q` with the finite affine ray of slope `σ`
through the height at `q`. The index `q` need not be the first index of agreement. -/
def EqAffineFrom (h : ℕ → WithTop ℝ) (q : ℕ) (σ : ℝ) : Prop :=
  ∀ n ≥ q, h n = (((h q).untop₀ + σ * ((n : ℝ) - q) : ℝ) : WithTop ℝ)

/-- Agreement with the affine ray from `q` is equivalent to the height equation at every
index at least `q`. This is not a simp lemma: automatic rewriting would erase the named
predicate even when callers want to use the slope and persistence API. -/
theorem eqAffineFrom_iff {h : ℕ → WithTop ℝ} {q : ℕ} {σ : ℝ} :
    EqAffineFrom h q σ ↔
      ∀ n ≥ q, h n = (((h q).untop₀ + σ * ((n : ℝ) - q) : ℝ) : WithTop ℝ) := Iff.rfl

/-- If `h` agrees with its affine ray from `q`, its height at any `n ≥ q` is given by the
ray of slope `σ` through the height at `q`. -/
theorem EqAffineFrom.eq {h : ℕ → WithTop ℝ} {q n : ℕ} {σ : ℝ}
    (haff : EqAffineFrom h q σ) (hn : q ≤ n) :
    h n = (((h q).untop₀ + σ * ((n : ℝ) - q) : ℝ) : WithTop ℝ) :=
  eqAffineFrom_iff.mp haff n hn

/-- A ray of slope `σ` starts at `q` exactly when the heights from `q` onward are
finite and their unit slopes equal `σ`. This does not require convexity. -/
theorem eqAffineFrom_iff_finite_and_unitSlope_eq {h : ℕ → WithTop ℝ} {q : ℕ} {σ : ℝ} :
    EqAffineFrom h q σ ↔ (∀ n ≥ q, h n ≠ ⊤) ∧ (∀ n ≥ q, unitSlope h n = σ) := by
  constructor
  · intro hray
    refine ⟨fun n hn => ?_, fun n hn => ?_⟩
    · rw [hray.eq hn]
      exact WithTop.coe_ne_top
    · have hnext : q ≤ n + 1 := hn.trans n.le_succ
      rw [unitSlope_def, hray.eq hnext, hray.eq hn]
      simp only [WithTop.untop₀_coe, Nat.cast_add, Nat.cast_one]
      ring
  · rintro ⟨hfinite, hslope⟩
    refine eqAffineFrom_iff.mpr fun n hn => ?_
    have hsum : ∑ i ∈ Finset.Ico q n, unitSlope h i = σ * ((n : ℝ) - q) := calc
      _ = ∑ _i ∈ Finset.Ico q n, σ :=
        Finset.sum_congr rfl fun i hi => hslope i (Finset.mem_Ico.mp hi).1
      _ = _ := by
        simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hn]
        exact mul_comm _ _
    rw [eq_coe_add_sum_unitSlope (hfinite n hn) hn, hsum]

/-- If the finite affine tail of `h` has slope `σ`, then `unitSlope h` is eventually `σ`. -/
theorem EqAffineFrom.eventually_unitSlope_eq {h : ℕ → WithTop ℝ} {q : ℕ} {σ : ℝ}
    (haff : EqAffineFrom h q σ) : ∀ᶠ n in Filter.atTop, unitSlope h n = σ :=
  Filter.eventually_atTop.mpr ⟨q, (eqAffineFrom_iff_finite_and_unitSlope_eq.mp haff).2⟩

/-- Two finite affine tails of the same sequence have the same slope. -/
theorem EqAffineFrom.slope_unique {h : ℕ → WithTop ℝ} {q q' : ℕ} {σ σ' : ℝ}
    (haff : EqAffineFrom h q σ) (haff' : EqAffineFrom h q' σ') : σ = σ' := by
  obtain ⟨_, hn, hn'⟩ := (haff.eventually_unitSlope_eq.and haff'.eventually_unitSlope_eq).exists
  exact hn.symm.trans hn'

/-- Agreement with a finite affine ray persists from any later index, with the same slope. -/
theorem EqAffineFrom.mono {h : ℕ → WithTop ℝ} {q q' : ℕ} {σ : ℝ}
    (haff : EqAffineFrom h q σ) (hqq' : q ≤ q') : EqAffineFrom h q' σ := by
  obtain ⟨hfinite, hslope⟩ := eqAffineFrom_iff_finite_and_unitSlope_eq.mp haff
  exact eqAffineFrom_iff_finite_and_unitSlope_eq.mpr
    ⟨fun n hn => hfinite n (hqq'.trans hn), fun n hn => hslope n (hqq'.trans hn)⟩

/-- A sequence with order-connected finite domain has a finite affine tail exactly when
that domain is unbounded and its unit slopes are eventually constant. -/
theorem exists_eqAffineFrom_iff_not_bddAbove_and_eventuallyConst_unitSlope
    {h : ℕ → WithTop ℝ} (hh : Set.OrdConnected {n | h n ≠ ⊤}) :
    (∃ q σ, EqAffineFrom h q σ) ↔
      (¬ BddAbove {n | h n ≠ ⊤}) ∧ Filter.EventuallyConst (unitSlope h) Filter.atTop := by
  constructor
  · rintro ⟨q, σ, hray⟩
    have hfinite := (eqAffineFrom_iff_finite_and_unitSlope_eq.mp hray).1
    have hunbounded : ¬ BddAbove {n | h n ≠ ⊤} := by
      refine not_bddAbove_iff.mpr fun n => ?_
      exact ⟨max q (n + 1), hfinite _ (le_max_left ..), n.lt_succ_self.trans_le (le_max_right ..)⟩
    have hconst : Filter.EventuallyConst (unitSlope h) Filter.atTop :=
      Filter.eventuallyConst_iff_exists_eventuallyEq.mpr ⟨σ, hray.eventually_unitSlope_eq⟩
    exact ⟨hunbounded, hconst⟩
  · rintro ⟨hunbounded, hconst⟩
    obtain ⟨i, hi⟩ := Filter.eventuallyConst_atTop.mp hconst
    obtain ⟨q, hq, hiq⟩ := not_bddAbove_iff.mp hunbounded i
    have hfinite (n : ℕ) (hn : q ≤ n) : h n ≠ ⊤ := by
      obtain ⟨m, hm, hnm⟩ := not_bddAbove_iff.mp hunbounded n
      exact hh.out hq hm ⟨hn, hnm.le⟩
    have hslope (n : ℕ) (hn : q ≤ n) : unitSlope h n = unitSlope h i :=
      hi n (hiq.le.trans hn)
    exact ⟨q, unitSlope h i, eqAffineFrom_iff_finite_and_unitSlope_eq.mpr ⟨hfinite, hslope⟩⟩

end TauCeti
