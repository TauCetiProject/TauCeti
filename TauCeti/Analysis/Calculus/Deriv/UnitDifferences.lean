/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Derivative bounds and monotonicity for unit-step differences

The mean value theorem transfers membership in a set and monotonicity of a real derivative
to the successive differences along a finite unit-spaced progression. Continuity is needed
on the closed interval, but the derivative is only prescribed in its interior. These lemmas
allow discrete estimates to be applied to phases specified by derivative conditions.
-/

public section

open Set

/-- A unit-step difference along a finite progression is a value of the derivative
inside that step. -/
theorem ContinuousOn.exists_hasDerivAt_eq_unit_sub {f D : ℝ → ℝ} {x : ℝ} {N i : ℕ}
    (hf : ContinuousOn f (Icc x (x + N)))
    (hD : ∀ t ∈ Ioo x (x + N), HasDerivAt f (D t) t) (hi : i < N) :
    ∃ c ∈ Ioo (x + i) (x + (i + 1 : ℕ)), D c = f (x + (i + 1 : ℕ)) - f (x + i) := by
  have hir : (i + 1 : ℝ) ≤ N := by exact_mod_cast hi
  have hcc : Icc (x + i) (x + (i + 1 : ℕ)) ⊆ Icc x (x + N) := by
    intro t ht
    simp only [mem_Icc, Nat.cast_add, Nat.cast_one] at *
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i]
  have hoo : Ioo (x + i) (x + (i + 1 : ℕ)) ⊆ Ioo x (x + N) := by
    intro t ht
    simp only [mem_Ioo, Nat.cast_add, Nat.cast_one] at *
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i]
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope f D
    (by push_cast; linarith : x + (i : ℝ) < x + (i + 1 : ℕ))
    (hf.mono hcc) (fun t ht ↦ hD t (hoo ht))
  exact ⟨c, hc, by simpa using he⟩

/-- If all interior derivative values lie in `s`, so do the unit-step differences. -/
theorem ContinuousOn.unit_sub_mem_of_hasDerivAt {f D : ℝ → ℝ} {x : ℝ} {N i : ℕ} {s : Set ℝ}
    (hf : ContinuousOn f (Icc x (x + N)))
    (hD : ∀ t ∈ Ioo x (x + N), HasDerivAt f (D t) t)
    (hb : MapsTo D (Ioo x (x + N)) s) (hi : i < N) :
    f (x + (i + 1 : ℕ)) - f (x + i) ∈ s := by
  obtain ⟨c, hc, he⟩ := hf.exists_hasDerivAt_eq_unit_sub hD hi
  rw [← he]
  have hir : (i + 1 : ℝ) ≤ N := by exact_mod_cast hi
  apply hb
  simp only [mem_Ioo, Nat.cast_add, Nat.cast_one] at hc ⊢
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i]

/-- A monotone interior derivative gives monotone unit-step differences on the progression. -/
theorem MonotoneOn.unit_sub_of_hasDerivAt {f D : ℝ → ℝ} {x : ℝ} {N : ℕ}
    (hm : MonotoneOn D (Ioo x (x + N))) (hf : ContinuousOn f (Icc x (x + N)))
    (hD : ∀ t ∈ Ioo x (x + N), HasDerivAt f (D t) t) :
    MonotoneOn (fun i : ℕ ↦ f (x + (i + 1 : ℕ)) - f (x + i)) (Iio N) := by
  intro i hi j hj hij
  rcases eq_or_lt_of_le hij with rfl | hij
  · exact le_rfl
  obtain ⟨c, hc, he⟩ := hf.exists_hasDerivAt_eq_unit_sub hD hi
  obtain ⟨d, hd, hd'⟩ := hf.exists_hasDerivAt_eq_unit_sub hD hj
  have hjr : (j + 1 : ℝ) ≤ N := by exact_mod_cast hj
  have hijr : (i + 1 : ℝ) ≤ j := by exact_mod_cast hij
  dsimp only
  rw [← he, ← hd']
  apply hm
  all_goals
    simp only [mem_Ioo, Nat.cast_add, Nat.cast_one] at hc hd ⊢
    first | constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i,
      Nat.cast_nonneg (α := ℝ) j] | linarith

/-- An antitone interior derivative gives antitone unit-step differences on the progression. -/
theorem AntitoneOn.unit_sub_of_hasDerivAt {f D : ℝ → ℝ} {x : ℝ} {N : ℕ}
    (hm : AntitoneOn D (Ioo x (x + N))) (hf : ContinuousOn f (Icc x (x + N)))
    (hD : ∀ t ∈ Ioo x (x + N), HasDerivAt f (D t) t) :
    AntitoneOn (fun i : ℕ ↦ f (x + (i + 1 : ℕ)) - f (x + i)) (Iio N) := by
  have h := hm.neg.unit_sub_of_hasDerivAt hf.neg (fun t ht ↦ (hD t ht).neg)
  simpa only [Pi.neg_apply, neg_sub_neg, neg_sub] using h.neg
