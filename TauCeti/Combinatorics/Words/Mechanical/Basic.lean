/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.NumberTheory.Real.Irrational
import TauCeti.NumberTheory.Real.Irrational

/-!
# Lower and upper mechanical words

The *lower* and the *upper mechanical word* of slope `α` and intercept `ρ` are the infinite words
`n ↦ ⌊(n + 1) α + ρ⌋ - ⌊n α + ρ⌋` and `n ↦ ⌈(n + 1) α + ρ⌉ - ⌈n α + ρ⌉`. They discretise the line
`y = α x + ρ` from below and from above. Their letters are the integers `⌊α⌋` and `⌊α⌋ + 1`, so
`0` and `1` for `0 ≤ α < 1`. For irrational `0 < α < 1` they are the Sturmian words.

This file develops their elementary properties, for every real slope.

## Main definitions

* `TauCeti.lowerMechanical α ρ`, `TauCeti.upperMechanical α ρ`: the two words, as functions
  `ℕ → ℤ`.

## Main statements

* `TauCeti.lowerMechanical_eq_or`, `TauCeti.upperMechanical_eq_or`: the letters are `⌊α⌋` and
  `⌊α⌋ + 1`.
* `TauCeti.sum_range_lowerMechanical`, `TauCeti.sum_range_upperMechanical`: the sum of the factor
  of length `n` at position `i` telescopes.
* `TauCeti.lowerMechanical_add`, `TauCeti.upperMechanical_add`: shifting the word by `i` letters
  adds `i α` to the intercept.
* `TauCeti.lowerMechanical_add_intCast`, `TauCeti.upperMechanical_add_intCast`: the words depend
  on the intercept modulo `1` only.
* `TauCeti.MechanicalWord.periodic_ratCast`: the reduced denominator of a rational slope is a
  period of both words.
* `TauCeti.upperMechanical_eq_neg_lowerMechanical`: the upper word of slope `α` and intercept `ρ`
  is the negative of the lower word of slope `-α` and intercept `-ρ`.
* `TauCeti.lowerMechanical_eq_upperMechanical_iff`: the two words agree at `n` exactly when
  `n α + ρ` and `(n + 1) α + ρ` are both integers or both not integers.
* `Irrational.lowerMechanical_eq_upperMechanical`: for irrational `α`, if `m α + ρ` is an integer,
  the two words agree except possibly at `m - 1` and `m`.
* `TauCeti.lowerMechanical_eq_one_iff`, `TauCeti.upperMechanical_eq_one_iff`: for `0 ≤ α ≤ 1` the
  words are the codings of the orbit of `ρ` under the rotation by `α` of the circle, for the
  partitions `[0, 1 - α)`, `[1 - α, 1)` and `(0, 1 - α]`, `(1 - α, 1]`.

## References

* P. Alessandri and V. Berthé, *Three distance theorems and combinatorics on words*,
  Enseign. Math. 44 (1998), 103–132, §2.
* M. Lothaire, *Algebraic Combinatorics on Words*, Cambridge University Press, 2002, Chapter 2.
-/

public section

open Finset Set

namespace TauCeti

/-- The **lower mechanical word** of slope `α` and intercept `ρ`, with letters
`⌊(n + 1) α + ρ⌋ - ⌊n α + ρ⌋`. -/
noncomputable def lowerMechanical (α ρ : ℝ) (n : ℕ) : ℤ :=
  ⌊((n : ℝ) + 1) * α + ρ⌋ - ⌊(n : ℝ) * α + ρ⌋

/-- The **upper mechanical word** of slope `α` and intercept `ρ`, with letters
`⌈(n + 1) α + ρ⌉ - ⌈n α + ρ⌉`. -/
noncomputable def upperMechanical (α ρ : ℝ) (n : ℕ) : ℤ :=
  ⌈((n : ℝ) + 1) * α + ρ⌉ - ⌈(n : ℝ) * α + ρ⌉

theorem lowerMechanical_def (α ρ : ℝ) (n : ℕ) :
    lowerMechanical α ρ n = ⌊((n : ℝ) + 1) * α + ρ⌋ - ⌊(n : ℝ) * α + ρ⌋ :=
  (rfl)

theorem upperMechanical_def (α ρ : ℝ) (n : ℕ) :
    upperMechanical α ρ n = ⌈((n : ℝ) + 1) * α + ρ⌉ - ⌈(n : ℝ) * α + ρ⌉ :=
  (rfl)

/-- The upper word is the negative of the lower word of opposite slope and intercept. -/
theorem upperMechanical_eq_neg_lowerMechanical (α ρ : ℝ) :
    upperMechanical α ρ = -lowerMechanical (-α) (-ρ) := by
  ext n
  have h (x : ℝ) : x * -α + -ρ = -(x * α + ρ) := by ring
  rw [Pi.neg_apply, upperMechanical_def, lowerMechanical_def, h, h, Int.floor_neg, Int.floor_neg]
  ring

/-! ### Letters and sums of factors -/

/-- The letters of the lower mechanical word are `⌊α⌋` and `⌊α⌋ + 1`. -/
theorem lowerMechanical_eq_or (α ρ : ℝ) (n : ℕ) :
    lowerMechanical α ρ n = ⌊α⌋ ∨ lowerMechanical α ρ n = ⌊α⌋ + 1 := by
  have h : ((n : ℝ) + 1) * α + ρ = α + (n * α + ρ) := by ring
  rw [lowerMechanical_def, h]
  rcases Int.floor_add_eq_or α (n * α + ρ) with h | h <;> rw [h] <;> omega

/-- The letters of the upper mechanical word are `⌊α⌋` and `⌊α⌋ + 1`. -/
theorem upperMechanical_eq_or (α ρ : ℝ) (n : ℕ) :
    upperMechanical α ρ n = ⌊α⌋ ∨ upperMechanical α ρ n = ⌊α⌋ + 1 := by
  have h₁ : ⌈(n : ℝ) * α + ρ + ⌊α⌋⌉ ≤ ⌈((n : ℝ) + 1) * α + ρ⌉ :=
    Int.ceil_mono (by linarith [Int.floor_le α])
  have h₂ : ⌈((n : ℝ) + 1) * α + ρ⌉ ≤ ⌈(n : ℝ) * α + ρ + (⌊α⌋ + 1 : ℤ)⌉ :=
    Int.ceil_mono (by push_cast; linarith [Int.lt_floor_add_one α])
  rw [Int.ceil_add_intCast] at h₁ h₂
  rw [upperMechanical_def]
  omega

/-- The sum of the factor of length `n` at position `i` of the lower mechanical word. -/
theorem sum_range_lowerMechanical (α ρ : ℝ) (i n : ℕ) :
    ∑ k ∈ range n, lowerMechanical α ρ (i + k) =
      ⌊((i + n : ℕ) : ℝ) * α + ρ⌋ - ⌊(i : ℝ) * α + ρ⌋ := by
  simpa [lowerMechanical_def, add_assoc] using
    sum_range_sub (fun k : ℕ ↦ ⌊((i + k : ℕ) : ℝ) * α + ρ⌋) n

/-- The sum of the factor of length `n` at position `i` of the upper mechanical word. -/
theorem sum_range_upperMechanical (α ρ : ℝ) (i n : ℕ) :
    ∑ k ∈ range n, upperMechanical α ρ (i + k) =
      ⌈((i + n : ℕ) : ℝ) * α + ρ⌉ - ⌈(i : ℝ) * α + ρ⌉ := by
  simpa [upperMechanical_def, add_assoc] using
    sum_range_sub (fun k : ℕ ↦ ⌈((i + k : ℕ) : ℝ) * α + ρ⌉) n

/-! ### Shift and intercept -/

/-- The lower mechanical word from position `i` on is the lower mechanical word with intercept
`ρ + i α`. -/
theorem lowerMechanical_add (α ρ : ℝ) (i k : ℕ) :
    lowerMechanical α ρ (i + k) = lowerMechanical α (ρ + i * α) k := by
  simp only [lowerMechanical_def, Nat.cast_add]
  ring_nf

/-- The upper mechanical word from position `i` on is the upper mechanical word with intercept
`ρ + i α`. -/
theorem upperMechanical_add (α ρ : ℝ) (i k : ℕ) :
    upperMechanical α ρ (i + k) = upperMechanical α (ρ + i * α) k := by
  simp only [upperMechanical_def, Nat.cast_add]
  ring_nf

/-- Adding an integer to the intercept does not change the lower mechanical word. -/
@[simp]
theorem lowerMechanical_add_intCast (α ρ : ℝ) (z : ℤ) :
    lowerMechanical α (ρ + z) = lowerMechanical α ρ := by
  ext n
  simp [lowerMechanical_def, ← add_assoc]

/-- Adding an integer to the intercept does not change the upper mechanical word. -/
@[simp]
theorem upperMechanical_add_intCast (α ρ : ℝ) (z : ℤ) :
    upperMechanical α (ρ + z) = upperMechanical α ρ := by
  ext n
  simp [upperMechanical_def, ← add_assoc]

/-- The reduced denominator of a rational slope is a period of either mechanical word,
for every intercept. -/
theorem MechanicalWord.periodic_ratCast {r : ℚ} {ρ : ℝ} {u : ℕ → ℤ}
    (hu : u = lowerMechanical r ρ ∨ u = upperMechanical r ρ) :
    Function.Periodic u r.den := by
  have hr : (r.den : ℝ) * r = r.num := by exact_mod_cast r.den_mul_eq_num
  intro i
  rw [add_comm]
  rcases hu with rfl | rfl
  · rw [lowerMechanical_add, hr, lowerMechanical_add_intCast]
  · rw [upperMechanical_add, hr, upperMechanical_add_intCast]

/-- The lower mechanical word depends on the fractional part of the intercept only. -/
@[simp]
theorem lowerMechanical_fract (α ρ : ℝ) :
    lowerMechanical α (Int.fract ρ) = lowerMechanical α ρ := by
  rw [← lowerMechanical_add_intCast α (Int.fract ρ) ⌊ρ⌋, Int.fract_add_floor]

/-- The upper mechanical word depends on the fractional part of the intercept only. -/
@[simp]
theorem upperMechanical_fract (α ρ : ℝ) :
    upperMechanical α (Int.fract ρ) = upperMechanical α ρ := by
  rw [← upperMechanical_add_intCast α (Int.fract ρ) ⌊ρ⌋, Int.fract_add_floor]

/-! ### Comparison of the two words -/

/-- The mechanical words of integer slope are constant. -/
@[simp]
theorem lowerMechanical_intCast (m : ℤ) (ρ : ℝ) (n : ℕ) : lowerMechanical m ρ n = m := by
  have h : ((n : ℝ) + 1) * m + ρ = n * m + ρ + m := by ring
  rw [lowerMechanical_def, h, Int.floor_add_intCast, add_sub_cancel_left]

/-- The mechanical words of integer slope are constant. -/
@[simp]
theorem upperMechanical_intCast (m : ℤ) (ρ : ℝ) (n : ℕ) : upperMechanical m ρ n = m := by
  have h : ((n : ℝ) + 1) * m + ρ = n * m + ρ + m := by ring
  rw [upperMechanical_def, h, Int.ceil_add_intCast, add_sub_cancel_left]

/-- The lower and the upper mechanical word agree at `n` exactly when `n α + ρ` and
`(n + 1) α + ρ` are both integers or both not integers. -/
theorem lowerMechanical_eq_upperMechanical_iff {α ρ : ℝ} {n : ℕ} :
    lowerMechanical α ρ n = upperMechanical α ρ n ↔
      ((n : ℝ) * α + ρ ∈ Set.range ((↑) : ℤ → ℝ) ↔
        ((n : ℝ) + 1) * α + ρ ∈ Set.range ((↑) : ℤ → ℝ)) := by
  have h (x : ℝ) : ⌈x⌉ = ⌊x⌋ ∧ x ∈ Set.range ((↑) : ℤ → ℝ) ∨
      ⌈x⌉ = ⌊x⌋ + 1 ∧ x ∉ Set.range ((↑) : ℤ → ℝ) := by
    by_cases hx : x ∈ Set.range ((↑) : ℤ → ℝ)
    · obtain ⟨z, rfl⟩ := hx
      simp
    · exact .inr ⟨(Int.ceil_eq_floor_add_one_iff_notMem x).2 hx, hx⟩
  rw [lowerMechanical_def, upperMechanical_def]
  rcases h (n * α + ρ) with ⟨h₁, h₁'⟩ | ⟨h₁, h₁'⟩ <;>
    rcases h ((n + 1) * α + ρ) with ⟨h₂, h₂'⟩ | ⟨h₂, h₂'⟩ <;>
    simp only [h₁, h₁', h₂, h₂'] <;> grind

/-- For irrational `α`, if `m α + ρ` is an integer, then the lower and the upper mechanical word
agree at every position other than `m - 1` and `m`. -/
theorem _root_.Irrational.lowerMechanical_eq_upperMechanical {α ρ : ℝ} (hα : Irrational α)
    {m n : ℕ} (hm : (m : ℝ) * α + ρ ∈ Set.range ((↑) : ℤ → ℝ)) (hn : n ≠ m) (hn' : n + 1 ≠ m) :
    lowerMechanical α ρ n = upperMechanical α ρ n := by
  have key {j : ℕ} (hj : j ≠ m) : (j : ℝ) * α + ρ ∉ Set.range ((↑) : ℤ → ℝ) := by
    rintro ⟨y, hy⟩
    obtain ⟨z, hz⟩ := hm
    have h := (hα.intCast_add_mul_eq_zero_iff (a := y - z) (b := m - j)).1 (by
      push_cast; linear_combination hy - hz)
    omega
  have h := key hn'
  push_cast at h
  exact lowerMechanical_eq_upperMechanical_iff.2 (iff_of_false (key hn) h)

/-! ### Rotation coding -/

/-- For `α ≤ 1`, the lower mechanical word has the letter `1` exactly where the orbit of `ρ` under
the rotation by `α` visits the arc `[1 - α, 1)`. -/
theorem lowerMechanical_eq_one_iff {α : ℝ} (hα : α ≤ 1) (ρ : ℝ) (n : ℕ) :
    lowerMechanical α ρ n = 1 ↔ Int.fract (n * α + ρ) ∈ Set.Ico (1 - α) 1 := by
  have h : ((n : ℝ) + 1) * α + ρ = n * α + ρ + α := by ring
  rw [lowerMechanical_def, h, sub_eq_iff_eq_add', Int.floor_eq_iff, Set.mem_Ico,
    ← Int.self_sub_floor]
  push_cast
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;>
    linarith [Int.lt_floor_add_one ((n : ℝ) * α + ρ)]

/-- For `α ≤ 1`, the upper mechanical word has the letter `1` exactly where the orbit of `ρ` under
the rotation by `α` visits the arc `(1 - α, 1]`. The point `1 - Int.fract (-x)` is the
representative of `x` modulo `1` in `(0, 1]`. -/
theorem upperMechanical_eq_one_iff {α : ℝ} (hα : α ≤ 1) (ρ : ℝ) (n : ℕ) :
    upperMechanical α ρ n = 1 ↔ 1 - Int.fract (-(n * α + ρ)) ∈ Set.Ioc (1 - α) 1 := by
  have h : ((n : ℝ) + 1) * α + ρ = n * α + ρ + α := by ring
  rw [upperMechanical_def, h, sub_eq_iff_eq_add', Int.ceil_eq_iff, Set.mem_Ioc,
    ← Int.self_sub_floor, Int.floor_neg]
  push_cast
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;>
    linarith [Int.le_ceil ((n : ℝ) * α + ρ)]

end TauCeti
