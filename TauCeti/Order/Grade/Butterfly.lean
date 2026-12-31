/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Atoms
public import Mathlib.Order.Grade
public import Mathlib.Order.Interval.Finset.Defs

/-!
# The butterfly poset

The butterfly poset `TauCeti.ButterflyPoset` has a least element `⊥` and, for every `n ≥ 1`, two
incomparable elements of rank `n`, each of them below both elements of rank `n + 1`. Equivalently,
it is graded by `ℕ` and `x < y` exactly when the grade of `x` is smaller than that of `y`
(`TauCeti.ButterflyPoset.lt_iff_grade_lt`). The elements of rank `n + 1` are `elem n false` and
`elem n true`.

Every interval of length `n ≥ 1` has `2 ^ (n - 1)` maximal chains, one choice of two at each
intermediate rank, so the butterfly poset is a binomial poset, and its Möbius function is
`μ(s, t) = (-1) ^ (ρ(t) - ρ(s))`, so it is Eulerian. These facts are proved in
`TauCeti.Combinatorics.Enumerative.BinomialPoset.Butterfly`.

## Main definitions

* `TauCeti.ButterflyPoset`: the butterfly poset, with its order, its grading by `ℕ` and its locally
  finite order.

## Main results

* `TauCeti.ButterflyPoset.lt_iff_grade_lt`, `TauCeti.ButterflyPoset.le_iff_eq_or_grade_lt`: the
  order is determined by the grading.
* `TauCeti.ButterflyPoset.covBy_iff_grade_eq_add_one`: `y` covers `x` exactly when its grade is one
  more.
* `TauCeti.ButterflyPoset.grade_eq_add_one_iff`: the elements of rank `n + 1` are `elem n false` and
  `elem n true`.

## References

* R. Ehrenborg and M. A. Readdy, *Classification of the factorial functions of Eulerian binomial
  and Sheffer posets*, J. Combin. Theory Ser. A 114 (2007), 339–359, §2.
* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.16.
-/

public section

namespace TauCeti

/-- The butterfly poset: a least element `⊥` and, for every `n : ℕ`, the two elements
`elem n false` and `elem n true` of rank `n + 1`. Use `⊥` for the constructor `bot`. -/
inductive ButterflyPoset : Type
  /-- The least element, written `⊥`. -/
  | bot : ButterflyPoset
  /-- One of the two elements of rank `n + 1`, indexed by a boolean. -/
  | elem (n : ℕ) (b : Bool) : ButterflyPoset
  deriving DecidableEq

namespace ButterflyPoset

instance : Bot ButterflyPoset := ⟨bot⟩

instance : Inhabited ButterflyPoset := ⟨⊥⟩

/-- Case analysis on an element of the butterfly poset, with `⊥` in place of the constructor
`bot`. -/
@[elab_as_elim, cases_eliminator]
protected theorem cases {motive : ButterflyPoset → Prop} (bot : motive ⊥)
    (elem : ∀ n b, motive (elem n b)) (x : ButterflyPoset) : motive x :=
  match x with
  | .bot => bot
  | .elem n b => elem n b

@[simp] theorem elem_ne_bot (n : ℕ) (b : Bool) : elem n b ≠ ⊥ := nofun

@[simp] theorem bot_ne_elem (n : ℕ) (b : Bool) : ⊥ ≠ elem n b := nofun

/-! ### The order -/

/-- `⊥` is below everything, and `elem m a ≤ elem n b` when `m < n` or the two are equal. -/
instance : LE ButterflyPoset where
  le
    | .bot, _ => True
    | .elem _ _, .bot => False
    | .elem m a, .elem n b => m < n ∨ (m = n ∧ a = b)

@[simp]
theorem elem_le_elem {m n : ℕ} {a b : Bool} : elem m a ≤ elem n b ↔ m < n ∨ (m = n ∧ a = b) :=
  Iff.rfl

theorem not_elem_le_bot (n : ℕ) (b : Bool) : ¬elem n b ≤ ⊥ := id

instance : PartialOrder ButterflyPoset where
  le_refl
    | .bot => trivial
    | .elem _ _ => elem_le_elem.2 (.inr ⟨rfl, rfl⟩)
  le_trans x y z hxy hyz := by
    cases x with
    | bot => trivial
    | elem m a =>
      cases y with
      | bot => exact absurd hxy (not_elem_le_bot m a)
      | elem n b =>
        cases z with
        | bot => exact absurd hyz (not_elem_le_bot n b)
        | elem k c => grind [elem_le_elem]
  le_antisymm x y hxy hyx := by
    cases x with
    | bot =>
      cases y with
      | bot => rfl
      | elem n b => exact absurd hyx (not_elem_le_bot n b)
    | elem m a =>
      cases y with
      | bot => exact absurd hxy (not_elem_le_bot m a)
      | elem n b => grind [elem_le_elem]

instance : OrderBot ButterflyPoset where
  bot_le _ := trivial

instance : DecidableLE ButterflyPoset
  | .bot, _ => .isTrue bot_le
  | .elem _ _, .bot => .isFalse id
  | .elem _ _, .elem _ _ => decidable_of_iff _ elem_le_elem.symm

instance : DecidableLT ButterflyPoset := decidableLTOfDecidableLE

@[simp]
theorem bot_lt_elem (n : ℕ) (b : Bool) : ⊥ < elem n b := bot_lt_iff_ne_bot.2 (elem_ne_bot n b)

@[simp]
theorem elem_lt_elem {m n : ℕ} {a b : Bool} : elem m a < elem n b ↔ m < n := by
  rw [lt_iff_le_not_ge, elem_le_elem, elem_le_elem]
  grind

/-! ### The grading -/

/-- The butterfly poset is graded by rank: `⊥` has grade `0` and `elem n b` has grade `n + 1`. -/
instance : GradeMinOrder ℕ ButterflyPoset where
  grade
    | .bot => 0
    | .elem n _ => n + 1
  grade_strictMono x y h := by
    cases x <;> cases y <;> simp_all
  covBy_grade x y h := by
    rw [Nat.covBy_iff_add_one_eq]
    have hlt := h.lt
    cases x with
    | bot =>
      cases y with
      | bot => exact (lt_irrefl _ hlt).elim
      | elem n b =>
        obtain _ | n := n
        · rfl
        · exact (h.2 (bot_lt_elem 0 b) (elem_lt_elem.2 n.succ_pos)).elim
    | elem m a =>
      cases y with
      | bot => exact (not_elem_le_bot m a hlt.le).elim
      | elem n b =>
        have hmn := elem_lt_elem.1 hlt
        by_contra hne
        -- Beta-reduce the grades, which are given by the `grade` field defined above.
        dsimp only at hne
        exact h.2 (c := elem (m + 1) a) (elem_lt_elem.2 m.lt_succ_self) (elem_lt_elem.2 (by omega))
  isMin_grade x h := by
    rw [isMin_iff_eq_bot.1 h]
    exact isMin_bot

@[simp]
theorem grade_elem (n : ℕ) (b : Bool) : grade ℕ (elem n b) = n + 1 := (rfl)

/-- In the butterfly poset `x < y` exactly when the grade of `x` is smaller than that of `y`. -/
theorem lt_iff_grade_lt {x y : ButterflyPoset} : x < y ↔ grade ℕ x < grade ℕ y := by
  cases x <;> cases y <;> simp

/-- In the butterfly poset `x ≤ y` exactly when `x = y` or the grade of `x` is smaller than that of
`y`. -/
theorem le_iff_eq_or_grade_lt {x y : ButterflyPoset} : x ≤ y ↔ x = y ∨ grade ℕ x < grade ℕ y := by
  rw [le_iff_eq_or_lt, lt_iff_grade_lt]

/-- In the butterfly poset `y` covers `x` exactly when the grade of `y` is one more than that of
`x`. -/
theorem covBy_iff_grade_eq_add_one {x y : ButterflyPoset} : x ⋖ y ↔ grade ℕ y = grade ℕ x + 1 := by
  rw [covBy_iff_lt_covBy_grade (𝕆 := ℕ), lt_iff_grade_lt, Nat.covBy_iff_add_one_eq]
  grind

@[simp]
theorem isAtom_elem {n : ℕ} {b : Bool} : IsAtom (elem n b) ↔ n = 0 := by
  rw [← bot_covBy_iff, covBy_iff_grade_eq_add_one, grade_elem, grade_bot, Nat.add_right_cancel_iff,
    Nat.bot_eq_zero]

@[simp]
theorem elem_covBy_elem {m n : ℕ} {a b : Bool} : elem m a ⋖ elem n b ↔ n = m + 1 := by
  rw [covBy_iff_grade_eq_add_one, grade_elem, grade_elem, Nat.add_right_cancel_iff]

/-- The elements of rank `n + 1` of the butterfly poset are `elem n false` and `elem n true`. -/
theorem grade_eq_add_one_iff {x : ButterflyPoset} {n : ℕ} :
    grade ℕ x = n + 1 ↔ ∃ b, x = elem n b := by
  cases x with
  | bot => simp [grade_bot]
  | elem m a => simp [eq_comm]

/-! ### The locally finite order -/

/-- The interval `[x, y]` is cut out of the finite set of elements of grade at most that of
`y`. -/
instance : LocallyFiniteOrder ButterflyPoset :=
  LocallyFiniteOrder.ofIcc ButterflyPoset
    (fun x y ↦ {z ∈ insert ⊥ ((Finset.range (grade ℕ y) ×ˢ Finset.univ).image
      fun p : ℕ × Bool ↦ elem p.1 p.2) | x ≤ z ∧ z ≤ y})
    fun x y z ↦ by
      rw [Finset.mem_filter, and_iff_right_iff_imp]
      rintro ⟨-, hzy⟩
      have := grade_mono (𝕆 := ℕ) hzy
      cases z with
      | bot => exact Finset.mem_insert_self _ _
      | elem n b =>
        rw [grade_elem] at this
        simpa using this

end ButterflyPoset

end TauCeti
