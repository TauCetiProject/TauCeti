/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Ordinal.Family
public import TauCeti.Computability.SingleOracle.Code
public import TauCeti.Computability.TuringDegree
import Mathlib.Data.Nat.Prime.Basic

/-!
# Kleene's ordinal notations

Fix an oracle `Y ⊆ ℕ` and write `φ_e` for the program numbered `e`, run against `Y`. Kleene's
system names ordinals by positive natural numbers: `1` names zero, `2 ^ a` names the successor of
the ordinal named by `a`, and `3 * 5 ^ e` names the supremum of the ordinals named by
`φ_e 0, φ_e 1, …`, when these values are defined and increase in the relation `<*`.

The relation `<*` is the transitive closure of three generators, `1 <* x` for `x ≥ 2`,
`x <* 2 ^ x` for `x ≥ 1`, and `m <* 3 * 5 ^ e` for each positive value `m` of `φ_e`. It is defined
on all numbers, before any of them is known to be a notation. The generators mention only positive
numbers: otherwise `0 <* 2 ^ 0 = 1` and `1 <* 0` would give `1 <* 1`.

This file defines the system, computes the predecessors of each kind of code, and proves that the
`<*`-predecessors of a notation are notations.

## Main definitions

* `TauCeti.OrdinalNotation.StarGen`, `TauCeti.OrdinalNotation.StarLT`: the generators of `<*`, and
  `<*` itself.
* `TauCeti.OrdinalNotation.Denotes`: the number `a` denotes the ordinal `α`.
* `TauCeti.OrdinalNotation.KleeneO`: Kleene's `O` relative to `Y`, the numbers that denote an
  ordinal.
* `TauCeti.OrdinalNotation.LtO`: the relation `<_O`, which is `<*` below a notation.

## Main results

* `TauCeti.OrdinalNotation.not_starLT_one`, `TauCeti.OrdinalNotation.starLT_two_pow_iff`,
  `TauCeti.OrdinalNotation.starLT_three_mul_five_pow_iff`: the `<*`-predecessors of `1`, of
  `2 ^ a` and of `3 * 5 ^ e`.
* `TauCeti.OrdinalNotation.denotes_one_iff`, `TauCeti.OrdinalNotation.denotes_two_pow_iff`,
  `TauCeti.OrdinalNotation.denotes_three_mul_five_pow_iff`: what each kind of code denotes.
* `TauCeti.OrdinalNotation.kleeneO_two_pow_iff`,
  `TauCeti.OrdinalNotation.kleeneO_three_mul_five_pow_iff`: when a successor or limit code is a
  notation.
* `TauCeti.OrdinalNotation.KleeneO.of_starLT`: the `<*`-predecessors of a notation are notations.

## References

* G. E. Sacks, *Higher Recursion Theory*, Perspectives in Mathematical Logic, Springer, 1990,
  Section I.2.
* E. P. Astor, D. D. Dzhafarov, A. Montalbán, R. Solomon and L. B. Westrick, *The determined
  property of Baire in reverse math*, Section 2.3, for the relation `<*` given by its generators.
-/

public section

open Denumerable TauCeti.Oracle.Single

namespace TauCeti.OrdinalNotation

variable {Y : Set ℕ} {a b c e : ℕ} {α : Ordinal.{0}}

private theorem three_mul_five_pow_ne_two_pow (e a : ℕ) : 3 * 5 ^ e ≠ 2 ^ a := fun h => by
  have h3 : 3 ∣ 2 ^ a := h ▸ dvd_mul_right 3 _
  exact absurd (Nat.prime_three.dvd_of_dvd_pow h3) (by decide)

/-! ### The relation `<*` -/

/-- The generators of the relation `<*` relative to the oracle `Y`: `1 <* x` for `x ≥ 2`,
`x <* 2 ^ x` for `x ≥ 1`, and `m <* 3 * 5 ^ e` for every positive value `m` of the program
numbered `e`. -/
inductive StarGen (Y : Set ℕ) : ℕ → ℕ → Prop
  /-- `1 <* x` for `x ≥ 2`. -/
  | one {x : ℕ} : 2 ≤ x → StarGen Y 1 x
  /-- `x <* 2 ^ x` for `x ≥ 1`. -/
  | two_pow {x : ℕ} : 1 ≤ x → StarGen Y x (2 ^ x)
  /-- `m <* 3 * 5 ^ e` for every positive value `m` of the program numbered `e`. -/
  | three_mul_five_pow {e n m : ℕ} :
      m ∈ Code.eval Y.oracle (ofNat Code e) n → 1 ≤ m → StarGen Y m (3 * 5 ^ e)

/-- The relation `<*` relative to the oracle `Y`: the transitive closure of its generators. -/
def StarLT (Y : Set ℕ) : ℕ → ℕ → Prop :=
  Relation.TransGen (StarGen Y)

/-- `<*` is the transitive closure of its generators. -/
theorem starLT_iff : StarLT Y b a ↔ Relation.TransGen (StarGen Y) b a :=
  Iff.rfl

/-- The left side of a generator of `<*` is positive. -/
theorem StarGen.one_le_left (h : StarGen Y b a) : 1 ≤ b := by
  cases h <;> first | exact le_rfl | assumption

/-- The right side of a generator of `<*` is at least `2`. -/
theorem StarGen.two_le_right (h : StarGen Y b a) : 2 ≤ a := by
  cases h with
  | one h => exact h
  | two_pow h => exact Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 h) 2
  | @three_mul_five_pow e => have := Nat.one_le_pow e 5 (by decide); omega

/-- A generator of `<*` is an instance of `<*`. -/
theorem StarGen.starLT (h : StarGen Y b a) : StarLT Y b a :=
  .single h

/-- `<*` is transitive. -/
protected theorem StarLT.trans (hcb : StarLT Y c b) (hba : StarLT Y b a) : StarLT Y c a :=
  Relation.TransGen.trans hcb hba

/-- The left side of `<*` is positive. -/
theorem StarLT.one_le_left (h : StarLT Y b a) : 1 ≤ b := by
  obtain ⟨_, h, -⟩ := Relation.TransGen.head'_iff.1 h
  exact h.one_le_left

/-- The right side of `<*` is at least `2`. -/
theorem StarLT.two_le_right (h : StarLT Y b a) : 2 ≤ a := by
  obtain ⟨_, -, h⟩ := Relation.TransGen.tail'_iff.1 h
  exact h.two_le_right

/-- Nothing lies `<*`-below the notation `1` for zero. -/
@[simp]
theorem not_starLT_one : ¬ StarLT Y b 1 := fun h => absurd h.two_le_right (by decide)

/-- The numbers `<*`-above `1` are those at least `2`. -/
@[simp]
theorem one_starLT_iff : StarLT Y 1 a ↔ 2 ≤ a :=
  ⟨StarLT.two_le_right, fun h => (StarGen.one h).starLT⟩

/-- A last step of `<*` ends in a generator. -/
theorem starLT_iff_exists_starGen : StarLT Y b a ↔ ∃ c, StarGen Y c a ∧ (b = c ∨ StarLT Y b c) := by
  rw [starLT_iff, Relation.TransGen.tail'_iff]
  simp only [Relation.reflTransGen_iff_eq_or_transGen, starLT_iff, eq_comm, and_comm]

/-- The generators ending in a successor code `2 ^ a` start at `1` and at `a`. -/
theorem starGen_two_pow_iff (ha : a ≠ 0) : StarGen Y b (2 ^ a) ↔ b = 1 ∨ b = a := by
  constructor
  · generalize hc : 2 ^ a = c
    rintro (_ | _ | _)
    · exact .inl rfl
    · exact .inr (Nat.pow_right_injective le_rfl hc).symm
    · exact absurd hc.symm (three_mul_five_pow_ne_two_pow _ _)
  · rintro (rfl | rfl)
    · exact .one (Nat.le_self_pow ha 2)
    · exact .two_pow (Nat.one_le_iff_ne_zero.2 ha)

/-- The generators ending in a limit code `3 * 5 ^ e` start at `1` and at the positive values of
the program numbered `e`. -/
theorem starGen_three_mul_five_pow_iff :
    StarGen Y b (3 * 5 ^ e) ↔
      b = 1 ∨ 1 ≤ b ∧ ∃ n, b ∈ Code.eval Y.oracle (ofNat Code e) n := by
  constructor
  · generalize hc : 3 * 5 ^ e = c
    rintro (_ | _ | ⟨hm, hpos⟩)
    · exact .inl rfl
    · exact absurd hc (three_mul_five_pow_ne_two_pow _ _)
    · obtain rfl := Nat.pow_right_injective (by decide) (Nat.mul_left_cancel three_pos hc)
      exact .inr ⟨hpos, _, hm⟩
  · rintro (rfl | ⟨hpos, n, hn⟩)
    · exact .one (by have := Nat.one_le_pow e 5 (by decide); omega)
    · exact .three_mul_five_pow hn hpos

/-- The `<*`-predecessors of a successor code `2 ^ a` are `a` and its `<*`-predecessors. -/
theorem starLT_two_pow_iff (ha : a ≠ 0) : StarLT Y b (2 ^ a) ↔ b = a ∨ StarLT Y b a := by
  rw [starLT_iff_exists_starGen]
  simp only [starGen_two_pow_iff ha, or_and_right, exists_or, exists_eq_left, not_starLT_one,
    or_false]
  refine or_iff_right_of_imp ?_
  rintro rfl
  rw [one_starLT_iff]
  omega

/-- The `<*`-predecessors of a limit code `3 * 5 ^ e` are `1`, the positive values of the program
numbered `e`, and the `<*`-predecessors of these values. -/
theorem starLT_three_mul_five_pow_iff :
    StarLT Y b (3 * 5 ^ e) ↔
      b = 1 ∨ ∃ n, ∃ m ∈ Code.eval Y.oracle (ofNat Code e) n, 1 ≤ m ∧ (b = m ∨ StarLT Y b m) := by
  rw [starLT_iff_exists_starGen]
  simp only [starGen_three_mul_five_pow_iff, or_and_right, exists_or, exists_eq_left,
    not_starLT_one, or_false]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨m, ⟨hpos, n, hn⟩, h⟩
    exact ⟨n, m, hn, hpos, h⟩
  · rintro ⟨n, m, hn, hpos, h⟩
    exact ⟨m, ⟨hpos, n, hn⟩, h⟩

/-! ### Notations -/

/-- `Denotes Y a α`: relative to the oracle `Y`, the number `a` denotes the ordinal `α`. A limit
code `3 * 5 ^ e` denotes the supremum of the ordinals denoted by the values of the program
numbered `e`, which must be total with `<*`-increasing values. -/
inductive Denotes (Y : Set ℕ) : ℕ → Ordinal.{0} → Prop
  /-- `1` denotes zero. -/
  | one : Denotes Y 1 0
  /-- If `a` denotes `α`, then `2 ^ a` denotes the successor of `α`. -/
  | two_pow {a : ℕ} {α : Ordinal.{0}} : Denotes Y a α → Denotes Y (2 ^ a) (Order.succ α)
  /-- If the program numbered `e` has the `<*`-increasing values `f 0, f 1, …` and `f n` denotes
  `α n`, then `3 * 5 ^ e` denotes the supremum of the `α n`. -/
  | three_mul_five_pow {e : ℕ} {f : ℕ → ℕ} {α : ℕ → Ordinal.{0}} :
      (∀ n, f n ∈ Code.eval Y.oracle (ofNat Code e) n) → (∀ n, Denotes Y (f n) (α n)) →
      (∀ n, StarLT Y (f n) (f (n + 1))) → Denotes Y (3 * 5 ^ e) (⨆ n, α n)

/-- Kleene's `O` relative to the oracle `Y`: the numbers that denote an ordinal. -/
def KleeneO (Y : Set ℕ) (a : ℕ) : Prop :=
  ∃ α, Denotes Y a α

/-- `LtO Y b a`, written `b <_O a`: `a` is a notation relative to `Y`, and `b <* a`. -/
def LtO (Y : Set ℕ) (b a : ℕ) : Prop :=
  KleeneO Y a ∧ StarLT Y b a

/-- A number is a notation when it denotes some ordinal. -/
theorem kleeneO_iff : KleeneO Y a ↔ ∃ α, Denotes Y a α :=
  Iff.rfl

/-- `b <_O a` when `a` is a notation and `b <* a`. -/
theorem ltO_iff : LtO Y b a ↔ KleeneO Y a ∧ StarLT Y b a :=
  Iff.rfl

/-- A number that denotes an ordinal is a notation. -/
theorem Denotes.kleeneO (h : Denotes Y a α) : KleeneO Y a :=
  ⟨α, h⟩

/-- A number that denotes an ordinal is positive. -/
theorem Denotes.one_le (h : Denotes Y a α) : 1 ≤ a := by
  cases h with
  | one => exact le_rfl
  | two_pow _ => exact Nat.one_le_two_pow
  | @three_mul_five_pow e => have := Nat.one_le_pow e 5 (by decide); omega

/-- Notations are positive. -/
theorem KleeneO.one_le (h : KleeneO Y a) : 1 ≤ a :=
  h.elim fun _ h => h.one_le

/-- `0` is not a notation. -/
@[simp]
theorem not_kleeneO_zero : ¬ KleeneO Y 0 := fun h => absurd h.one_le (by decide)

/-- `1` denotes zero and no other ordinal. -/
@[simp]
theorem denotes_one_iff : Denotes Y 1 α ↔ α = 0 := by
  constructor
  · generalize hc : 1 = c
    rintro (_ | h | _)
    · rfl
    · exact absurd hc (Nat.one_lt_two_pow (Nat.one_le_iff_ne_zero.1 h.one_le)).ne
    · exact absurd hc.symm (three_mul_five_pow_ne_two_pow _ 0)
  · rintro rfl
    exact .one

/-- A successor code `2 ^ a` denotes the successors of the ordinals denoted by `a`. -/
theorem denotes_two_pow_iff (ha : a ≠ 0) :
    Denotes Y (2 ^ a) α ↔ ∃ β, Denotes Y a β ∧ Order.succ β = α := by
  constructor
  · generalize hc : 2 ^ a = c
    rintro (_ | h | _)
    · exact absurd hc (Nat.one_lt_two_pow ha).ne'
    · obtain rfl := Nat.pow_right_injective le_rfl hc
      exact ⟨_, h, rfl⟩
    · exact absurd hc.symm (three_mul_five_pow_ne_two_pow _ _)
  · rintro ⟨β, h, rfl⟩
    exact .two_pow h

/-- A limit code `3 * 5 ^ e` denotes `α` when the program numbered `e` is total with
`<*`-increasing values, and `α` is the supremum of ordinals denoted by these values. -/
theorem denotes_three_mul_five_pow_iff :
    Denotes Y (3 * 5 ^ e) α ↔ ∃ (f : ℕ → ℕ) (β : ℕ → Ordinal.{0}),
      (∀ n, f n ∈ Code.eval Y.oracle (ofNat Code e) n) ∧ (∀ n, Denotes Y (f n) (β n)) ∧
      (∀ n, StarLT Y (f n) (f (n + 1))) ∧ ⨆ n, β n = α := by
  constructor
  · generalize hc : 3 * 5 ^ e = c
    rintro (_ | _ | ⟨hf, hd, hlt⟩)
    · exact absurd hc (three_mul_five_pow_ne_two_pow _ 0)
    · exact absurd hc (three_mul_five_pow_ne_two_pow _ _)
    · obtain rfl := Nat.pow_right_injective (by decide) (Nat.mul_left_cancel three_pos hc)
      exact ⟨_, _, hf, hd, hlt, rfl⟩
  · rintro ⟨f, β, hf, hd, hlt, rfl⟩
    exact .three_mul_five_pow hf hd hlt

/-- `1` is a notation. -/
@[simp]
theorem kleeneO_one : KleeneO Y 1 :=
  Denotes.one.kleeneO

/-- For `a ≠ 0`, the successor code `2 ^ a` is a notation exactly when `a` is. -/
@[simp]
theorem kleeneO_two_pow_iff (ha : a ≠ 0) : KleeneO Y (2 ^ a) ↔ KleeneO Y a := by
  simp [kleeneO_iff, denotes_two_pow_iff ha]

/-- A limit code `3 * 5 ^ e` is a notation exactly when the program numbered `e` is total and its
values are notations that increase in `<*`. -/
theorem kleeneO_three_mul_five_pow_iff :
    KleeneO Y (3 * 5 ^ e) ↔ ∃ f : ℕ → ℕ,
      (∀ n, f n ∈ Code.eval Y.oracle (ofNat Code e) n) ∧ (∀ n, KleeneO Y (f n)) ∧
      ∀ n, StarLT Y (f n) (f (n + 1)) := by
  constructor
  · rintro ⟨α, h⟩
    obtain ⟨f, β, hf, hd, hlt, -⟩ := denotes_three_mul_five_pow_iff.1 h
    exact ⟨f, hf, fun n => (hd n).kleeneO, hlt⟩
  · rintro ⟨f, hf, hO, hlt⟩
    choose β hd using hO
    exact (Denotes.three_mul_five_pow hf hd hlt).kleeneO

/-- If `a` is a notation, so is its successor code `2 ^ a`. -/
theorem KleeneO.two_pow (h : KleeneO Y a) : KleeneO Y (2 ^ a) :=
  (kleeneO_two_pow_iff (Nat.one_le_iff_ne_zero.1 h.one_le)).2 h

/-- The left side of a generator of `<*` ending in a notation is a notation. -/
theorem KleeneO.of_starGen (ha : KleeneO Y a) (h : StarGen Y b a) : KleeneO Y b := by
  cases h with
  | one _ => exact kleeneO_one
  | two_pow hb => exact (kleeneO_two_pow_iff (Nat.one_le_iff_ne_zero.1 hb)).1 ha
  | three_mul_five_pow hm _ =>
    obtain ⟨f, hf, hO, -⟩ := kleeneO_three_mul_five_pow_iff.1 ha
    exact Part.mem_unique hm (hf _) ▸ hO _

/-- **The `<*`-predecessors of a notation are notations.** -/
theorem KleeneO.of_starLT (ha : KleeneO Y a) (h : StarLT Y b a) : KleeneO Y b :=
  Relation.TransGen.closed' (P := KleeneO Y) (fun hg hk => hk.of_starGen hg) h ha

/-- The right side of `<_O` is a notation. -/
theorem LtO.kleeneO_right (h : LtO Y b a) : KleeneO Y a :=
  h.1

/-- The left side of `<_O` is a notation. -/
theorem LtO.kleeneO_left (h : LtO Y b a) : KleeneO Y b :=
  h.1.of_starLT h.2

/-- `<_O` is contained in `<*`. -/
theorem LtO.starLT (h : LtO Y b a) : StarLT Y b a :=
  h.2

/-- `<_O` is transitive. -/
protected theorem LtO.trans (hcb : LtO Y c b) (hba : LtO Y b a) : LtO Y c a :=
  ⟨hba.1, hcb.2.trans hba.2⟩

end TauCeti.OrdinalNotation
