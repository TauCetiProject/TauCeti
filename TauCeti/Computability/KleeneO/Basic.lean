/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Ordinal.Family
public import TauCeti.Computability.SingleOracle.Code
public import TauCeti.Computability.TuringDegree
import TauCeti.Computability.Primrec.Bitwise
import TauCeti.Computability.Primrec.List
import TauCeti.Computability.SingleOracle.Padding

/-!
# Kleene's ordinal notation system `O`

This file defines Kleene's system of ordinal notations `TauCeti.KleeneO Y` relative to an oracle
`Y : Set ℕ`, together with the transitive relation `TauCeti.KleeneO.StarLT Y` (`<*`) and the
initial-segment restriction `TauCeti.KleeneO.LtO Y` (`<_O`).

Notations use the positive coding convention:

* `1` denotes `0`;
* `2 ^ a` (for `a ≥ 1`) denotes `Order.succ α` when `a` denotes `α`;
* `3 * 5 ^ e` denotes `⨆ n, α n` when the oracle program numbered `e`, run against `Y.oracle`,
  is total, produces valid notations `f n` denoting `α n`, and satisfies `f n <* f (n + 1)` for
  all `n`.

The positivity guards on the generators `TauCeti.KleeneO.StarGen` prevent Lean's `0` from creating
a cycle `0 <* 2 ^ 0 = 1 <* 0`.

## Main definitions

* `TauCeti.KleeneO.powTwoLog`, `TauCeti.KleeneO.limCodeOf`: primitive recursive decoders for
  successor and limit code shapes.
* `TauCeti.KleeneO.StarGen`: the one-step generators of `<*` relative to `Y`.
* `TauCeti.KleeneO.StarLT`: the relation `<*` relative to `Y`, the transitive closure of
  `StarGen Y`.
* `TauCeti.KleeneO.Denotes`: inductive relation stating that a code denotes an ordinal relative to
  `Y`.
* `TauCeti.KleeneO`: Kleene's `O^Y`, the set of codes denoting some ordinal relative to `Y`.
* `TauCeti.KleeneO.LtO`: the ordering `<_O` relative to `Y`, restricting `StarLT Y` to valid upper
  bounds in `KleeneO Y`.
* `TauCeti.KleeneO.ordinalOf`: the ordinal denoted by a valid notation (and `0` outside
  `KleeneO Y`).

## Main results

* `TauCeti.KleeneO.starLT_iff`: unfolding characterization of `StarLT Y` as the transitive closure
  of `StarGen Y`.
* `TauCeti.KleeneO.not_starLT_one`, `TauCeti.KleeneO.starGen_two_pow_iff`,
  `TauCeti.KleeneO.starGen_three_mul_five_pow_iff`, `TauCeti.KleeneO.starLT_two_pow_iff`,
  `TauCeti.KleeneO.starLT_three_mul_five_pow_iff`: exact predecessor characterizations for each
  code shape.
* `TauCeti.KleeneO.two_pow_iff`, `TauCeti.KleeneO.three_mul_five_pow_iff`: membership
  characterizations for successor and limit codes in `O^Y`.
* `TauCeti.KleeneO.of_starLT`: `<*`-predecessors of valid notations are valid notations.
* `TauCeti.KleeneO.Denotes.unique`: every notation denotes at most one ordinal.
* `TauCeti.KleeneO.Denotes.lt_of_starLT`, `TauCeti.KleeneO.wellFounded_ltO`: `<_O` strictly
  decreases the denoted ordinal and is well-founded.
* `TauCeti.KleeneO.LtO.trichotomous`: `<_O` is linear below every valid notation.
* `TauCeti.KleeneO.Denotes.relIsoToType`, `TauCeti.KleeneO.Denotes.type_subrel_ltO`: the strict
  predecessors `{b | LtO Y b a}` of a notation for `α` have order type `α`.
* `TauCeti.KleeneO.LtO.two_pow_eq_or_ltO`: if `a <_O c`, then `2 ^ a = c` or `2 ^ a <_O c`.
* `TauCeti.KleeneO.Denotes.infinite_of_isSuccLimit`: every limit ordinal with a notation has
  infinitely many notations.

## References

* G. E. Sacks, *Higher Recursion Theory*, Springer, 1990, Chapter I, Section 2 (I.2.1–I.2.3).
* E. P. Astor, D. D. Dzhafarov, A. Montalbán, R. Solomon, and L. B. Westrick, *The determined
  property of Baire in reverse math*, arXiv:1809.03940v3, Section 2.3.
-/

public section

open Encodable Denumerable TauCeti.Oracle.Single

namespace TauCeti.KleeneO

/-! ### Code-shape arithmetic -/

/-- A limit code `3 * 5 ^ e` is never the zero notation `1`. -/
theorem three_mul_five_pow_ne_one (e : ℕ) : 3 * 5 ^ e ≠ 1 := by
  have := Nat.one_le_pow e 5 (by omega)
  omega

/-- A power of two `2 ^ x` is never a limit code `3 * 5 ^ e`. -/
theorem two_pow_ne_three_mul_five_pow (x e : ℕ) : 2 ^ x ≠ 3 * 5 ^ e := by
  cases x with
  | zero => exact (three_mul_five_pow_ne_one e).symm
  | succ x =>
    intro h
    have : 2 ^ (x + 1) % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (Nat.succ_ne_zero x))
    have : 5 ^ e % 2 = 1 := by simp [Nat.pow_mod]
    omega

/-- Limit codes `3 * 5 ^ e` determine the program index `e` uniquely. -/
theorem three_mul_five_pow_inj {e₁ e₂ : ℕ} : 3 * 5 ^ e₁ = 3 * 5 ^ e₂ ↔ e₁ = e₂ := by
  constructor
  · intro h
    exact Nat.pow_right_injective (by omega : 2 ≤ 5) (show 5 ^ e₁ = 5 ^ e₂ by omega)
  · rintro rfl
    rfl

/-- Recover `c ≥ 1` with `b = 2 ^ c`, if such a `c` exists. -/
def powTwoLog (b : ℕ) : Option ℕ :=
  (List.range b).find? fun c => decide (1 ≤ c ∧ 2 ^ c = b)

/-- Recover `e` with `b = 3 * 5 ^ e`, if such an `e` exists. -/
def limCodeOf (b : ℕ) : Option ℕ :=
  (List.range b).find? fun e => decide (3 * 5 ^ e = b)

/-- `powTwoLog` is primitive recursive. -/
theorem primrec_powTwoLog : Primrec powTwoLog := by
  open Primrec in
  refine list_find? list_range ?_
  exact ((nat_le.comp (const 1) snd).and
    (Primrec.eq.comp (nat_pow.comp (const 2) snd) fst)).decide

/-- `limCodeOf` is primitive recursive. -/
theorem primrec_limCodeOf : Primrec limCodeOf := by
  open Primrec in
  refine list_find? list_range ?_
  exact (Primrec.eq.comp (nat_mul.comp (const 3) (nat_pow.comp (const 5) snd)) fst).decide

/-- Characterization of successful `powTwoLog` decoding. -/
theorem powTwoLog_eq_some_iff {b c : ℕ} :
    powTwoLog b = some c ↔ 1 ≤ c ∧ b = 2 ^ c := by
  simp only [powTwoLog, List.find?_range_eq_some, List.mem_range, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, not_and]
  exact ⟨fun ⟨⟨hc, h⟩, _, _⟩ => ⟨hc, h.symm⟩,
    fun ⟨hc, h⟩ => ⟨⟨hc, h.symm⟩, h ▸ Nat.lt_two_pow_self,
      fun j hj _ hjeq => hj.ne (Nat.pow_right_injective le_rfl (hjeq.trans h))⟩⟩

/-- Characterization of successful `limCodeOf` decoding. -/
theorem limCodeOf_eq_some_iff {b e : ℕ} :
    limCodeOf b = some e ↔ b = 3 * 5 ^ e := by
  simp only [limCodeOf, List.find?_range_eq_some, List.mem_range, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not]
  exact ⟨fun ⟨h, _, _⟩ => h.symm,
    fun h => ⟨h.symm, by have : e < 5 ^ e := Nat.lt_pow_self (by omega); omega,
      fun j hj hjeq => hj.ne (three_mul_five_pow_inj.mp (hjeq.trans h))⟩⟩

/-- A decoded successor exponent `c` from `powTwoLog b = some c` is strictly below `b`. -/
theorem powTwoLog_lt {b c : ℕ} (h : powTwoLog b = some c) : c < b :=
  List.mem_range.mp (List.mem_of_find?_eq_some h)

/-- `powTwoLog` returns `none` on the zero notation `1`. -/
@[simp]
theorem powTwoLog_one : powTwoLog 1 = none := by
  simp [powTwoLog]

/-- `powTwoLog` decodes every positive successor code `2 ^ c` (`c ≥ 1`) to `some c`. -/
@[simp]
theorem powTwoLog_two_pow {c : ℕ} (hc : 1 ≤ c) : powTwoLog (2 ^ c) = some c :=
  powTwoLog_eq_some_iff.mpr ⟨hc, rfl⟩

/-- `powTwoLog` returns `none` on every limit code `3 * 5 ^ e`. -/
@[simp]
theorem powTwoLog_three_mul_five_pow (e : ℕ) : powTwoLog (3 * 5 ^ e) = none := by
  cases h : powTwoLog (3 * 5 ^ e) with
  | none => rfl
  | some c =>
    obtain ⟨_, heq⟩ := powTwoLog_eq_some_iff.mp h
    exact absurd heq.symm (two_pow_ne_three_mul_five_pow c e)

/-- `limCodeOf` returns `none` on the zero notation `1`. -/
@[simp]
theorem limCodeOf_one : limCodeOf 1 = none := by
  simp [limCodeOf]

/-- `limCodeOf` returns `none` on every power of two `2 ^ c`. -/
@[simp]
theorem limCodeOf_two_pow (c : ℕ) : limCodeOf (2 ^ c) = none := by
  cases h : limCodeOf (2 ^ c) with
  | none => rfl
  | some e => exact absurd (limCodeOf_eq_some_iff.mp h) (two_pow_ne_three_mul_five_pow c e)

/-- `limCodeOf` decodes every limit code `3 * 5 ^ e` to `some e`. -/
@[simp]
theorem limCodeOf_three_mul_five_pow (e : ℕ) : limCodeOf (3 * 5 ^ e) = some e :=
  limCodeOf_eq_some_iff.mpr rfl

/-! ### Generators, `<*`, and `Denotes` -/

/-- The one-step generators of `<*` relative to `Y`, restricted to positive codes:
`1 <* x` for `x ≥ 2`, `x <* 2 ^ x` for `x ≥ 1`, and `m <* 3 * 5 ^ e` whenever `m ≥ 1` is an
output of the oracle program `e` against `Y.oracle`. -/
inductive StarGen (Y : Set ℕ) : ℕ → ℕ → Prop
  | zero {x : ℕ} : 2 ≤ x → StarGen Y 1 x
  | succ {x : ℕ} : 1 ≤ x → StarGen Y x (2 ^ x)
  | lim {e n m : ℕ} : m ∈ Code.eval Y.oracle (ofNat Code e) n → 1 ≤ m → StarGen Y m (3 * 5 ^ e)

/-- The relation `<*` relative to `Y`: the transitive closure of `StarGen Y`. -/
def StarLT (Y : Set ℕ) : ℕ → ℕ → Prop :=
  Relation.TransGen (StarGen Y)

/-- `Denotes Y a α` says that relative to the oracle `Y`, the code `a` is a valid Kleene ordinal
notation denoting the ordinal `α`. -/
inductive Denotes (Y : Set ℕ) : ℕ → Ordinal.{0} → Prop
  | one : Denotes Y 1 0
  | succ {a : ℕ} {α : Ordinal.{0}} : Denotes Y a α → Denotes Y (2 ^ a) (Order.succ α)
  | lim {e : ℕ} {f : ℕ → ℕ} {α : ℕ → Ordinal.{0}} :
      (∀ n, f n ∈ Code.eval Y.oracle (ofNat Code e) n) →
      (∀ n, Denotes Y (f n) (α n)) →
      (∀ n, StarLT Y (f n) (f (n + 1))) →
      Denotes Y (3 * 5 ^ e) (⨆ n, α n)

end TauCeti.KleeneO

namespace TauCeti

/-- Kleene's system `O^Y` of ordinal notations relative to the oracle `Y`. -/
def KleeneO (Y : Set ℕ) (a : ℕ) : Prop :=
  ∃ α, KleeneO.Denotes Y a α

end TauCeti

namespace TauCeti.KleeneO

/-- The ordering `<_O` relative to `Y`: `b <_O a` holds when `a ∈ O^Y` and `b <* a`. -/
def LtO (Y : Set ℕ) (b a : ℕ) : Prop :=
  KleeneO Y a ∧ StarLT Y b a

/-- Unfolding characterization of `TauCeti.KleeneO.LtO`. -/
theorem ltO_iff {b a : ℕ} : LtO Y b a ↔ KleeneO Y a ∧ StarLT Y b a :=
  Iff.rfl

/-- Constructor for `TauCeti.KleeneO.LtO`. -/
theorem LtO.mk {b a : ℕ} (ha : KleeneO Y a) (hba : StarLT Y b a) : LtO Y b a :=
  ⟨ha, hba⟩

/-- The ordinal denoted by a valid notation `a ∈ O^Y`, and `0` when `a ∉ O^Y`. -/
noncomputable def ordinalOf (Y : Set ℕ) (a : ℕ) : Ordinal.{0} := by
  classical
  exact if h : KleeneO Y a then h.choose else 0

variable {Y : Set ℕ}

/-! ### Basic properties of `StarGen` and `StarLT` -/

/-- Unfolding characterization of `TauCeti.KleeneO.StarLT`. -/
theorem starLT_iff {b a : ℕ} : StarLT Y b a ↔ Relation.TransGen (StarGen Y) b a :=
  Iff.rfl

/-- The left-hand side of every generator step is positive. -/
theorem StarGen.one_le_left {b c : ℕ} (h : StarGen Y b c) : 1 ≤ b := by
  cases h with
  | zero _ => exact le_rfl
  | succ hx => exact hx
  | lim _ hm => exact hm

/-- The right-hand side of every generator step is at least `2`. -/
theorem StarGen.two_le_right {b c : ℕ} (h : StarGen Y b c) : 2 ≤ c := by
  cases h with
  | zero hx => exact hx
  | succ hx => exact Nat.succ_le_of_lt (Nat.one_lt_two_pow (by omega))
  | @lim e _ _ _ _ =>
    have := Nat.one_le_pow e 5 (by omega)
    omega

/-- No generator has the zero notation `1` on its right. -/
theorem StarGen.ne_one {b c : ℕ} (h : StarGen Y b c) : c ≠ 1 := by
  have := h.two_le_right
  omega

/-- A single generator step yields `StarLT`. -/
theorem StarLT.single {b c : ℕ} (h : StarGen Y b c) : StarLT Y b c :=
  Relation.TransGen.single h

/-- `StarLT` is transitive. -/
theorem StarLT.trans {a b c : ℕ} (hab : StarLT Y a b) (hbc : StarLT Y b c) : StarLT Y a c :=
  Relation.TransGen.trans hab hbc

/-- The left-hand side of every `<*` relation is positive. -/
theorem StarLT.one_le_left {b c : ℕ} (h : StarLT Y b c) : 1 ≤ b := by
  induction h using Relation.TransGen.head_induction_on with
  | single h => exact h.one_le_left
  | head h _ _ => exact h.one_le_left

/-- The right-hand side of every `<*` relation is at least `2`. -/
theorem StarLT.two_le_right {b c : ℕ} (h : StarLT Y b c) : 2 ≤ c := by
  cases h with
  | single h => exact h.two_le_right
  | tail _ h => exact h.two_le_right

/-- Nothing is a generator predecessor of `1`. -/
@[simp]
theorem starGen_one_iff (b : ℕ) : StarGen Y b 1 ↔ False :=
  ⟨fun h => h.ne_one rfl, False.elim⟩

/-- Nothing lies `<*`-below the zero notation `1`. -/
@[simp]
theorem not_starLT_one (b : ℕ) : ¬ StarLT Y b 1 := by
  intro h
  have := h.two_le_right
  omega

/-- Characterization of generator predecessors of a successor code `2 ^ a` (`a ≥ 1`). -/
theorem starGen_two_pow_iff {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    StarGen Y b (2 ^ a) ↔ b = 1 ∨ b = a := by
  constructor
  · intro h
    generalize hc : 2 ^ a = c at h
    cases h with
    | zero _ => exact Or.inl rfl
    | @succ x _ => exact Or.inr (Nat.pow_right_injective le_rfl hc).symm
    | lim _ _ => exact absurd hc (two_pow_ne_three_mul_five_pow _ _)
  · rintro (rfl | rfl)
    · exact StarGen.zero (Nat.succ_le_of_lt (Nat.one_lt_two_pow (by omega)))
    · exact StarGen.succ ha

/-- Characterization of generator predecessors of a limit code `3 * 5 ^ e`. -/
theorem starGen_three_mul_five_pow_iff (e b : ℕ) :
    StarGen Y b (3 * 5 ^ e) ↔
      b = 1 ∨ 1 ≤ b ∧ ∃ n, b ∈ Code.eval Y.oracle (ofNat Code e) n := by
  constructor
  · intro h
    generalize hc : 3 * 5 ^ e = c at h
    cases h with
    | zero _ => exact Or.inl rfl
    | @succ x _ => exact absurd hc.symm (two_pow_ne_three_mul_five_pow _ _)
    | @lim e' n m hm hb =>
      obtain rfl := three_mul_five_pow_inj.mp hc
      exact Or.inr ⟨hb, n, hm⟩
  · rintro (rfl | ⟨hb, n, hm⟩)
    · have := Nat.one_le_pow e 5 (by omega)
      exact StarGen.zero (by omega)
    · exact StarGen.lim hm hb

/-- Characterization of `<*`-predecessors of a successor code `2 ^ a` (`a ≥ 1`). -/
theorem starLT_two_pow_iff {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    StarLT Y b (2 ^ a) ↔ b = a ∨ StarLT Y b a := by
  rw [starLT_iff, Relation.TransGen.tail'_iff]
  simp only [Relation.reflTransGen_iff_eq_or_transGen, starGen_two_pow_iff ha]
  constructor
  · rintro ⟨c, hbc, rfl | rfl⟩
    · rcases hbc with rfl | hbc
      · rcases eq_or_lt_of_le ha with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr (starLT_iff.mpr (Relation.TransGen.single (StarGen.zero hlt)))
      · exact absurd (starLT_iff.mpr hbc) (not_starLT_one b)
    · exact hbc.imp Eq.symm starLT_iff.mpr
  · rintro (rfl | hba)
    · exact ⟨b, Or.inl rfl, Or.inr rfl⟩
    · exact ⟨a, Or.inr (starLT_iff.mp hba), Or.inr rfl⟩

/-- Characterization of `<*`-predecessors of a limit code `3 * 5 ^ e`. -/
theorem starLT_three_mul_five_pow_iff (e b : ℕ) :
    StarLT Y b (3 * 5 ^ e) ↔
      b = 1 ∨ ∃ n m, m ∈ Code.eval Y.oracle (ofNat Code e) n ∧ 1 ≤ m ∧
        (b = m ∨ StarLT Y b m) := by
  rw [starLT_iff, Relation.TransGen.tail'_iff]
  simp only [Relation.reflTransGen_iff_eq_or_transGen, starGen_three_mul_five_pow_iff]
  constructor
  · rintro ⟨c, hbc, rfl | ⟨hc, n, hm⟩⟩
    · rcases hbc with rfl | hbc
      · exact Or.inl rfl
      · exact absurd (starLT_iff.mpr hbc) (not_starLT_one b)
    · exact Or.inr ⟨n, c, hm, hc, hbc.imp Eq.symm starLT_iff.mpr⟩
  · rintro (rfl | ⟨n, m, hm, h1, hbm⟩)
    · have := Nat.one_le_pow e 5 (by omega)
      exact ⟨1, Or.inl rfl, Or.inl rfl⟩
    · exact ⟨m, hbm.imp Eq.symm starLT_iff.mp, Or.inr ⟨h1, n, hm⟩⟩

/-! ### Basic properties of `Denotes` and `KleeneO` -/

/-- Every valid notation is positive. -/
theorem Denotes.one_le {a : ℕ} {α : Ordinal.{0}} (h : Denotes Y a α) : 1 ≤ a := by
  cases h with
  | one => exact le_rfl
  | succ _ => exact Nat.one_le_two_pow
  | @lim e _ _ _ _ _ =>
    have := Nat.one_le_pow e 5 (by omega)
    omega

/-- A denoting relation witnesses membership in `KleeneO`. -/
theorem Denotes.kleeneO {a : ℕ} {α : Ordinal.{0}} (h : Denotes Y a α) : KleeneO Y a :=
  ⟨α, h⟩

/-- Unfolding characterization of `TauCeti.KleeneO`. -/
theorem kleeneO_iff {a : ℕ} : KleeneO Y a ↔ ∃ α, Denotes Y a α :=
  Iff.rfl

/-- Every member of `O^Y` is positive. -/
theorem one_le {a : ℕ} (h : KleeneO Y a) : 1 ≤ a :=
  h.elim fun _ h => h.one_le

/-- `0` is never a valid notation. -/
@[simp]
theorem not_zero : ¬ KleeneO Y 0 := fun h => by
  have := one_le h
  omega

/-- The zero notation `1` is in `O^Y`. -/
@[simp]
theorem one : KleeneO Y 1 :=
  ⟨0, .one⟩

/-- `O^Y` is closed under the successor notation `a ↦ 2 ^ a`. -/
theorem two_pow {a : ℕ} (h : KleeneO Y a) : KleeneO Y (2 ^ a) :=
  h.elim fun _ h => ⟨_, .succ h⟩

/-- The zero notation `1` denotes only `0`. -/
@[simp]
theorem denotes_one_iff {α : Ordinal.{0}} : Denotes Y 1 α ↔ α = 0 := by
  constructor
  · intro h
    generalize ha : (1 : ℕ) = a at h
    cases h with
    | one => rfl
    | @succ b _ hb => exact absurd ha (Nat.one_lt_two_pow (by have := hb.one_le; omega)).ne
    | lim _ _ _ => exact absurd ha.symm (three_mul_five_pow_ne_one _)
  · rintro rfl
    exact .one

/-- Characterization of ordinals denoted by a successor code `2 ^ a` (`a ≥ 1`). -/
theorem denotes_two_pow_iff {a : ℕ} (ha : 1 ≤ a) {α : Ordinal.{0}} :
    Denotes Y (2 ^ a) α ↔ ∃ β, α = Order.succ β ∧ Denotes Y a β := by
  constructor
  · intro h
    generalize hc : 2 ^ a = c at h
    cases h with
    | one => exact absurd hc (Nat.one_lt_two_pow (by omega)).ne'
    | @succ b β hb =>
      obtain rfl := Nat.pow_right_injective le_rfl hc
      exact ⟨β, rfl, hb⟩
    | lim _ _ _ => exact absurd hc (two_pow_ne_three_mul_five_pow _ _)
  · rintro ⟨β, rfl, hβ⟩
    exact .succ hβ

/-- Characterization of ordinals denoted by a limit code `3 * 5 ^ e`. -/
theorem denotes_three_mul_five_pow_iff {e : ℕ} {α : Ordinal.{0}} :
    Denotes Y (3 * 5 ^ e) α ↔
      ∃ (f : ℕ → ℕ) (β : ℕ → Ordinal.{0}),
        (∀ n, f n ∈ Code.eval Y.oracle (ofNat Code e) n) ∧
        (∀ n, Denotes Y (f n) (β n)) ∧
        (∀ n, StarLT Y (f n) (f (n + 1))) ∧
        α = ⨆ n, β n := by
  constructor
  · intro h
    generalize hc : 3 * 5 ^ e = c at h
    cases h with
    | one => exact absurd hc (three_mul_five_pow_ne_one e)
    | @succ b _ _ => exact absurd hc.symm (two_pow_ne_three_mul_five_pow _ _)
    | @lim e' f β hf hd hlt =>
      obtain rfl := three_mul_five_pow_inj.mp hc
      exact ⟨f, β, hf, hd, hlt, rfl⟩
  · rintro ⟨f, β, hf, hd, hlt, rfl⟩
    exact .lim hf hd hlt

/-- For `a ≥ 1`, `2 ^ a ∈ O^Y` exactly when `a ∈ O^Y`. -/
@[simp]
theorem two_pow_iff {a : ℕ} (ha : 1 ≤ a) : KleeneO Y (2 ^ a) ↔ KleeneO Y a := by
  simp only [KleeneO, denotes_two_pow_iff ha]
  exact ⟨fun ⟨_, β, _, hβ⟩ => ⟨β, hβ⟩, fun ⟨β, hβ⟩ => ⟨Order.succ β, β, rfl, hβ⟩⟩

/-- A limit code `3 * 5 ^ e` is in `O^Y` exactly when program `e` computes a total
`<*`-increasing sequence of valid notations in `O^Y`. -/
theorem three_mul_five_pow_iff {e : ℕ} :
    KleeneO Y (3 * 5 ^ e) ↔
      ∃ f : ℕ → ℕ,
        (∀ n, f n ∈ Code.eval Y.oracle (ofNat Code e) n) ∧
        (∀ n, KleeneO Y (f n)) ∧
        (∀ n, StarLT Y (f n) (f (n + 1))) := by
  constructor
  · rintro ⟨α, hα⟩
    obtain ⟨f, β, hf, hd, hlt, -⟩ := denotes_three_mul_five_pow_iff.mp hα
    exact ⟨f, hf, fun n => (hd n).kleeneO, hlt⟩
  · rintro ⟨f, hf, hk, hlt⟩
    exact (Denotes.lim hf (fun n => (hk n).choose_spec) hlt).kleeneO

/-- A generator predecessor of a valid notation is a valid notation. -/
theorem of_starGen {b c : ℕ} (hc : KleeneO Y c) (h : StarGen Y b c) : KleeneO Y b := by
  obtain ⟨γ, hγ⟩ := hc
  cases h with
  | zero _ => exact one
  | succ hx => exact (two_pow_iff hx).mp ⟨γ, hγ⟩
  | @lim e n m hm _ =>
    obtain ⟨f, β, hf, hd, -, -⟩ := denotes_three_mul_five_pow_iff.mp hγ
    obtain rfl := Part.mem_unique hm (hf n)
    exact ⟨β n, hd n⟩

/-- Every `<*`-predecessor of a valid notation is a valid notation. -/
theorem of_starLT {b c : ℕ} (hc : KleeneO Y c) (h : StarLT Y b c) : KleeneO Y b :=
  Relation.TransGen.closed' (P := KleeneO Y) (fun h hc => of_starGen hc h) h hc

/-- If `b <_O a`, then `b ∈ O^Y`. -/
theorem LtO.kleeneO_left {b a : ℕ} (h : LtO Y b a) : KleeneO Y b :=
  of_starLT h.1 h.2

/-- If `b <_O a`, then `a ∈ O^Y`. -/
theorem LtO.kleeneO_right {b a : ℕ} (h : LtO Y b a) : KleeneO Y a :=
  h.1

/-! ### Uniqueness, well-foundedness, and linearity below each notation -/

/-- Each notation denotes at most one ordinal. -/
theorem Denotes.unique {a : ℕ} {α β : Ordinal.{0}} (hα : Denotes Y a α) (hβ : Denotes Y a β) :
    α = β := by
  induction hα generalizing β with
  | one => exact (denotes_one_iff.mp hβ).symm
  | @succ a α ha ih =>
    obtain ⟨γ, rfl, hγ⟩ := (denotes_two_pow_iff ha.one_le).mp hβ
    rw [ih hγ]
  | @lim e f α hf _ _ ih =>
    obtain ⟨g, γ, hg, hd', -, rfl⟩ := denotes_three_mul_five_pow_iff.mp hβ
    congr 1
    funext n
    have hfg : f n = g n := Part.mem_unique (hf n) (hg n)
    exact ih n (hfg ▸ hd' n)

/-- `ordinalOf Y a` equals the unique ordinal denoted by `a`. -/
theorem Denotes.ordinalOf_eq {a : ℕ} {α : Ordinal.{0}} (h : Denotes Y a α) :
    ordinalOf Y a = α := by
  classical
  have hk : KleeneO Y a := h.kleeneO
  simp only [ordinalOf, hk, ↓reduceDIte]
  exact hk.choose_spec.unique h

/-- Every valid notation denotes `ordinalOf Y a`. -/
theorem denotes_ordinalOf {a : ℕ} (h : KleeneO Y a) : Denotes Y a (ordinalOf Y a) := by
  rw [h.choose_spec.ordinalOf_eq]
  exact h.choose_spec

/-- Outside `O^Y`, `ordinalOf` takes the default value `0`. -/
@[simp]
theorem ordinalOf_of_not_kleeneO {a : ℕ} (h : ¬ KleeneO Y a) : ordinalOf Y a = 0 := by
  classical
  simp only [ordinalOf, h, ↓reduceDIte]

/-- The zero notation `1` denotes `0`. -/
@[simp]
theorem ordinalOf_one : ordinalOf Y 1 = 0 :=
  Denotes.one.ordinalOf_eq

/-- On a valid notation `a ∈ O^Y`, `ordinalOf Y (2 ^ a) = Order.succ (ordinalOf Y a)`. -/
@[simp]
theorem ordinalOf_two_pow {a : ℕ} (ha : KleeneO Y a) :
    ordinalOf Y (2 ^ a) = Order.succ (ordinalOf Y a) :=
  (Denotes.succ (denotes_ordinalOf ha)).ordinalOf_eq

/-- On a valid limit notation `3 * 5 ^ e ∈ O^Y` whose program computes `f`,
`ordinalOf Y (3 * 5 ^ e) = ⨆ n, ordinalOf Y (f n)`. -/
theorem ordinalOf_three_mul_five_pow {e : ℕ} {f : ℕ → ℕ}
    (he : KleeneO Y (3 * 5 ^ e))
    (hf : ∀ n, f n ∈ Code.eval Y.oracle (ofNat Code e) n) :
    ordinalOf Y (3 * 5 ^ e) = ⨆ n, ordinalOf Y (f n) := by
  obtain ⟨α, hα⟩ := he
  obtain ⟨g, β, hg, hd, -, rfl⟩ := denotes_three_mul_five_pow_iff.mp hα
  rw [hα.ordinalOf_eq]
  congr 1
  funext n
  have hfg : f n = g n := Part.mem_unique (hf n) (hg n)
  exact (hfg ▸ hd n).ordinalOf_eq.symm

/-- Below a limit code `3 * 5 ^ e` whose program `e` computes a `<*`-increasing sequence `f`,
`<*`-predecessors are exactly the `<*`-predecessors of terms `f n`. -/
theorem starLT_lim_iff_exists {e : ℕ} {f : ℕ → ℕ}
    (hf : ∀ n, f n ∈ Code.eval Y.oracle (ofNat Code e) n)
    (hlt : ∀ n, StarLT Y (f n) (f (n + 1))) (b : ℕ) :
    StarLT Y b (3 * 5 ^ e) ↔ ∃ n, StarLT Y b (f n) := by
  rw [starLT_three_mul_five_pow_iff]
  constructor
  · rintro (rfl | ⟨n, m, hm, -, rfl | hbm⟩)
    · exact ⟨1, StarLT.single (StarGen.zero (hlt 0).two_le_right)⟩
    · obtain rfl := Part.mem_unique hm (hf n)
      exact ⟨n + 1, hlt n⟩
    · obtain rfl := Part.mem_unique hm (hf n)
      exact ⟨n, hbm⟩
  · rintro ⟨n, hbn⟩
    exact Or.inr ⟨n, f n, hf n, (hlt n).one_le_left, Or.inr hbn⟩

/-- If `b <* a` and both denote ordinals, the ordinal of `b` is strictly smaller. -/
theorem Denotes.lt_of_starLT {a b : ℕ} {α β : Ordinal.{0}} (hα : Denotes Y a α)
    (hβ : Denotes Y b β) (h : StarLT Y b a) : β < α := by
  induction hα generalizing b β with
  | one => exact absurd h (not_starLT_one b)
  | @succ a α ha ih =>
    rcases (starLT_two_pow_iff ha.one_le b).mp h with rfl | hba
    · rw [ha.unique hβ]
      exact Order.lt_succ β
    · exact (ih hβ hba).trans (Order.lt_succ α)
  | @lim e f α hf _ hlt ih =>
    obtain ⟨n, hbn⟩ := (starLT_lim_iff_exists hf hlt b).mp h
    exact (ih n hβ hbn).trans_le (Ordinal.le_iSup α n)

/-- `<_O` strictly decreases `ordinalOf`. -/
theorem LtO.ordinalOf_lt {b a : ℕ} (h : LtO Y b a) : ordinalOf Y b < ordinalOf Y a :=
  (denotes_ordinalOf h.1).lt_of_starLT (denotes_ordinalOf h.kleeneO_left) h.2

/-- `<_O` is well-founded (for every oracle `Y`). -/
theorem wellFounded_ltO : WellFounded (LtO Y) :=
  Subrelation.wf (fun h => h.ordinalOf_lt) (InvImage.wf (ordinalOf Y) wellFounded_lt)

/-- `<_O` is irreflexive. -/
@[simp]
theorem not_ltO_self (a : ℕ) : ¬ LtO Y a a :=
  fun h => lt_irrefl (ordinalOf Y a) h.ordinalOf_lt

/-- No valid notation lies `<*`-below itself. -/
@[simp]
theorem not_starLT_self {a : ℕ} (ha : KleeneO Y a) : ¬ StarLT Y a a :=
  fun h => not_ltO_self a (.mk ha h)

/-- `<_O` is transitive. -/
theorem LtO.trans {a b c : ℕ} (hab : LtO Y a b) (hbc : LtO Y b c) : LtO Y a c :=
  ⟨hbc.1, hab.2.trans hbc.2⟩

/-- `<_O` is asymmetric. -/
theorem LtO.asymm {a b : ℕ} (hab : LtO Y a b) : ¬ LtO Y b a :=
  fun hba => not_ltO_self a (hab.trans hba)

/-- Elements related by `<_O` are distinct. -/
theorem LtO.ne {a b : ℕ} (hab : LtO Y a b) : a ≠ b :=
  fun h => not_ltO_self b (by rwa [h] at hab)

/-- `<_O` is trichotomous (hence linear) below every valid notation. -/
theorem LtO.trichotomous {a b c : ℕ} (hb : LtO Y b a) (hc : LtO Y c a) :
    LtO Y b c ∨ b = c ∨ LtO Y c b := by
  obtain ⟨α, ha⟩ := hb.1
  have hltb := hb.2
  have hltc := hc.2
  clear hb hc
  induction ha generalizing b c with
  | one => exact absurd hltb (not_starLT_one b)
  | @succ a α ha ih =>
    rcases (starLT_two_pow_iff ha.one_le b).mp hltb with rfl | hb' <;>
    rcases (starLT_two_pow_iff ha.one_le c).mp hltc with rfl | hc'
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨ha.kleeneO, hc'⟩)
    · exact Or.inl ⟨ha.kleeneO, hb'⟩
    · exact ih hb' hc'
  | @lim e f _ hf _ hlt ih =>
    obtain ⟨n₁, h₁⟩ := (starLT_lim_iff_exists hf hlt b).mp hltb
    obtain ⟨n₂, h₂⟩ := (starLT_lim_iff_exists hf hlt c).mp hltc
    have h₁' : StarLT Y b (f (max n₁ n₂)) := by
      rcases eq_or_lt_of_le (le_max_left n₁ n₂) with heq | hgt
      · rwa [← heq]
      · exact h₁.trans
          (Nat.rel_of_forall_rel_succ_of_lt (Relation.TransGen (StarGen Y)) (f := f) hlt hgt)
    have h₂' : StarLT Y c (f (max n₁ n₂)) := by
      rcases eq_or_lt_of_le (le_max_right n₁ n₂) with heq | hgt
      · rwa [← heq]
      · exact h₂.trans
          (Nat.rel_of_forall_rel_succ_of_lt (Relation.TransGen (StarGen Y)) (f := f) hlt hgt)
    exact ih (max n₁ n₂) h₁' h₂'

/-- Every ordinal strictly below the ordinal denoted by `a` is denoted by some `<*`-predecessor
of `a`. -/
theorem Denotes.exists_starLT_denotes {a : ℕ} {α β : Ordinal.{0}} (hα : Denotes Y a α)
    (hβ : β < α) : ∃ b, StarLT Y b a ∧ Denotes Y b β := by
  induction hα generalizing β with
  | one => exact absurd hβ (not_lt_of_ge bot_le)
  | @succ a α ha ih =>
    rcases Order.lt_succ_iff_eq_or_lt.mp hβ with rfl | hlt
    · exact ⟨a, StarLT.single (StarGen.succ ha.one_le), ha⟩
    · obtain ⟨b, hba, hbβ⟩ := ih hlt
      exact ⟨b, hba.trans (StarLT.single (StarGen.succ ha.one_le)), hbβ⟩
  | @lim e f α hf _ hlt ih =>
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hβ
    obtain ⟨b, hbf, hbβ⟩ := ih n hn
    exact ⟨b, (starLT_lim_iff_exists hf hlt b).mpr ⟨n, hbf⟩, hbβ⟩

/-- The strict predecessors `{b | LtO Y b a}` of any code are well-ordered by `<_O` (empty when
`a ∉ O^Y`). -/
instance isWellOrder_subrel_ltO (a : ℕ) :
    IsWellOrder {b // LtO Y b a} (Subrel (LtO Y) (fun b => LtO Y b a)) where
  wf := InvImage.wf Subtype.val wellFounded_ltO
  trichotomous := fun x y hxy hyx => by
    rcases LtO.trichotomous x.property y.property with h | h | h
    · exact (hxy h).elim
    · exact Subtype.ext h
    · exact (hyx h).elim

/-- The order isomorphism from `{b | LtO Y b a}` (ordered by `<_O`) to `α.ToType` when `a`
denotes `α`. -/
noncomputable def Denotes.relIsoToType {a : ℕ} {α : Ordinal.{0}} (hα : Denotes Y a α) :
    Subrel (LtO Y) (fun b => LtO Y b a) ≃r ((· < ·) : α.ToType → α.ToType → Prop) := by
  let f : {b // LtO Y b a} → α.ToType := fun x =>
    Ordinal.ToType.mk
      ⟨ordinalOf Y x.val,
        hα.lt_of_starLT (denotes_ordinalOf x.property.kleeneO_left) x.property.2⟩
  refine RelIso.ofSurjective (RelEmbedding.ofMonotone f fun x y hxy => ?_) ?_
  · simpa [f] using LtO.ordinalOf_lt hxy
  · intro o
    have ho : (Ordinal.ToType.mk.symm o).val < α := (Ordinal.ToType.mk.symm o).property
    obtain ⟨b, hba, hb⟩ := hα.exists_starLT_denotes ho
    refine ⟨⟨b, hα.kleeneO, hba⟩, ?_⟩
    apply Ordinal.ToType.mk.symm.injective
    exact Subtype.ext (by simp [f, hb.ordinalOf_eq])

/-- `Denotes.relIsoToType` sends a predecessor `x` to the element of `α.ToType` corresponding to
`ordinalOf Y x.val`. -/
@[simp]
theorem Denotes.relIsoToType_apply {a : ℕ} {α : Ordinal.{0}} (hα : Denotes Y a α)
    (x : {b // LtO Y b a}) :
    hα.relIsoToType x =
      Ordinal.ToType.mk ⟨ordinalOf Y x.val, hα.ordinalOf_eq ▸ x.property.ordinalOf_lt⟩ := by
  simp [Denotes.relIsoToType]
  rfl

/-- `Denotes.relIsoToType.symm` sends `o : α.ToType` to the predecessor of `a` denoting the
ordinal corresponding to `o`. -/
@[simp]
theorem Denotes.ordinalOf_relIsoToType_symm {a : ℕ} {α : Ordinal.{0}} (hα : Denotes Y a α)
    (o : α.ToType) :
    ordinalOf Y (hα.relIsoToType.symm o).val = (Ordinal.ToType.mk.symm o).val := by
  have h := congrArg (fun z => (Ordinal.ToType.mk.symm z).val)
    (hα.relIsoToType_apply (hα.relIsoToType.symm o))
  simpa using h.symm

/-- The predecessors `{b | LtO Y b a}` of a notation for `α` have order type `α`. -/
theorem Denotes.type_subrel_ltO {a : ℕ} {α : Ordinal.{0}} (hα : Denotes Y a α) :
    Ordinal.type (Subrel (LtO Y) (fun b => LtO Y b a)) = α :=
  (Ordinal.type_eq.mpr ⟨hα.relIsoToType⟩).trans (Ordinal.type_toType α)

/-- If `a <_O c`, then either `2 ^ a = c` or `2 ^ a <_O c`. -/
theorem LtO.two_pow_eq_or_ltO {a c : ℕ} (h : LtO Y a c) : 2 ^ a = c ∨ LtO Y (2 ^ a) c := by
  obtain ⟨γ, hc⟩ := h.1
  have hlt := h.2
  clear h
  induction hc generalizing a with
  | one => exact absurd hlt (not_starLT_one a)
  | @succ c γ hc ih =>
    rcases (starLT_two_pow_iff hc.one_le a).mp hlt with rfl | hac
    · exact Or.inl rfl
    · rcases ih hac with rfl | h2
      · exact Or.inr ⟨two_pow hc.kleeneO, StarLT.single (StarGen.succ Nat.one_le_two_pow)⟩
      · exact Or.inr ⟨two_pow hc.kleeneO,
          h2.2.trans (StarLT.single (StarGen.succ hc.one_le))⟩
  | @lim e f α hf hd hstep ih =>
    obtain ⟨n, hn⟩ := (starLT_lim_iff_exists hf hstep a).mp hlt
    have hlim : KleeneO Y (3 * 5 ^ e) := (Denotes.lim hf hd hstep).kleeneO
    rcases ih n hn with heq | h2
    · exact Or.inr ⟨hlim, heq.symm ▸ (starLT_lim_iff_exists hf hstep (f n)).mpr ⟨n + 1, hstep n⟩⟩
    · exact Or.inr ⟨hlim, (starLT_lim_iff_exists hf hstep (2 ^ a)).mpr ⟨n, h2.2⟩⟩

/-! ### Small notations and infinitely many notations for limits -/

/-- `2` denotes `1`. -/
theorem denotes_two : Denotes Y 2 1 := by
  simpa [Order.succ_eq_add_one] using Denotes.succ (Y := Y) Denotes.one

/-- `4 = 2 ^ 2` denotes `2`. -/
theorem denotes_four : Denotes Y 4 2 := by
  simpa [Order.succ_eq_add_one, one_add_one_eq_two] using Denotes.succ (Y := Y) denotes_two

/-- `16 = 2 ^ 4` denotes `3`. -/
theorem denotes_sixteen : Denotes Y 16 3 := by
  simpa [Order.succ_eq_add_one, two_add_one_eq_three] using Denotes.succ (Y := Y) denotes_four

/-- Every limit ordinal that has a notation in `O^Y` has infinitely many notations. -/
theorem Denotes.infinite_of_isSuccLimit {a : ℕ} {α : Ordinal.{0}} (hα : Order.IsSuccLimit α)
    (h : Denotes Y a α) : {b | Denotes Y b α}.Infinite := by
  cases h with
  | one => exact absurd hα Order.not_isSuccLimit_bot
  | succ _ => exact absurd hα (Order.not_isSuccLimit_succ _)
  | @lim e f α hf hd hlt =>
    refine Set.infinite_of_injOn_mapsTo (f := fun c : Code => 3 * 5 ^ encode c) ?_ ?_
      (Code.infinite_forall_eval_eq (ofNat Code e))
    · intro c₁ _ c₂ _ h
      exact encode_injective (three_mul_five_pow_inj.mp h)
    · intro c hc
      refine Denotes.lim (f := f) (α := α) (fun n => ?_) hd hlt
      rw [ofNat_encode, hc Y.oracle]
      exact hf n

end TauCeti.KleeneO
