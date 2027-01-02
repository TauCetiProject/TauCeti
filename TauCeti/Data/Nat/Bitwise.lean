/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Data.List.Nodup

/-!
# Bits of a bitwise operation accumulated over a list

A natural number assembled by folding a bitwise operation over a list, as a mask of chosen bits
is, can be read bit by bit: `Nat.testBit_foldl_or` says that a bit of the inclusive-or of an
initial value and the terms `f i`, for `i` in a list, is set exactly when it is set in the initial
value or in one of the terms.

The list of the set bits of `x` below `a + b` splits into those below `a` and the set bits below `b`
of `x >>> a`, each increased by `a` (`Nat.filter_testBit_range_add`).

`Nat.setBits?` accumulates the mask of the bits named by a list of natural numbers and fails when
a bit is named twice, so that evaluating it tests in one pass whether the list has a repeated
entry (`Nat.setBits?_eq_some_iff`, `Nat.testBit_of_setBits?_eq_some`). Run on the values of a map
at the numbers below `N`, it certifies that the map is injective there
(`Nat.injOn_of_setBits?_isSome`).

A map `f : ℕ → ℕ` that commutes with exclusive or is determined by its values at the powers of
two. If it sends `2 ^ i` to `2 ^ σ i` for every `i < n`, with `σ` injective on these `i`, then it
moves bit `i` of every `x < 2 ^ n` to bit `σ i` (`Nat.testBit_apply_eq_true_iff_of_map_xor`,
`Nat.testBit_apply_of_map_xor`).

A single bit can be tested by a shift and a mask applied without notation, which costs the kernel
fewer reduction steps than `Nat.testBit`; `Nat.land_one_shiftRight` and
`Nat.beq_land_one_shiftRight_zero` turn that spelling back into `Nat.testBit`. In the same way a
mask can be accumulated over the numbers below `n` by `Nat.rec` with the operations `Nat.lor` and
`Nat.land` themselves; `Nat.testBit_rec_lor` and `Nat.testBit_rec_land` read the bits of the
result. `List.bitMask g l` is the mask of the values of `g` on a list `l`, accumulated by `List.rec`
in the same form; `List.testBit_bitMask` says that its bits are these values.

A natural number is nonzero exactly when one of its bits is set (`Nat.ne_zero_iff_exists_testBit`),
which reads a test that a mask is nonzero as the existence of a point of the set it encodes;
`Nat.not_beq_zero_eq_true_iff_exists_testBit` is the same statement for the test `!Nat.beq n 0`
that the kernel evaluates.
-/

public section

namespace Nat

variable {α : Type*}

/-- A natural number is nonzero exactly when one of its bits is set. -/
theorem ne_zero_iff_exists_testBit {n : ℕ} : n ≠ 0 ↔ ∃ i, n.testBit i = true :=
  ⟨exists_testBit_of_ne_zero, fun ⟨i, hi⟩ hn ↦ by simp [hn] at hi⟩

/-- The test `!Nat.beq n 0` that `n` is nonzero, in the form the kernel evaluates in the fewest
reduction steps, holds exactly when one of the bits of `n` is set. -/
theorem not_beq_zero_eq_true_iff_exists_testBit {n : ℕ} :
    (!Nat.beq n 0) = true ↔ ∃ i, n.testBit i = true := by
  rw [Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq]
  exact ne_zero_iff_exists_testBit

/-- A bit of an inclusive-or accumulated over a list is set exactly when it is set in the initial
value or in one of the terms. -/
theorem testBit_foldl_or (f : α → ℕ) (l : List α) (a p : ℕ) :
    (l.foldl (fun acc i ↦ acc ||| f i) a).testBit p =
      (a.testBit p || l.any fun i ↦ (f i).testBit p) := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, ih, testBit_or, List.any_cons, Bool.or_assoc]

/-- **The set bits of `x` below `a + b`** are the set bits of `x` below `a`, followed by the set
bits below `b` of `x >>> a`, each increased by `a`. -/
theorem filter_testBit_range_add (x a b : ℕ) :
    (List.range (a + b)).filter x.testBit =
      (List.range a).filter (x % 2 ^ a).testBit ++
        ((List.range b).filter (x >>> a).testBit).map (a + ·) := by
  rw [List.range_add, List.filter_append, List.filter_map]
  congr 1
  · refine List.filter_congr fun i hi ↦ ?_
    simp [testBit_mod_two_pow, List.mem_range.mp hi]
  · congr 2
    funext i
    simp

/-! ### Setting the bits named by a list -/

/-- **The mask `m` with the bits named by the list `l` set**, or `none` if one of them is set
already, in `m` or by an earlier entry of `l`. Evaluating `Nat.setBits? 0 l` tests in one pass
whether `l` has a repeated entry. -/
@[expose]
def setBits? : ℕ → List ℕ → Option ℕ
  | m, [] => some m
  | m, p :: l => if m.testBit p then none else setBits? (m ||| 1 <<< p) l

@[simp]
theorem setBits?_nil (m : ℕ) : m.setBits? [] = some m := by
  rw [setBits?]

@[simp]
theorem setBits?_cons (m p : ℕ) (l : List ℕ) :
    m.setBits? (p :: l) = if m.testBit p then none else (m ||| 1 <<< p).setBits? l := by
  rw [setBits?]

/-- `Nat.setBits?` succeeds exactly when the list has no repeated entry and names no bit of the
initial mask, and its value is then the inclusive-or of the initial mask and the named bits. -/
theorem setBits?_eq_some_iff {m m' : ℕ} {l : List ℕ} :
    m.setBits? l = some m' ↔ l.Nodup ∧ (∀ p ∈ l, m.testBit p = false) ∧
      m' = l.foldl (fun acc p ↦ acc ||| 1 <<< p) m := by
  induction l generalizing m with
  | nil => simpa using eq_comm
  | cons q l ih =>
    have hbit (p : ℕ) : (m ||| 1 <<< q).testBit p = false ↔ m.testBit p = false ∧ q ≠ p := by
      simp [testBit_or, one_shiftLeft, testBit_two_pow]
    rw [setBits?_cons]
    by_cases hq : m.testBit q
    · simp [hq]
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, ih, hbit, List.nodup_cons, List.mem_cons,
        List.foldl_cons, forall_eq_or_imp]
      grind

/-- If `Nat.setBits?` succeeds, a bit of its value is set exactly when it is set in the initial
mask or named by the list. -/
theorem testBit_of_setBits?_eq_some {m m' : ℕ} {l : List ℕ} (h : m.setBits? l = some m')
    (p : ℕ) : m'.testBit p = (m.testBit p || decide (p ∈ l)) := by
  rw [(setBits?_eq_some_iff.mp h).2.2, testBit_foldl_or]
  simp [one_shiftLeft, testBit_two_pow, List.any_eq]

/-- **A one-pass certificate of injectivity.** If `Nat.setBits?` succeeds on the values of `f` at
`0, …, N - 1`, then `f` is injective on the numbers below `N`. -/
theorem injOn_of_setBits?_isSome {m N : ℕ} {f : ℕ → ℕ}
    (h : (m.setBits? ((List.range N).map f)).isSome) : Set.InjOn f (Set.Iio N) := by
  obtain ⟨m', hm'⟩ := Option.isSome_iff_exists.mp h
  intro x hx y hy hxy
  exact List.inj_on_of_nodup_map (setBits?_eq_some_iff.mp hm').1 (List.mem_range.mpr hx)
    (List.mem_range.mpr hy) hxy

/-! ### Maps that commute with exclusive or -/

/-- A map that commutes with exclusive or sends `0` to `0`. -/
theorem map_zero_of_map_xor {f : ℕ → ℕ} (hf : ∀ x y, f (x ^^^ y) = f x ^^^ f y) : f 0 = 0 := by
  simpa using hf 0 0

/-- The remainder modulo `2 ^ (n + 1)` is the remainder modulo `2 ^ n` with the bit `n` added. -/
theorem mod_two_pow_succ_eq_xor (x n : ℕ) :
    x % 2 ^ (n + 1) = x % 2 ^ n ^^^ bif x.testBit n then 2 ^ n else 0 := by
  refine eq_of_testBit_eq fun k ↦ ?_
  rw [testBit_xor, testBit_mod_two_pow, testBit_mod_two_pow]
  obtain hk | rfl | hk := Nat.lt_trichotomy k n
  · have hne : n ≠ k := by omega
    cases x.testBit n <;> simp [hk, Nat.lt_succ_of_lt hk, hne]
  · cases hn : x.testBit k <;> simp
  · have hne : n ≠ k := by omega
    have hk' : ¬k < n + 1 := by omega
    cases x.testBit n <;> simp [Nat.lt_asymm hk, hk', hne]

/-- **The bits of the value of a map that commutes with exclusive or.** If `f` sends `2 ^ i` to
`2 ^ σ i` for every `i < n`, with `σ` injective on these `i`, then for `x < 2 ^ n` the bits set in
`f x` are the images under `σ` of the bits set in `x`. -/
theorem testBit_apply_eq_true_iff_of_map_xor {f : ℕ → ℕ}
    (hf : ∀ x y, f (x ^^^ y) = f x ^^^ f y) {σ : ℕ → ℕ} {n : ℕ} (hσ : Set.InjOn σ (Set.Iio n))
    (h : ∀ i < n, f (2 ^ i) = 2 ^ σ i) {x : ℕ} (hx : x < 2 ^ n) (j : ℕ) :
    (f x).testBit j = true ↔ ∃ i < n, σ i = j ∧ x.testBit i = true := by
  induction n generalizing x with
  | zero =>
    obtain rfl : x = 0 := by simpa using hx
    simp [map_zero_of_map_xor hf]
  | succ n ih =>
    have ih' := @ih (fun i hi k hk ↦ hσ (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hk))
      (fun i hi ↦ h i (Nat.lt_succ_of_lt hi))
    have hmod := Nat.mod_lt x (Nat.two_pow_pos n)
    have hxn := mod_two_pow_succ_eq_xor x n
    rw [Nat.mod_eq_of_lt hx] at hxn
    cases hn : x.testBit n with
    | false =>
      -- the highest bit is not set, so the statement for `n` applies
      rw [hn, Bool.cond_false, Nat.xor_zero] at hxn
      rw [ih' (hxn ▸ hmod)]
      refine exists_congr fun i ↦ ⟨fun hi ↦ ⟨Nat.lt_succ_of_lt hi.1, hi.2⟩, ?_⟩
      rintro ⟨hi, hij, hxi⟩
      have hne : i ≠ n := fun e ↦ by simp [e, hn] at hxi
      exact ⟨by omega, hij, hxi⟩
    | true =>
      -- split off the highest bit
      rw [hn, Bool.cond_true] at hxn
      have hy := ih' hmod
      simp only [testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq] at hy
      have key : (f x).testBit j = ((f (x % 2 ^ n)).testBit j ^^ decide (σ n = j)) := by
        rw [← testBit_two_pow, ← testBit_xor, ← h n n.lt_succ_self, ← hf, ← hxn]
      rw [key]
      by_cases hjn : σ n = j
      · have hfalse : (f (x % 2 ^ n)).testBit j = false := by
          rw [Bool.eq_false_iff, Ne, hy]
          rintro ⟨k, hk, hkj, -, -⟩
          have := hσ (Nat.lt_succ_of_lt hk) n.lt_succ_self (hkj.trans hjn.symm)
          omega
        simpa [hfalse, hjn] using ⟨n, n.lt_succ_self, hjn, hn⟩
      · rw [decide_eq_false hjn, Bool.xor_false, hy]
        refine exists_congr fun i ↦ ⟨fun hi ↦ ⟨Nat.lt_succ_of_lt hi.1, hi.2.1, hi.2.2.2⟩, ?_⟩
        rintro ⟨hi, hij, hxi⟩
        have hne : i ≠ n := fun e ↦ hjn (e ▸ hij)
        exact ⟨by omega, hij, by omega, hxi⟩

/-- **A map that commutes with exclusive or permutes bits as it permutes powers of two.** If `f`
sends `2 ^ i` to `2 ^ σ i` for every `i < n`, with `σ` injective on these `i`, then bit `σ i` of
`f x` is bit `i` of `x`, for `x < 2 ^ n` and `i < n`. -/
theorem testBit_apply_of_map_xor {f : ℕ → ℕ} (hf : ∀ x y, f (x ^^^ y) = f x ^^^ f y) {σ : ℕ → ℕ}
    {n : ℕ} (hσ : Set.InjOn σ (Set.Iio n)) (h : ∀ i < n, f (2 ^ i) = 2 ^ σ i) {x : ℕ}
    (hx : x < 2 ^ n) {i : ℕ} (hi : i < n) : (f x).testBit (σ i) = x.testBit i := by
  rw [Bool.eq_iff_iff, testBit_apply_eq_true_iff_of_map_xor hf hσ h hx]
  constructor
  · rintro ⟨k, hk, hki, hxk⟩
    rwa [← hσ hk hi hki]
  · exact fun hxi ↦ ⟨i, hi, rfl, hxi⟩

/-! ### Bit tests evaluated by the kernel -/

/-- Bit `p` of `m`, read by a shift and a mask applied without notation, is `m.testBit p` as a
natural number. The kernel evaluates the left-hand side in fewer reduction steps than
`Nat.testBit`, which makes it the form to use in terms the kernel evaluates. -/
theorem land_one_shiftRight (m p : ℕ) :
    Nat.land 1 (Nat.shiftRight m p) = (m.testBit p).toNat := by
  rw [Nat.land_eq, Nat.shiftRight_eq', toNat_testBit, one_and_eq_mod_two, shiftRight_eq_div_pow]

/-- Bit `p` of `m`, read by a shift and a mask applied without notation, is zero exactly when
`m.testBit p` is false. -/
theorem beq_land_one_shiftRight_zero (m p : ℕ) :
    Nat.beq (Nat.land 1 (Nat.shiftRight m p)) 0 = !m.testBit p := by
  rw [land_one_shiftRight]
  cases m.testBit p <;> rfl

/-- A bit of an inclusive-or accumulated over the numbers below `n` by `Nat.rec` is set exactly
when it is set in the initial value or in one of the terms. This is `Nat.testBit_foldl_or` for
the form of the accumulation that costs the kernel the fewest reduction steps. -/
theorem testBit_rec_lor (f : ℕ → ℕ) (a n m : ℕ) :
    (Nat.rec (motive := fun _ ↦ ℕ) a (fun j acc ↦ Nat.lor acc (f j)) n).testBit m = true ↔
      a.testBit m = true ∨ ∃ j < n, (f j).testBit m = true := by
  induction n with
  | zero => simp
  | succ n ih =>
    -- unfold one step of the recursion
    change (Nat.lor _ (f n)).testBit m = true ↔ _
    rw [Nat.lor_eq, testBit_or, Bool.or_eq_true, ih, Nat.exists_lt_succ_right, or_assoc]

/-- A bit of a conjunction accumulated over the numbers below `n` by `Nat.rec` is set exactly
when it is set in the initial value and in every term. With the terms `Nat.shiftRight m (g j)`
and the initial value `1`, bit `0` of the result tells whether the bits `g 0, …, g (n - 1)` of
`m` are all set. -/
theorem testBit_rec_land (f : ℕ → ℕ) (a n m : ℕ) :
    (Nat.rec (motive := fun _ ↦ ℕ) a (fun j acc ↦ Nat.land acc (f j)) n).testBit m = true ↔
      a.testBit m = true ∧ ∀ j < n, (f j).testBit m = true := by
  induction n with
  | zero => simp
  | succ n ih =>
    -- unfold one step of the recursion
    change (Nat.land _ (f n)).testBit m = true ↔ _
    rw [Nat.land_eq, testBit_and, Bool.and_eq_true, ih, Nat.forall_lt_succ_right, and_assoc]

end Nat

namespace List

variable {α : Type*}

/-- **The mask of the values of `g` on the list `l`**: the natural number whose set bits are the
numbers `g y` for `y ∈ l` (`List.testBit_bitMask`). It is written with `List.rec` and the operations
`Nat.lor` and `Nat.shiftLeft` themselves, which costs the kernel few reduction steps. -/
@[expose]
def bitMask (g : α → ℕ) (l : List α) : ℕ :=
  List.rec 0 (fun y _ ih ↦ Nat.lor ih (Nat.shiftLeft 1 (g y))) l

@[simp]
theorem bitMask_nil (g : α → ℕ) : bitMask g [] = 0 := by
  rw [bitMask]

@[simp]
theorem bitMask_cons (g : α → ℕ) (y : α) (l : List α) :
    bitMask g (y :: l) = bitMask g l ||| 1 <<< g y := by
  simp only [bitMask, Nat.lor_eq, Nat.shiftLeft_eq']

/-- A bit of the mask of the values of `g` on a list is set exactly when it is one of these
values. -/
@[simp]
theorem testBit_bitMask (g : α → ℕ) (l : List α) (m : ℕ) :
    (bitMask g l).testBit m = true ↔ ∃ y ∈ l, g y = m := by
  induction l with
  | nil => simp
  | cons y l ih => simp [ih, Nat.one_shiftLeft, Nat.testBit_two_pow, or_comm]

end List
