/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Set.Defs
public import TauCeti.Data.Nat.BitField

/-!
# Delta swaps: permuting the bits of a natural number

A natural number used as a bit mask stands for a set of positions. To apply a permutation `σ` of
the positions to such a set one bit at a time costs one step for every position. A *delta swap*
`Nat.deltaSwap m d x` instead exchanges, in three shifts and a few bitwise operations, the bits
`i` and `i + d` of `x` for all the positions `i` set in the mask `m` at once, and a permutation of
`2 ^ k` positions is a composition of `2 * k - 1` delta swaps (a Beneš network), which
`Nat.deltaSwaps` applies one after another.

No property of the masks is needed to use such a network. A delta swap commutes with exclusive
or, and a map `f` with that property is determined by its values at the powers of two: if
`f (2 ^ i) = 2 ^ σ i` for all `i < n`, with `σ` injective there, then bit `σ i` of `f x` is bit
`i` of `x` for every `x < 2 ^ n` (`Nat.testBit_apply_of_map_xor`). So a network is known to move
the bits as `σ` does as soon as it has been evaluated at the `n` powers of two
(`Nat.testBit_deltaSwaps_of_two_pow`).

## Main definitions

* `Nat.deltaSwap`: the exchange of the bits `i` and `i + d` for the positions `i` of a mask.
* `Nat.deltaSwaps`: the composition of a list of delta swaps.

## Main results

* `Nat.testBit_apply_eq_true_iff_of_map_xor`, `Nat.testBit_apply_of_map_xor`: the bits of the
  value of a map that commutes with exclusive or and sends powers of two to powers of two.
* `Nat.testBit_deltaSwap`, `Nat.testBit_deltaSwap_of_testBit_add_eq_false`, `Nat.deltaSwap_xor`:
  the bits of a delta swap, the exchange of bits that it performs, and its compatibility with
  exclusive or.
* `Nat.testBit_deltaSwaps_of_two_pow`: a composition of delta swaps that sends `2 ^ i` to
  `2 ^ σ i` moves bit `i` to bit `σ i`.

## References

* D. E. Knuth, *The Art of Computer Programming*, Volume 4A, Addison-Wesley, 2011, §7.1.3, for
  delta swaps and for the permutation networks built from them.
-/

public section

namespace Nat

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

/-! ### Delta swaps -/

/-- **The delta swap of `x` with mask `m` and distance `d`**: for every position `i` set in `m`,
the bits `i` and `i + d` of `x` are exchanged, provided that no two of these pairs of positions
overlap (`Nat.testBit_deltaSwap_of_testBit_add_eq_false`); `Nat.testBit_deltaSwap` gives the bits
in general. It is written with the binary operations of `ℕ` themselves and with `Nat.force`, so
that the kernel evaluates it in few steps. -/
@[expose]
def deltaSwap (m d x : ℕ) : ℕ :=
  force (Nat.land (Nat.xor (Nat.shiftRight x d) x) m) fun t ↦
    Nat.xor (Nat.xor x t) (Nat.shiftLeft t d)

/-- A delta swap in terms of the bitwise operations: with `t = (x >>> d ^^^ x) &&& m`, the mask
of the pairs of bits that differ, it is `x ^^^ t ^^^ t <<< d`. -/
theorem deltaSwap_eq (m d x : ℕ) :
    deltaSwap m d x = x ^^^ ((x >>> d ^^^ x) &&& m) ^^^ ((x >>> d ^^^ x) &&& m) <<< d := by
  rw [deltaSwap, force_eq]
  rfl

/-- The bits of a delta swap: bit `i` of `x` is flipped when `i` is in the mask and differs from
bit `i + d`, and when `i - d` is in the mask and bit `i - d` differs from bit `i`. -/
theorem testBit_deltaSwap (m d x i : ℕ) :
    (deltaSwap m d x).testBit i =
      (x.testBit i ^^ ((x.testBit (d + i) ^^ x.testBit i) && m.testBit i) ^^
        (decide (d ≤ i) &&
          ((x.testBit (d + (i - d)) ^^ x.testBit (i - d)) && m.testBit (i - d)))) := by
  simp only [deltaSwap_eq, testBit_xor, testBit_and, testBit_shiftRight, testBit_shiftLeft,
    ge_iff_le]

/-- **A delta swap exchanges bits.** If no position `i + d` with `i` in the mask `m` is itself in
`m`, the delta swap with mask `m` and distance `d` exchanges the bits `i` and `i + d` for every
`i` in `m`, and keeps the other bits. -/
theorem testBit_deltaSwap_of_testBit_add_eq_false {m d : ℕ}
    (h : ∀ i, m.testBit i = true → m.testBit (i + d) = false) (x i : ℕ) :
    (deltaSwap m d x).testBit i =
      x.testBit (if m.testBit i = true then i + d
        else if d ≤ i ∧ m.testBit (i - d) = true then i - d else i) := by
  have hxor (a b : Bool) : (a ^^ (b ^^ a)) = b := by cases a <;> cases b <;> rfl
  rw [testBit_deltaSwap, Nat.add_comm d i]
  by_cases hdi : d ≤ i
  · have h' := h (i - d)
    rw [Nat.sub_add_cancel hdi] at h'
    rw [Nat.add_sub_cancel' hdi]
    cases hm : m.testBit i <;> cases hm' : m.testBit (i - d)
    · simp [hdi]
    · simp [hdi]
    · simp [hdi, hxor]
    · simp [h' hm'] at hm
  · cases hm : m.testBit i <;> simp [hdi, hxor]

/-- A delta swap commutes with exclusive or. -/
theorem deltaSwap_xor (m d x y : ℕ) :
    deltaSwap m d (x ^^^ y) = deltaSwap m d x ^^^ deltaSwap m d y := by
  refine eq_of_testBit_eq fun i ↦ ?_
  simp only [testBit_deltaSwap, testBit_xor]
  generalize x.testBit i = a, x.testBit (d + i) = b, x.testBit (d + (i - d)) = c,
    x.testBit (i - d) = e, y.testBit i = a', y.testBit (d + i) = b', y.testBit (d + (i - d)) = c',
    y.testBit (i - d) = e', m.testBit i = u, m.testBit (i - d) = v, decide (d ≤ i) = w
  revert a b c e a' b' c' e' u v w
  decide

/-- **The composition of the delta swaps of a list** of pairs of a mask and a distance, the
first entry of the list being applied first. -/
@[expose]
def deltaSwaps (l : List (ℕ × ℕ)) (x : ℕ) : ℕ :=
  l.foldl (fun y p ↦ deltaSwap p.1 p.2 y) x

@[simp]
theorem deltaSwaps_nil (x : ℕ) : deltaSwaps [] x = x :=
  (rfl)

@[simp]
theorem deltaSwaps_cons (p : ℕ × ℕ) (l : List (ℕ × ℕ)) (x : ℕ) :
    deltaSwaps (p :: l) x = deltaSwaps l (deltaSwap p.1 p.2 x) :=
  (rfl)

/-- A composition of delta swaps commutes with exclusive or. -/
theorem deltaSwaps_xor (l : List (ℕ × ℕ)) (x y : ℕ) :
    deltaSwaps l (x ^^^ y) = deltaSwaps l x ^^^ deltaSwaps l y := by
  induction l generalizing x y with
  | nil => simp
  | cons p l ih => rw [deltaSwaps_cons, deltaSwap_xor, ih, deltaSwaps_cons, deltaSwaps_cons]

/-- **A composition of delta swaps that permutes the powers of two permutes the bits.** If it
sends `2 ^ i` to `2 ^ σ i` for every `i < n`, with `σ` injective on these `i`, then it moves bit
`i` of every `x < 2 ^ n` to bit `σ i`. -/
theorem testBit_deltaSwaps_of_two_pow {l : List (ℕ × ℕ)} {σ : ℕ → ℕ} {n : ℕ}
    (hσ : Set.InjOn σ (Set.Iio n)) (h : ∀ i < n, deltaSwaps l (2 ^ i) = 2 ^ σ i) {x : ℕ}
    (hx : x < 2 ^ n) {i : ℕ} (hi : i < n) : (deltaSwaps l x).testBit (σ i) = x.testBit i :=
  testBit_apply_of_map_xor (deltaSwaps_xor l) hσ h hx hi

end Nat
