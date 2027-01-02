/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Nat.Bit.Field
public import TauCeti.Data.Nat.Bitwise

/-!
# Delta swaps: permuting the bits of a natural number

A natural number used as a bit mask stands for a set of positions. To apply a permutation `σ` of
the positions to such a set one bit at a time costs one step for every position. A *delta swap*
`Nat.deltaSwap m d x` instead works on all the positions `i` set in the mask `m` at once, in two
shifts and a few bitwise operations: it flips the bits `i` and `i + d` of `x` when they differ, a
bit that is flipped twice being unchanged (`Nat.testBit_deltaSwap`). If no two of the pairs `i`,
`i + d` overlap, that is, if `i + d` is not in `m` when `i` is, this exchanges the bits `i` and
`i + d` for every `i` in `m` (`Nat.testBit_deltaSwap_of_testBit_add_eq_false`); for other masks a
delta swap need not permute the bits. A permutation of `2 ^ k` positions is a composition of
`2 * k - 1` delta swaps with such masks (a Beneš network), which `Nat.deltaSwaps` applies one after
another.

No property of the masks is needed to use such a network. A delta swap commutes with exclusive
or, whatever its mask, and a map `f` with that property is determined by its values at the powers
of two: if `f (2 ^ i) = 2 ^ σ i` for all `i < n`, with `σ` injective there, then bit `σ i` of
`f x` is bit `i` of `x` for every `x < 2 ^ n` (`Nat.testBit_apply_of_map_xor`). So a network is
known to move the bits as `σ` does as soon as it has been evaluated at the `n` powers of two
(`Nat.testBit_deltaSwaps_of_two_pow`).

## Main definitions

* `Nat.deltaSwap`: the map flipping the bits `i` and `i + d` that differ, for the positions `i` of
  a mask, where two flips of one bit cancel; it exchanges these bits when no two of the pairs `i`,
  `i + d` overlap.
* `Nat.deltaSwaps`: the composition of a list of delta swaps.
* `Nat.benesDeltaSwaps`: the list of the delta swaps of a network of the shape of a Beneš network,
  with the masks read from two tables.

## Main results

* `Nat.testBit_deltaSwap`, `Nat.testBit_deltaSwap_of_testBit_add_eq_false`, `Nat.deltaSwap_xor`:
  the bits of a delta swap, the exchange of bits that it performs when no two of the pairs
  overlap, and its compatibility with exclusive or.
* `Nat.testBit_deltaSwaps_of_two_pow`: a composition of delta swaps that sends `2 ^ i` to
  `2 ^ σ i` for every `i < n`, with `σ` injective there, moves bit `i` of every `x < 2 ^ n` to
  bit `σ i`.

## References

* D. E. Knuth, *The Art of Computer Programming*, Volume 4A, Addison-Wesley, 2011, §7.1.3, for
  delta swaps and for the permutation networks built from them.
-/

public section

namespace Nat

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
  simp only [land_eq, xor_eq, shiftLeft_eq', shiftRight_eq']

/-- The bits of a delta swap: bit `i` of `x` is flipped when `i` is in the mask and differs from
bit `i + d`, and, for `d ≤ i`, when `i - d` is in the mask and bit `i - d` differs from bit `i`;
the two flips cancel when both apply. -/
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

/-! ### Networks read from tables -/

/-- **The delta swaps of a network of the shape of a Beneš network on `2 ^ k` positions**, with
the masks read from two tables: `k` delta swaps at the distances `2 ^ (k - 1), …, 2, 1`, whose
masks are the fields `0, …, k - 1` of width `2 ^ k` of `lo`, followed by `k - 1` delta swaps at
the distances `2, 4, …, 2 ^ (k - 1)`, whose masks are the fields `0, …, k - 2` of width `2 ^ k`
of `hi`. Nothing is assumed about the masks; what the network does to the bits is found by
`Nat.testBit_deltaSwaps_of_two_pow`. The body is exposed so that the kernel can evaluate the
network in importing modules. -/
@[expose]
def benesDeltaSwaps (k lo hi : ℕ) : List (ℕ × ℕ) :=
  (List.range k).map (fun j ↦ (readField (2 ^ k) lo j, 2 ^ (k - 1 - j))) ++
    (List.range (k - 1)).map fun j ↦ (readField (2 ^ k) hi j, 2 ^ (j + 1))

/-- A network of the shape of a Beneš network on `2 ^ k` positions has `k + (k - 1)` delta
swaps. -/
@[simp]
theorem length_benesDeltaSwaps (k lo hi : ℕ) : (benesDeltaSwaps k lo hi).length = k + (k - 1) := by
  rw [benesDeltaSwaps, List.length_append, List.length_map, List.length_map, List.length_range,
    List.length_range]

end Nat
