/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Nat.Bit.Field
public import TauCeti.Data.Nat.Bit.Pack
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
* `Nat.repeatDeltaSwaps`: the delta swaps of a list with their masks repeated in many fields.
* `Nat.benesDeltaSwaps`: the list of the delta swaps of a network of the shape of a Beneš network,
  with the masks read from two tables.

## Main results

* `Nat.testBit_deltaSwap`, `Nat.testBit_deltaSwap_of_testBit_add_eq_false`, `Nat.deltaSwap_xor`:
  the bits of a delta swap, the exchange of bits that it performs when no two of the pairs
  overlap, and its compatibility with exclusive or.
* `Nat.testBit_deltaSwaps_of_two_pow`: a composition of delta swaps that sends `2 ^ i` to
  `2 ^ σ i` for every `i < n`, with `σ` injective there, moves bit `i` of every `x < 2 ^ n` to
  bit `σ i`.
* `Nat.bitField_deltaSwaps_repeatDeltaSwaps`: a composition of delta swaps with repeated masks
  acts on each field of a number as the composition itself, if no delta swap reaches beyond a
  field. The number of its steps does not depend on the number of fields.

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
in general. It is written with the binary operations of `ℕ` themselves, so that the kernel
evaluates it in few steps. -/
@[expose]
def deltaSwap (m d x : ℕ) : ℕ :=
  -- `let`, not `Nat.force`: in the order proofs not slower, and large checks take less memory
  let t := Nat.land (Nat.xor (Nat.shiftRight x d) x) m
  Nat.xor (Nat.xor x t) (Nat.shiftLeft t d)

/-- A delta swap in terms of the bitwise operations: with `t = (x >>> d ^^^ x) &&& m`, the mask
of the pairs of bits that differ, it is `x ^^^ t ^^^ t <<< d`. -/
theorem deltaSwap_eq (m d x : ℕ) :
    deltaSwap m d x = x ^^^ ((x >>> d ^^^ x) &&& m) ^^^ ((x >>> d ^^^ x) &&& m) <<< d := by
  simp only [deltaSwap, land_eq, xor_eq, shiftLeft_eq', shiftRight_eq']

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

/-! ### Networks applied to many fields at once -/

/-- If every bit of the mask `m` has its partner at the distance `d` in the same field of width `w`,
then the bit at the distance `d` below a position is not in `m` when it lies in a lower field. -/
private theorem testBit_sub_eq_false_of_lt {w m d i k : ℕ}
    (hm : ∀ {j k : ℕ}, k < w → m.testBit (w * j + k) = true → k + d < w)
    (hkd : k < d) (hdi : d ≤ w * i + k) : m.testBit (w * i + k - d) = false := by
  by_contra hb
  rw [Bool.not_eq_false, ← Nat.div_add_mod (w * i + k - d) w] at hb
  have hw : 0 < w := Nat.pos_of_ne_zero fun h ↦ by
    rw [h, Nat.zero_mul] at hdi
    omega
  have hlt := hm (Nat.mod_lt _ hw) hb
  have hk : k < w := by omega
  have hdm := Nat.div_add_mod (w * i + k - d) w
  -- the position and its partner have the same quotient by `w`
  have hdiv : (w * i + k) / w = (w * i + k - d) / w := by
    rw [show w * i + k = (w * i + k - d) % w + d + w * ((w * i + k - d) / w) by omega,
      Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt hlt, zero_add]
    congr 1
    omega
  rw [Nat.mul_add_div hw, Nat.div_eq_of_lt hk, add_zero] at hdiv
  rw [← hdiv] at hdm
  omega

/-- **A delta swap acts on each field of width `w`** as the delta swap whose mask is this field of
the mask, if no pair of bits that it exchanges reaches beyond a field: `v <<< d < 2 ^ w` for every
field `v` of the mask. -/
theorem bitField_deltaSwap {w m d : ℕ} (h : ∀ j, bitField w m j <<< d < 2 ^ w) (x i : ℕ) :
    bitField w (deltaSwap m d x) i = deltaSwap (bitField w m i) d (bitField w x i) := by
  -- the partner of a bit of the mask lies in the same field
  have hm {j k : ℕ} (hk : k < w) (hb : m.testBit (w * j + k) = true) : k + d < w := by
    by_contra hd
    have := testBit_lt_two_pow ((h j).trans_le (Nat.pow_le_pow_right Nat.two_pos (not_lt.mp hd)))
    simp [testBit_bitField, hk, hb] at this
  refine eq_of_testBit_eq fun k ↦ ?_
  rw [testBit_bitField, testBit_deltaSwap, testBit_deltaSwap]
  simp only [testBit_bitField]
  by_cases hk : k < w
  · have h1 : (((decide (d + k < w) && x.testBit (w * i + (d + k))) ^^ x.testBit (w * i + k)) &&
        m.testBit (w * i + k)) =
          ((x.testBit (d + (w * i + k)) ^^ x.testBit (w * i + k)) && m.testBit (w * i + k)) := by
      cases hb : m.testBit (w * i + k) with
      | false => simp
      | true =>
        have := hm hk hb
        rw [decide_eq_true (by omega : d + k < w), Bool.true_and, Nat.add_left_comm]
    by_cases hd : d ≤ k
    · have e : w * i + k - d = w * i + (k - d) := by omega
      have e' : d + (w * i + (k - d)) = w * i + k := by omega
      have h2 : k - d < w := by omega
      have h3 : d ≤ w * i + k := by omega
      simp [hk, hd, h2, h3, e, e', h1]
    · -- the position `w * i + k - d` lies in a lower field, where its partner lies too
      by_cases hdi : d ≤ w * i + k
      · simp [hk, hd, h1, testBit_sub_eq_false_of_lt hm (not_le.mp hd) hdi]
      · simp [hk, hd, h1, hdi]
  · have h2 : d ≤ k → (decide (k - d < w) && m.testBit (w * i + (k - d))) = false := fun hd ↦ by
      by_contra hb
      rw [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hb
      have := hm hb.1 hb.2
      omega
    by_cases hd : d ≤ k
    · simp [hk, h2 hd]
    · simp [hk, hd]

/-- The delta swaps of the list `l` with their masks repeated in `r` fields of width `w`: a mask is
multiplied by the number whose `r` fields are `1`. Applied to a number with `r` fields, they apply
`l` to each field (`Nat.bitField_deltaSwaps_repeatDeltaSwaps`). -/
@[expose]
def repeatDeltaSwaps (w r : ℕ) (l : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  l.map fun p ↦ (Nat.mul (packRow w (fun _ ↦ 1) r) p.1, p.2)

@[simp]
theorem repeatDeltaSwaps_nil (w r : ℕ) : repeatDeltaSwaps w r [] = [] :=
  (rfl)

@[simp]
theorem repeatDeltaSwaps_cons (w r : ℕ) (p : ℕ × ℕ) (l : List (ℕ × ℕ)) :
    repeatDeltaSwaps w r (p :: l) =
      (packRow w (fun _ ↦ 1) r * p.1, p.2) :: repeatDeltaSwaps w r l :=
  (rfl)

@[simp]
theorem length_repeatDeltaSwaps (w r : ℕ) (l : List (ℕ × ℕ)) :
    (repeatDeltaSwaps w r l).length = l.length :=
  List.length_map ..

/-- **A network applied to many fields at once.** If no delta swap of `l` exchanges bits beyond the
first `w`, that is, if `m <<< d < 2 ^ w` for each mask `m` and its distance `d`, then the delta
swaps `Nat.repeatDeltaSwaps w r l` apply `l` to each of the first `r` fields of width `w`. -/
theorem bitField_deltaSwaps_repeatDeltaSwaps {w r i : ℕ} {l : List (ℕ × ℕ)}
    (hl : ∀ p ∈ l, p.1 <<< p.2 < 2 ^ w) (hi : i < r) (x : ℕ) :
    bitField w (deltaSwaps (repeatDeltaSwaps w r l) x) i = deltaSwaps l (bitField w x i) := by
  induction l generalizing x with
  | nil => rfl
  | cons p l ih =>
    have hp := hl p List.mem_cons_self
    have hf := bitField_packRow_one_mul ((Nat.le_shiftLeft ..).trans_lt hp) r
    have h := bitField_deltaSwap (w := w) (m := packRow w (fun _ ↦ 1) r * p.1) (d := p.2)
      (fun j ↦ by rw [hf]; split <;> simp [hp, Nat.two_pow_pos]) x i
    rw [hf, ite_eq_left hi] at h
    rw [repeatDeltaSwaps_cons, deltaSwaps_cons, deltaSwaps_cons, ← h,
      ih fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)]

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
