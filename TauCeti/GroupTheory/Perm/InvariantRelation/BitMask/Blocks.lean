/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Nat.Bit.Blocks
public import TauCeti.GroupTheory.Perm.InvariantRelation.BitMask

/-!
# Checking relations kept as bit masks on many rows at once

A relation on the points `0, …, n - 1` is kept as the function `row : ℕ → ℕ` that gives the bit
mask of the points related to a point, as in
`TauCeti/GroupTheory/Perm/InvariantRelation/BitMask.lean`. That file has the check
`TauCeti.bitRowCheck`, that a permutation carried out on masks by a composition of delta swaps
preserves the relation, and the walk `TauCeti.bitRowWalk`, which computes the rows. For a few
thousand points most of the steps of both are the delta swaps, which are applied to the rows one at
a time.

This file does the same work on blocks of rows. The rows of a block are the fields of one number,
and the delta swaps, with their masks repeated in every field (`Nat.repeatDeltaSwaps`), act on all
of them at once.

## Main declarations

* `TauCeti.bitRowBlocksCheck`, `TauCeti.testBit_bitRow_apply_apply_of_bitRowBlocksCheck`: if the
  rows are masks of `n` bits and this check holds, the permutation preserves the relation. The check
  does not include the condition on the rows, which has to be proved separately.
* `TauCeti.bitRowBlocksCheck_eq_true_iff`, `TauCeti.bitRowBlockCheck_eq_true_iff`: the bounds and
  the equations between packed numbers that the check consists of.
* `TauCeti.bitRowBlocksWalk`, `TauCeti.bitRowBlocksWalkRow`: the rows of the points of an orbit,
  computed by the kernel from the row of one point.

## Which check to use

`TauCeti.bitRowCheck` is run at every point and has no parameters besides the rows, the delta swaps
and the permutation. The check of this file takes fewer steps when there are many points. It has
three more parameters.

* The width `w` of the fields. It is at least `n`, and the delta swaps exchange bits among the first
  `w` only. For a network `Nat.benesDeltaSwaps k` take `w = 2 ^ k`, provided that the two bits of
  every pair that one of its delta swaps exchanges lie below `2 ^ k`.
* The numbers `r` and `m`, for blocks of `r * m` rows. `Nat.packRows w r m` writes a block in two
  stages, `m` parts of `r` fields each, so that most of its partial results are much smaller than
  the block. The partial results take the least room when `r` and `m` are equal. Larger blocks take
  fewer steps, but their numbers need more memory. The order proofs of `Fi₂₂` and `Ru`, with `3510`
  and `4060` points, use `r = m = 8`.

The check includes the conditions on these parameters, but not that the rows are masks of `n` bits,
which both checks need. The choice of the walk is independent of the choice of the check.
-/

public section

namespace TauCeti

variable {n : ℕ} {row : ℕ → ℕ} {g : Equiv.Perm (Fin n)}

/-! ### The check -/

/-- The check, for the block `c` of `r * m` points, of one equation between packed numbers
(`TauCeti.bitRowBlockCheck_eq_true_iff`). The values of `f` at the points `r * m * c + j`, for
`j < r * m`, become the fields of width `w` of one number, and the delta swaps of `l`, with their
masks repeated in every field (`Nat.repeatDeltaSwaps`), are applied to it. The result has to be the
number whose fields are the values of `f` at the images of these points under the permutation `g`.
Numbers from `n` on stand for the points that they are congruent to modulo `n`.

The equation says that `l` sends the value of `f` at every point `x` of the block to its value at
`g x` (`TauCeti.deltaSwaps_apply_of_bitRowBlockCheck`) under three conditions, which this check does
not include: the block is not empty, that is, `0 < r * m`; the values of `f` are below `2 ^ w`; and
`p <<< d < 2 ^ w` for every mask `p` and its distance `d` in `l`. The check
`TauCeti.bitRowBlocksCheck` of all the blocks includes the first and the third. The body is exposed
so that the kernel can evaluate the check in importing modules. -/
@[expose] def bitRowBlockCheck [NeZero n] (f : ℕ → ℕ) (w r m : ℕ) (l : List (ℕ × ℕ))
    (g : Equiv.Perm (Fin n)) (c : ℕ) : Bool :=
  Nat.force (Nat.mul (Nat.mul r m) c) fun o ↦
    Nat.beq
      (Nat.deltaSwaps (Nat.repeatDeltaSwaps w (Nat.mul r m) l)
        (Nat.packRows w r m fun j ↦ f (Fin.ofNat n (Nat.add o j) : Fin n)))
      (Nat.packRows w r m fun j ↦ f (g (Fin.ofNat n (Nat.add o j)) : Fin n))

/-- The check of a block is the equation between the two packed numbers. -/
theorem bitRowBlockCheck_eq_true_iff [NeZero n] {f : ℕ → ℕ} {w r m : ℕ} {l : List (ℕ × ℕ)}
    {c : ℕ} :
    bitRowBlockCheck f w r m l g c = true ↔
      Nat.deltaSwaps (Nat.repeatDeltaSwaps w (r * m) l)
          (Nat.packRows w r m fun j ↦ f (Fin.ofNat n (r * m * c + j) : Fin n)) =
        Nat.packRows w r m fun j ↦ f (g (Fin.ofNat n (r * m * c + j)) : Fin n) := by
  rw [bitRowBlockCheck, Nat.force_eq, Nat.beq_eq]
  simp only [Nat.mul_eq, Nat.add_eq]

/-- **What the check of a block says.** Let the blocks be not empty, `0 < r * m`, let the values of
`f` at the points be below `2 ^ w`, and let `p.1 <<< p.2 < 2 ^ w` for every mask `p.1` and its
distance `p.2` in `l`, so that no delta swap reaches beyond a field. If then the check
`TauCeti.bitRowBlockCheck`, which does not include these conditions, holds for the block of the
point `x`, the delta swaps send the value of `f` at `x` to its value at the image of `x`. -/
theorem deltaSwaps_apply_of_bitRowBlockCheck [NeZero n] {w r m : ℕ} (hrm : 0 < r * m)
    {f : ℕ → ℕ} (hf : ∀ x : Fin n, f x < 2 ^ w) {l : List (ℕ × ℕ)}
    (hl : ∀ p ∈ l, p.1 <<< p.2 < 2 ^ w) (x : Fin n)
    (h : bitRowBlockCheck f w r m l g (x / (r * m)) = true) :
    Nat.deltaSwaps l (f x) = f (g x) := by
  have hj : (x : ℕ) % (r * m) < r * m := Nat.mod_lt _ hrm
  -- compare the field of `x` on the two sides
  have h' := congrArg (Nat.bitField w · (x % (r * m))) (bitRowBlockCheck_eq_true_iff.mp h)
  rw [Nat.bitField_deltaSwaps_repeatDeltaSwaps hl hj,
    Nat.bitField_packRows (fun _ _ ↦ hf _) hj, Nat.bitField_packRows (fun _ _ ↦ hf _) hj] at h'
  simpa only [Nat.div_add_mod, Fin.ofNat_val_eq_self] using h'

/-- The check, on blocks of `r * m` points, of the composition `l` of delta swaps against the
permutation `g`. It consists of the bounds that the blocks are not empty, that `n ≤ w`, and that the
delta swaps exchange bits among the first `w` only, and of the equations
`TauCeti.bitRowBlockCheck` for the bits of the points and for the rows, where the delta swaps are
applied to `r * m` masks at once, as fields of width `w` of one number.

The check does not include that the rows are masks of `n` bits; this has to be proved separately.
For such rows the check says that `l` sends the bit of every point to the bit of its image under
`g`, and the row of every point to the row of its image, so that `g` preserves the relation
(`TauCeti.testBit_bitRow_apply_apply_of_bitRowBlocksCheck`). The body is exposed so that the kernel
can evaluate the check in importing modules. -/
@[expose] def bitRowBlocksCheck [NeZero n] (row : ℕ → ℕ) (w r m : ℕ) (l : List (ℕ × ℕ))
    (g : Equiv.Perm (Fin n)) : Bool :=
  Nat.blt 0 (r * m) && Nat.ble n w && (l.all fun p ↦ Nat.blt (Nat.shiftLeft p.1 p.2) (2 ^ w)) &&
    (List.range (n / (r * m) + 1)).all fun c ↦
      bitRowBlockCheck (fun x ↦ Nat.shiftLeft 1 x) w r m l g c && bitRowBlockCheck row w r m l g c

/-- The check holds when its parameters satisfy the bounds, and the check of each block
(`TauCeti.bitRowBlockCheck`) holds for the bits of the points and for the rows. -/
theorem bitRowBlocksCheck_eq_true_iff [NeZero n] {w r m : ℕ} {l : List (ℕ × ℕ)} :
    bitRowBlocksCheck row w r m l g = true ↔
      0 < r * m ∧ n ≤ w ∧ (∀ p ∈ l, p.1 <<< p.2 < 2 ^ w) ∧
        ∀ c ≤ n / (r * m), bitRowBlockCheck (fun x ↦ 2 ^ x) w r m l g c = true ∧
          bitRowBlockCheck row w r m l g c = true := by
  simp only [bitRowBlocksCheck, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq, Nat.blt_eq,
    Nat.shiftLeft_eq', Nat.one_shiftLeft, List.mem_range, Nat.lt_succ_iff, and_assoc]

/-- **A permutation preserves a relation kept as bit masks** of `n` bits when the check
`TauCeti.bitRowBlocksCheck` holds: the form of `TauCeti.testBit_bitRow_apply_apply_of_deltaSwaps`
that the kernel evaluates on blocks of rows. -/
theorem testBit_bitRow_apply_apply_of_bitRowBlocksCheck [NeZero n] {w r m : ℕ}
    {l : List (ℕ × ℕ)} (hrow : ∀ x : Fin n, row x < 2 ^ n)
    (h : bitRowBlocksCheck row w r m l g = true) (x y : Fin n) :
    (row (g x)).testBit (g y) = (row x).testBit y := by
  obtain ⟨hrm, hn, hl, h⟩ := bitRowBlocksCheck_eq_true_iff.mp h
  have hx (x : Fin n) := h (x / (r * m)) (Nat.div_le_div_right x.isLt.le)
  have hw : 2 ^ n ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hn
  exact testBit_bitRow_apply_apply_of_deltaSwaps hrow
    (fun x ↦ deltaSwaps_apply_of_bitRowBlockCheck hrm (f := fun x ↦ 2 ^ x)
      (fun x ↦ (Nat.pow_lt_pow_right Nat.one_lt_two x.isLt).trans_le hw) hl x (hx x).1)
    (fun x ↦ deltaSwaps_apply_of_bitRowBlockCheck hrm (fun x ↦ (hrow x).trans_le hw) hl x
      (hx x).2) x y

/-! ### Rows computed by a walk -/

/-- The walk that computes blocks of `r * m` rows, as fields of width `w`, from the blocks in a
list. In every step the entries `src (r * m * j + i)` of the blocks found so far (`Nat.readBlocks`),
for `i < r * m`, form a new block, where `j` is the number of the step; the delta swaps `la`, or
`lb` if `gen j` is zero, are applied to it, and it is put in front of the list
(`TauCeti.bitRowBlocksWalk_succ`). So the entries are counted from the newest block on, and the
number of an entry changes with every step. For rows in fields, `la` and `lb` are the delta swaps of
two permutations with repeated masks (`Nat.repeatDeltaSwaps`). The last three arguments are the
number of steps, the number of the first step and the first list of blocks. Every block passes
through `Nat.force`, so that the kernel evaluates it before the next step. As for
`TauCeti.bitRowWalk`, nothing is proved about the rows it produces: they are the definition of the
relation, and a check is then run on them. The body is exposed so that the kernel can evaluate the
walk in importing modules. -/
@[expose] def bitRowBlocksWalk (src gen : ℕ → ℕ) (w r m : ℕ) (la lb : List (ℕ × ℕ)) :
    ℕ → ℕ → List ℕ → List ℕ
  | 0, _, blocks => blocks
  | k + 1, j, blocks =>
    Nat.force (Nat.mul (Nat.mul r m) j) fun o ↦
      Nat.force (Nat.deltaSwaps (bif Nat.beq (gen j) 0 then lb else la)
        (Nat.packRows w r m fun i ↦
          Nat.readBlocks w (Nat.mul r m) blocks (src (Nat.add o i)))) fun b ↦
        bitRowBlocksWalk src gen w r m la lb k (Nat.succ j) (b :: blocks)

@[simp]
theorem bitRowBlocksWalk_zero (src gen : ℕ → ℕ) (w r m : ℕ) (la lb : List (ℕ × ℕ)) (j : ℕ)
    (blocks : List ℕ) : bitRowBlocksWalk src gen w r m la lb 0 j blocks = blocks := by
  rw [bitRowBlocksWalk]

/-- The first step of the walk puts a new block in front of the list. -/
@[simp]
theorem bitRowBlocksWalk_succ (src gen : ℕ → ℕ) (w r m : ℕ) (la lb : List (ℕ × ℕ)) (k j : ℕ)
    (blocks : List ℕ) :
    bitRowBlocksWalk src gen w r m la lb (k + 1) j blocks =
      bitRowBlocksWalk src gen w r m la lb k (j + 1)
        (Nat.deltaSwaps (if gen j = 0 then lb else la)
          (Nat.packRows w r m fun i ↦ Nat.readBlocks w (r * m) blocks (src (r * m * j + i))) ::
            blocks) := by
  rw [bitRowBlocksWalk, Nat.force_eq, Nat.force_eq]
  simp only [Nat.mul_eq, Nat.add_eq, Nat.succ_eq_add_one, Bool.cond_eq_ite, Nat.beq_eq]

@[simp]
theorem length_bitRowBlocksWalk (src gen : ℕ → ℕ) (w r m : ℕ) (la lb : List (ℕ × ℕ)) (k j : ℕ)
    (blocks : List ℕ) :
    (bitRowBlocksWalk src gen w r m la lb k j blocks).length = k + blocks.length := by
  induction k generalizing j blocks with
  | zero => simp
  | succ k ih =>
    rw [bitRowBlocksWalk_succ, ih, List.length_cons]
    omega

/-- The row of the point `x` among the blocks of `c` rows computed by `TauCeti.bitRowBlocksWalk`, as
a mask of `n` bits: the entry `pos x` of the blocks (`Nat.readBlocks`), without the bits from `n` on
(`TauCeti.bitRowBlocksWalkRow_eq`). Here `c` is the size `r * m` of a whole block, and the entries
are counted from the front of the list, where the newest block is. The case distinction on `x` made
by `Nat.force` keeps the walk from being evaluated before `x` is a numeral. The body is exposed so
that the kernel can evaluate the row in importing modules. -/
@[expose] def bitRowBlocksWalkRow (pos : ℕ → ℕ) (n w c : ℕ) (blocks : List ℕ) (x : ℕ) : ℕ :=
  Nat.force x fun x ↦
    Nat.land (Nat.readBlocks w c blocks (pos x)) (Nat.sub (Nat.shiftLeft 1 n) 1)

theorem bitRowBlocksWalkRow_eq (pos : ℕ → ℕ) (n w c : ℕ) (blocks : List ℕ) (x : ℕ) :
    bitRowBlocksWalkRow pos n w c blocks x = Nat.readBlocks w c blocks (pos x) % 2 ^ n := by
  rw [bitRowBlocksWalkRow, Nat.force_eq, Nat.land_eq, Nat.sub_eq, Nat.shiftLeft_eq',
    Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]

/-- The rows read by `TauCeti.bitRowBlocksWalkRow` are bit masks of `n` bits. -/
theorem bitRowBlocksWalkRow_lt (pos : ℕ → ℕ) (n w c : ℕ) (blocks : List ℕ) (x : ℕ) :
    bitRowBlocksWalkRow pos n w c blocks x < 2 ^ n := by
  rw [bitRowBlocksWalkRow_eq]
  exact Nat.mod_lt _ (Nat.two_pow_pos n)

end TauCeti
