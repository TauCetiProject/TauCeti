/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.Tits.PermutationModel
public import TauCeti.GroupTheory.GroupAction.Stabilizer.Chain
import TauCeti.Data.Nat.Bitwise
import TauCeti.Data.Set.Card
import TauCeti.GroupTheory.GroupAction.Closure
import TauCeti.GroupTheory.GroupAction.Orbit.Basic

/-!
# The order of the Tits group model

The ATLAS permutation model `TauCeti.TitsGroup` of the Tits group `²F₄(2)′` on `1600` points has
order `17971200 = 2¹¹ · 3³ · 5² · 13` (`TauCeti.card_titsGroup`). The proof computes a base and
its basic orbits: along the points `0, 64, 4` the stabilizer chain of the model has basic orbits
of lengths `1600`, `312` and `36`, and only the identity fixes all three points, so the order is
`1600 * 312 * 36` by the order formula `Subgroup.prod_ncard_orbit_stabilizerChain_eq_card`. In
particular the stabilizer of every point has order `11232`, the order of `L₃(3):2`
(`TauCeti.TitsGroup.card_stabilizer`).

## The certificate

*Lower bounds.* For the second and the third basic orbit, two explicit words in the generators
fix the earlier base points, and a table of ranks decreases along one of them at every point of
the orbit other than the base point (`MulAction.subset_orbit_closure_of_forall_exists_lt`).

*Upper bounds.* The stabilizer of `0` has an orbit of length `312`. Moving it around gives a
graph of valency `312` on the points that the whole group preserves. The file stores a table
of `1600` lists of `312` neighbours, which the kernel computes from the list at `0` by
transporting it along the generators. The kernel checks three things about this table
(`checkRow_all`): no list has a repeated entry, so every point has exactly `312` neighbours; the
two generators map the neighbours of each point into the neighbours of its image, and hence onto
them, both sets having `312` elements; and `64` is a neighbour of `0`. Only these checks are
used, not the way the table was produced. A permutation in the group that fixes `0` therefore
preserves the set of neighbours of `0`, which contains `64` and has `312` elements, so the second
orbit has at most `312` points.

For the other two levels every point gets a number, its colour, that the elements of the group
fixing the base points so far preserve. The first colour of a point is its pattern of equalities
and adjacencies to those base points. From a colouring a new one is computed: three times the
colour of the point plus the sum, over its neighbours, of a fixed function of their colours,
reduced modulo `1048573`. Such a number is determined by the colour of the point and the colours
of its neighbours, but it need not determine them: different inputs may give the same number.
The certificate uses only that the group elements in question preserve these colours, and what
the kernel checks about their values. With `0` and `64` fixed, the kernel checks that every
point having the colour of `4` in two colourings, the one computed from the patterns and a
second one computed from that with another function, is one of the `36` points reached by the
explicit words. With `0`, `64` and `4` fixed, seven points have a colour that no other point
has, so they are fixed as well. A last number is computed from the colour of a point and its
pattern of equalities and adjacencies to these seven points, and the kernel checks that it takes
`1600` different values on the `1600` points, so every point is fixed.

The tables are numbers read as arrays of bit fields, with `Nat.readField` and
`Nat.packBitFields`. The loops evaluated by the kernel are written with the binary operations of
`ℕ` and with recursors, which the kernel reduces directly on binary representations. The loops
that read the table of neighbour lists (`maskRow`, `testRow`, `sumRow`) are each related once to
an ordinary list function, and the mathematical argument only uses those list functions. The
loops that produce that table (`mapRow`, `pushStep`, `buildRows`) have no such description: the
table is validated by the kernel check `checkRow_all`, and nothing else about it is used. The
tables and loops of this file are private proof data.

## Main declarations

* `TauCeti.TitsGroup.basePoint`: the base `0, 64, 4`.
* `TauCeti.TitsGroup.ncard_orbit_stabilizerChain_zero`,
  `TauCeti.TitsGroup.ncard_orbit_stabilizerChain_one`,
  `TauCeti.TitsGroup.ncard_orbit_stabilizerChain_two`: the basic orbits have lengths `1600`,
  `312` and `36`.
* `TauCeti.TitsGroup.stabilizerChain_three_eq_bot`: the three points form a base.
* `TauCeti.card_titsGroup`: the model has order `17971200`.
* `TauCeti.TitsGroup.card_stabilizer`: every point stabilizer has order `11232`.
* `TauCeti.TitsGroup.card_stabilizerChain_one`: the stabilizer of the first base point, as a
  member of the stabilizer chain, has order `11232`.

## References

* R. A. Wilson, R. A. Parker, J. N. Bray et al., *ATLAS of Finite Group Representations*,
  version 3, representation `TF42G1-p1600B0`, <https://brauer.maths.qmul.ac.uk/Atlas/v3/>.
* Á. Seress, *Permutation Group Algorithms*, Cambridge Tracts in Mathematics 152,
  Cambridge University Press, 2003, §4.1 (bases, basic orbits and the order formula).
* B. D. McKay and A. Piperno, *Practical graph isomorphism, II*, J. Symbolic Comput. 60 (2014),
  94–112 (individualisation of points and refinement of colourings).
-/

public section

namespace TauCeti.TitsGroup

open MulAction
open scoped Pointwise
open Nat (readField force)

/-- The points `0, 64, 4`, continued by `0`, along which the stabilizer chain of the Tits group
model is computed. -/
def basePoint : ℕ → Fin 1600
  | 0 => 0
  | 1 => 64
  | 2 => 4
  | _ => 0

@[simp]
theorem basePoint_zero : basePoint 0 = 0 := (rfl)

@[simp]
theorem basePoint_one : basePoint 1 = 64 := (rfl)

@[simp]
theorem basePoint_two : basePoint 2 = 4 := (rfl)

/-- Beyond the three base points the sequence is constantly `0`. -/
@[simp]
theorem basePoint_add_three (n : ℕ) : basePoint (n + 3) = 0 := (rfl)

private theorem apply_basePoint {g : Equiv.Perm (Fin 1600)} {n : ℕ}
    (hg : g ∈ TitsGroup.stabilizerChain basePoint n) {j : ℕ} (hj : j < n) :
    g (basePoint j) = basePoint j :=
  ((Subgroup.mem_stabilizerChain_iff _ _).mp hg).2 j hj

/-! ### Bit tables evaluated by the kernel

The definitions of this section are evaluated by the kernel on closed terms. They read fields
with `Nat.readField`, use the binary operations of `ℕ` directly rather than through notation,
and use recursors rather than compiled recursion where a loop runs several hundred thousand
times: this keeps the number of reduction steps, and with it the memory used by the kernel,
within reach. -/

noncomputable section

/-- The table with `1600` fields of width `w` whose field `k` is `f k`. -/
private def pack (w : ℕ) (f : ℕ → ℕ) : ℕ := Nat.packBitFields w f 1600 0

/-- The images under `a`, as a table of twelve-bit fields. -/
private def aTable : ℕ := pack 12 fun k ↦ (a (Fin.ofNat 1600 k)).val

/-- The images under `b`, as a table of twelve-bit fields. -/
private def bTable : ℕ := pack 12 fun k ↦ (b (Fin.ofNat 1600 k)).val

/-! ### The tables of the generators -/

private theorem readField_pack {w : ℕ} {f : ℕ → ℕ} (z : Fin 1600) (hf : f z.val < 2 ^ w) :
    readField w (pack w f) z.val = f z.val := by
  simp only [Nat.readField_eq_bitField, pack, Nat.bitField_packBitFields, z.isLt, hf, and_self,
    ↓reduceIte]

private theorem readField_pack_apply (g : Equiv.Perm (Fin 1600)) (x : Fin 1600) :
    readField 12 (pack 12 fun k ↦ (g (Fin.ofNat 1600 k)).val) x.val = (g x).val := by
  rw [readField_pack _ ((Fin.isLt _).trans (by norm_num)), Fin.ofNat_eq_cast,
    Fin.cast_val_eq_self]

private theorem readField_aTable (x : Fin 1600) : readField 12 aTable x.val = (a x).val :=
  readField_pack_apply a x

private theorem readField_bTable (x : Fin 1600) : readField 12 bTable x.val = (b x).val :=
  readField_pack_apply b x

/-! ### Explicit orbit witnesses

A word is a list over `Fin 2`, in which `0` stands for `a` and `1` for `b`; the product of the
generators it names is its image under `FreeMonoid.lift ![a, b]`. -/

private theorem lift_ofList_mem (w : List (Fin 2)) :
    FreeMonoid.lift ![a, b] (FreeMonoid.ofList w) ∈ TitsGroup := by
  rw [FreeMonoid.lift_ofList]
  apply list_prod_mem
  simp only [List.mem_map]
  rintro _ ⟨i, _, rfl⟩
  fin_cases i
  · exact a_mem
  · exact b_mem

/-- The image of the point `x` under the product of the generators named by the word `w`,
computed on the tables of the generators; see `wordAt_eq`. -/
private def wordAt : List (Fin 2) → ℕ → ℕ
  | [], x => x
  | i :: w, x => readField 12 (if i = 0 then aTable else bTable) (wordAt w x)

private theorem wordAt_eq (w : List (Fin 2)) (x : Fin 1600) :
    wordAt w x.val = (FreeMonoid.lift ![a, b] (FreeMonoid.ofList w) x).val := by
  induction w with
  | nil => rw [wordAt, FreeMonoid.ofList_nil, map_one, Equiv.Perm.one_apply]
  | cons i w ih =>
    rw [wordAt, ih, FreeMonoid.ofList_cons, map_mul, FreeMonoid.lift_eval_of,
      Equiv.Perm.mul_apply]
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte, Matrix.cons_val_zero, readField_aTable]
    · obtain rfl := Fin.eq_one_of_ne_zero i hi
      simp only [hi, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero, readField_bTable]

/-- A descent certificate for a basic orbit: `R` is a table of ranks with four bits per point,
in which a rank below `15` marks a point certified to lie in the orbit of `c`, and `W` is a list
of words fixing the first `n` base points. If every marked point other than `c` has a word of
`W` that lowers its rank, then every marked point lies in the orbit of `c`. Rank `15` certifies
nothing: a point with that rank may or may not lie in the orbit. -/
private theorem subset_orbit_stabilizerChain {n R : ℕ} {W : List (List (Fin 2))} {c : Fin 1600}
    (hfix : ∀ w ∈ W, ∀ j < n, wordAt w (basePoint j).val = (basePoint j).val)
    (hdesc : ∀ k ∈ List.range 1600, Nat.bitField 4 R k < 15 → k ≠ c.val →
      ∃ w ∈ W, Nat.bitField 4 R (wordAt w k) < Nat.bitField 4 R k) :
    {x : Fin 1600 | Nat.bitField 4 R x.val < 15} ⊆
      orbit (TitsGroup.stabilizerChain basePoint n) c := by
  set S : Set (Equiv.Perm (Fin 1600)) :=
    (fun w ↦ FreeMonoid.lift ![a, b] (FreeMonoid.ofList w)) '' {w | w ∈ W}
  have hS : Subgroup.closure S ≤ TitsGroup.stabilizerChain basePoint n := by
    rw [Subgroup.closure_le]
    rintro _ ⟨w, hw, rfl⟩
    exact (Subgroup.mem_stabilizerChain_iff _ _).mpr
      ⟨lift_ofList_mem w, fun j hj ↦ Fin.ext ((wordAt_eq w _).symm.trans (hfix w hw j hj))⟩
  refine (subset_orbit_closure_of_forall_exists_lt (S := S)
    (fun x : Fin 1600 ↦ Nat.bitField 4 R x.val) fun x hx hxc ↦ ?_).trans
    (orbit_subgroup_mono hS c)
  obtain ⟨w, hw, hlt⟩ := hdesc x.val (List.mem_range.mpr x.isLt) hx (Fin.val_ne_of_ne hxc)
  rw [wordAt_eq] at hlt
  exact ⟨_, ⟨w, hw, rfl⟩, hlt.trans hx, hlt⟩

-- Descent ranks for the second basic orbit: `0` at `64`, `15` at the points outside the orbit,
-- and at every other point of the orbit a rank that one of the two words below lowers.
private def rankOne : ℕ :=
  Nat.ofDigits (2 ^ 360) [
    0xfffffffffffffffffffff89fa0ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    0xff66fff89f5687fffff9afff67fffff78ff9ff78f1f56ffffffff8fffffffffff7ffff9fffffffffffffffffff,
    0xfffffffffff9ffffff57ffffffffffff878ffff6fffffff8fffffffffffff56945ff6fffff45fa9fff6f8978ff,
    0xffff7ff8ffff89affff57fff1ffff7fff8a9ff9f8ffffffff3fffff6f7799ff9ff69fff2f5ffff7ff788ff7ff7,
    0xfff4ffffffffffff77ff4ffffff8fffffffff7fff6ff9fffffff75f4fffffff6ff6ffffffff8ff2fff6fffffff,
    0xf8f78f9ffff9ffffffffffffff9ff89f7f23f79fffffff9ffffffff8ffffffffffffffff6ffff8ff8ff8ffffff,
    0xff82fffff78fffffffffffff8affffff6ffffffff45fffffffffff7fff8f8fffffffffffffffffffffff56ff87,
    0xfffff6ffffffffffffffff5664fffff7ffffff73fffafffffffffffffffffff3f7ffffffffff8a7fff7ff8ffff,
    0xf8ffffffffffff34ffffffffff897fffff8f8ffffff5689fffffffffffffff7fffff9ff7f8f6fffffff98fff8f,
    0xfffffffffffff8fffffffff67ffffffffffffffff45ffffff7ffffff9ffff87fffffffffffffffff67fffffff8,
    0xfffffff6fffffffff4ff5ffff8fffff79fffffffffffff9fffffffffff5ffffff67ffffffff9ffffff63fff9ff,
    0x89ffff8faafaffffffffff7ff94ff7ffffffffffffffffffff6fffff8ff9fffffffff9bffff8fffffffffff67f,
    0xffffffffffffff67fffffff5fffffffff67ff67ffff97ffffffffffff5fffff9753fffffff7f4fff9fffffffff,
    0x786f5ff8ff9f6ffffffffff3fffffffffff7ff6fffffff67ff5fff9af6fff86ffffffffffff7ffffffffffffff,
    0x8ff54fffff9fffffffffffff7fffff88f9ffffffffffffffff4ffffffffff88fffffffffff8ffffff568ffff76,
    0x6fffffffff89ff7f9ffffff6fff99ffffffff7fffff9afffffffffffffffffffffffffffff75fff8ffffffffff,
    0xff66ffffffff77ff68ffffffffafffff8ffffffffffffffff7ffffffffffff5fff65f7fffffffff6ffff7fff4f,
    0x000000000000000000008f78fffff89ffff6ffffffffafff7fffaf8ffffff5f8ffffff9ffff8fff8ff7ff7ffff]

-- Two elements of the stabilizer of `0`, found among its Schreier generators.
private def wordsOne : List (List (Fin 2)) := [
    [1, 0],
    [1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0,
      1, 0, 1, 0, 1]]

private theorem card_filter_rankOne_lt :
    ((Finset.range 1600).filter fun j ↦ Nat.bitField 4 rankOne j < 15).card = 312 := by
  decide +kernel

-- Descent ranks for the third basic orbit, as for the second: `0` at `4`, `15` at the points
-- outside the orbit, and at every other point of the orbit a rank that one of the two words
-- below lowers.
private def rankTwo : ℕ :=
  Nat.ofDigits (2 ^ 360) [
    0x7fffffffffffffffffffffffffffffffff3ffffffffffffffffffffffffffffffffffffffffffffffffff0ffff,
    0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffff6ff,
    0xf5fffffffffffffffffff1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6f7fffffffffffffffff,
    0xffffffffff2fffffffffffffffffffffffffffffffffffffff4fffffffffff3ffffffffffffffffffff5ffffff,
    0xffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    0xffffffffffffff4fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff4ffffff4fffffffffffffffffffff,
    0xffffffffffffffffffffffffffffff6ffffffffffffffffffffffffffffffffffffff6ffffffffffffffffffff,
    0xfffffffffff4ffffffffffffffffffffffffffffffffff8ffffffff4ffffffffffffffffffffffffffffffffff,
    0xf5fffffffffffffffff3fff5ffffffffffffffffffffffffffffffff5ffffffffffffffff3ffffffffffffffff,
    0xffffffffffffffffffffffffffffffffffff6fffffffffffffffffffffffff1fff3fffffffffffffffffffffff,
    0xfffffffffffffffffffffffffffff64fffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    0xfffffffffff5fff5ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    0x00000000000000000000fffffffffff2ffffffffff2fffffffffffffffffffffffffffffffffffffffffffffff]

-- Two elements of the stabilizer of `0` and `64`, found among its Schreier generators.
private def wordsTwo : List (List (Fin 2)) := [
    [1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0,
      1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1],
    [1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0,
      1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1]]

private theorem words_spec :
    (∀ w ∈ wordsOne, ∀ j < 1, wordAt w (basePoint j).val = (basePoint j).val) ∧
    (∀ k ∈ List.range 1600, Nat.bitField 4 rankOne k < 15 → k ≠ (basePoint 1).val →
      ∃ w ∈ wordsOne, Nat.bitField 4 rankOne (wordAt w k) < Nat.bitField 4 rankOne k) ∧
    (∀ w ∈ wordsTwo, ∀ j < 2, wordAt w (basePoint j).val = (basePoint j).val) ∧
      ∀ k ∈ List.range 1600, Nat.bitField 4 rankTwo k < 15 → k ≠ (basePoint 2).val →
        ∃ w ∈ wordsTwo, Nat.bitField 4 rankTwo (wordAt w k) < Nat.bitField 4 rankTwo k := by
  decide +kernel

private theorem card_filter_rankTwo_lt :
    ((Finset.range 1600).filter fun j ↦ Nat.bitField 4 rankTwo j < 15).card = 36 := by
  decide +kernel

/-! ### The table of neighbour lists -/

-- The orbit of `64` under the stabilizer of `0`, computed offline: `312` points in increasing
-- order, twelve bits each. It is the row of `0` in the table of neighbour lists. The proof does
-- not use how it was found. It relies on what the kernel checks in `checkRow_all`: membership
-- (`64` occurs in this row), distinctness (this row, like every row of the table, has no
-- repeated entry, hence `312` different entries) and invariance (the generators map the row of
-- each point onto the row of its image).
private def seedRow : ℕ :=
  Nat.ofDigits (2 ^ 360) [
    0x0b80b70b60b10b00ac0ab0a90a80a70a60a009f09b09a09409309008d08c08a08808707e07206d044043041040,
    0x12512412011e11911611511411110e1020fb0fa0ed0ec0eb0e60de0d00cf0ce0cd0cc0c90c30c20c00bf0bb0b9,
    0x19518d18c18a18217f17617316f16316015b15a15915415314f14a14614514414113f13613012e12d12c12b128,
    0x22122021d21c21a2182172152102011fe1fd1fb1f91f81f61f51ed1e41d31ce1cb1c81be1b11b01ad1a619c198,
    0x2d52d12ca2b92b82b72b62b02a92a82a429028e28328228127d27a27327226c26b25d25c25524c24b23f23b239,
    0x37636c36b35a35935234b34634533333232a32831b31a30f30e30d3073052fe2fd2fc2fb2eb2e52e22e02de2d6,
    0x43142f42e42c42141e41d41a4053ff3fc3f23f13ec3e03df3d63cc3c93c43be3bd3af3a339c39b39238b38a386,
    0x4c84c54bd4bc4b94b54b44b24ae4ad4a048348247a47046f46c46b46646545845245145044f447445441437436,
    0x57457355555455054554254153b52d5275265245135085074fb4f44f34f24ed4ec4eb4ea4e94e74e44e14df4d4,
    0x60d6086046015fe5f75f65ed5ec5e95e85df5d95c85bb5b75b65b45aa5a55a159f59559459158f58858458357a,
    0x00000000000000000000000000000000000000000000000000000063f63d63c63663563062762361f61d616614]

/-- The row whose first `n` fields are the images under the table `T` of those of `r`. -/
private def mapRow (T : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (fun _ ↦ 0) fun _ ih r ↦
    Nat.lor (readField 12 T (Nat.land r 4095)) (Nat.shiftLeft (ih (Nat.shiftRight r 12)) 12)

/-- If the image of `x` under the table `T` has no row yet, according to the bit mask `D`, give
it the image under `T` of the row `r` of `x`; then continue with `k`. -/
private def pushStep (T x r S D : ℕ) (k : ℕ → ℕ → ℕ) : ℕ :=
  bif Nat.beq (Nat.land 1 (Nat.shiftRight D (readField 12 T x))) 0 then
    k (Nat.lor S (Nat.shiftLeft (mapRow T 312 r) (Nat.mul 3744 (readField 12 T x))))
      (Nat.lor D (Nat.shiftLeft 1 (readField 12 T x)))
  else k S D

/-- Visit the points `1600 - n, …, 1599` in turn, giving a row to the images under `a` and `b`
of each of them that have none. -/
private def buildRows : ℕ → ℕ → ℕ → ℕ
  | 0, S, _ => S
  | k + 1, S, D =>
    pushStep aTable (Nat.sub 1599 k) (readField 3744 S (Nat.sub 1599 k)) S D fun S' D' ↦
      pushStep bTable (Nat.sub 1599 k) (readField 3744 S (Nat.sub 1599 k)) S' D' fun S'' D'' ↦
        buildRows k S'' D''

/-- The table of neighbour lists: the row of `0` is `seedRow`, and the row of every other point
is the image of the row of an earlier point under a generator. -/
private def rowTable : ℕ := buildRows 1600 seedRow 1

/-- The neighbour list of the point `x`, as `312` twelve-bit fields: field `x` of width `3744`
of the table of neighbour lists. The index is forced first: at a variable index the kernel is
stuck before it reads the table (at an open successor `n + 1` it is not), and the closed
arithmetic indices that the certificate uses are reduced to numerals before the table is read. -/
private def row (x : ℕ) : ℕ := force x (readField 3744 rowTable)

/-- The first `n` fields of a row, read as points. -/
private def rowList : ℕ → ℕ → List (Fin 1600)
  | 0, _ => []
  | n + 1, r => Fin.ofNat 1600 (Nat.land r 4095) :: rowList n (Nat.shiftRight r 12)

/-- Set the bits named by the first `n` fields of the row `r` in the mask `m`, or return `none`
if one of them is set already; see `maskRow_eq`. -/
private def maskRow : ℕ → ℕ → ℕ → Option ℕ :=
  Nat.rec (fun _ m ↦ some m) fun _ ih r m ↦
    bif Nat.beq (Nat.land 1 (Nat.shiftRight m (Nat.mod (Nat.land r 4095) 1600))) 0 then
      ih (Nat.shiftRight r 12) (Nat.lor m (Nat.shiftLeft 1 (Nat.mod (Nat.land r 4095) 1600)))
    else none

/-- Whether the images under the table `T` of the first `n` fields of the row `r` are all set in
the mask `m`; see `testRow_eq`. -/
private def testRow (T m : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (fun _ ↦ true) fun _ ih r ↦
    bif Nat.beq
        (Nat.land 1 (Nat.shiftRight m (readField 12 T (Nat.mod (Nat.land r 4095) 1600)))) 0 then
      false
    else ih (Nat.shiftRight r 12)

/-- The row of `x` has no repeated entry, and it contains the images under `a` of the row of
`a x` and the images under `b` of the row of `b (b x)`. -/
private def checkRow (x : ℕ) : Bool :=
  match maskRow 312 (row x) 0 with
  | none => false
  | some m =>
    (force (readField 12 aTable x) fun y ↦ testRow aTable m 312 (row y)) &&
      force (readField 12 bTable (readField 12 bTable x)) fun y ↦ testRow bTable m 312 (row y)

/-- The neighbours of `x` as a bit mask. -/
private def maskOf (x : ℕ) : ℕ := (maskRow 312 (row x) 0).getD 0

/-- The sum of `f` over the colours, in the table `Φ` of fields of width `w`, of the first `n`
fields of the row `r`; see `sumRow_eq`. -/
private def sumRow (f : ℕ → ℕ) (w Φ : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (fun _ ↦ 0) fun _ ih r ↦
    Nat.add (f (readField w Φ (Nat.mod (Nat.land r 4095) 1600))) (ih (Nat.shiftRight r 12))

/-- A colour of `z` computed from the colouring `Φ`: three times the colour of `z` in `Φ` plus the
sum of `f` over the colours of its neighbours, reduced modulo `1048573`. Different colours of
`z` and of its neighbours may give the same value. -/
private def refineAt (f : ℕ → ℕ) (w Φ z : ℕ) : ℕ :=
  Nat.mod (Nat.add (Nat.mul 3 (readField w Φ z)) (sumRow f w Φ 312 (row z))) 1048573

/-- The table of the colours `refineAt f w Φ z`, in fields of width `20`. -/
private def refine (f : ℕ → ℕ) (w Φ : ℕ) : ℕ := pack 20 (refineAt f w Φ)

/-- The adjacency pattern of `z` relative to a list of points: two binary digits per point `p`
of the list, recording whether `z = p` and whether `z` is a neighbour of `p`. -/
private def pattern : List ℕ → ℕ → ℕ
  | [], _ => 0
  | p :: l, z =>
    Nat.add (Nat.add (bif Nat.beq z p then 1 else 0)
      (Nat.mul 2 (Nat.land 1 (Nat.shiftRight (maskOf p) z)))) (Nat.mul 4 (pattern l z))

/-- The table, in fields of width `w'`, whose field `z` is three times the colour of `z` in `Φ`
plus its adjacency pattern relative to `ps`, reduced modulo `2 ^ w'`. Different colours and
patterns may give the same value. -/
private def mark (w Φ : ℕ) (ps : List ℕ) (w' : ℕ) : ℕ :=
  pack w' fun z ↦
    Nat.mod (Nat.add (Nat.mul 3 (readField w Φ z)) (pattern ps z)) (Nat.shiftLeft 1 w')

/-! ### Kernel checks -/

/-- The kernel checks on the table of neighbour lists: `64` is a neighbour of `0`, and `checkRow`
holds at every point. -/
private theorem checkRow_all :
    (maskOf (basePoint 0).val).testBit (basePoint 1).val = true ∧
      ∀ k ∈ List.range 1600, force k checkRow = true := by
  decide +kernel

/-- A colouring that the stabilizer of `0` and `64` preserves: the colours `refineAt` computed
from the patterns of equalities and adjacencies to the two points, a neighbour of pattern `v`
contributing `2 ^ (9 * v)` to the sum. -/
private def tableTwo : ℕ :=
  refine (fun v ↦ Nat.shiftLeft 1 (Nat.mul 9 v)) 4 (mark 0 0 [0, 64] 4)

/-- A colouring that the stabilizer of `0`, `64` and `4` preserves, computed as `tableTwo` from
the patterns of equalities and adjacencies to the three points. -/
private def tableThree : ℕ :=
  refine (fun v ↦ Nat.shiftLeft 1 (Nat.mul 9 v)) 8 (mark 0 0 [0, 64, 4] 8)

/-- Seven points whose colours in `tableThree` occur once. The numbers
`mark 20 tableThree markers 20`, computed from the colour of a point in `tableThree` and its
pattern of equalities and adjacencies to these seven, are different for all `1600` points. -/
private def markers : List ℕ := [313, 142, 1153, 32, 1333, 96, 5]

private theorem table_spec :
    (∀ k ∈ List.range 1600, readField 20 tableTwo k = readField 20 tableTwo (basePoint 2).val →
      refineAt (fun v ↦ Nat.pow v 2) 20 tableTwo k =
        refineAt (fun v ↦ Nat.pow v 2) 20 tableTwo (basePoint 2).val →
      Nat.bitField 4 rankTwo k < 15) ∧
    (∀ p ∈ markers, ∀ k ∈ List.range 1600,
      readField 20 tableThree k = readField 20 tableThree p → k = p) ∧
      (Nat.setBits? 0 ((List.range 1600).map
        (readField 20 (mark 20 tableThree markers 20)))).isSome := by
  decide +kernel

/-! ### Semantics of the tables -/

private theorem length_rowList (n r : ℕ) : (rowList n r).length = n := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih => rw [rowList, List.length_cons, ih]

/-! The loops `maskRow`, `testRow` and `sumRow` are direct applications of `Nat.rec`, for the
sake of the kernel, so they have no equation lemmas. The three lemmas below state their
successor steps, with `Nat.mod` written as `%`; they hold by the computation rule of the
recursor. -/

private theorem maskRow_succ (n r m : ℕ) :
    maskRow (n + 1) r m =
      bif Nat.beq (Nat.land 1 (Nat.shiftRight m (Nat.land r 4095 % 1600))) 0 then
        maskRow n (Nat.shiftRight r 12) (Nat.lor m (Nat.shiftLeft 1 (Nat.land r 4095 % 1600)))
      else none :=
  rfl

private theorem testRow_succ (T m n r : ℕ) :
    testRow T m (n + 1) r =
      bif Nat.beq (Nat.land 1 (Nat.shiftRight m (readField 12 T (Nat.land r 4095 % 1600)))) 0 then
        false
      else testRow T m n (Nat.shiftRight r 12) :=
  rfl

private theorem sumRow_succ (f : ℕ → ℕ) (w Φ n r : ℕ) :
    sumRow f w Φ (n + 1) r =
      f (readField w Φ (Nat.land r 4095 % 1600)) + sumRow f w Φ n (Nat.shiftRight r 12) :=
  rfl

private theorem maskRow_eq (n r m : ℕ) :
    maskRow n r m = Nat.setBits? m ((rowList n r).map fun y ↦ y.val) := by
  induction n generalizing r m with
  | zero => rfl
  | succ n ih =>
    rw [maskRow_succ, Nat.beq_land_one_shiftRight_zero, ih, rowList, List.map_cons,
      Nat.setBits?_cons, Fin.val_ofNat]
    cases m.testBit (Nat.land r 4095 % 1600) <;> rfl

private theorem testRow_eq (T m n r : ℕ) :
    testRow T m n r = (rowList n r).all fun y ↦ m.testBit (readField 12 T y.val) := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    rw [testRow_succ, Nat.beq_land_one_shiftRight_zero, ih, rowList, List.all_cons,
      Fin.val_ofNat]
    cases m.testBit (readField 12 T (Nat.land r 4095 % 1600)) <;> rfl

private theorem sumRow_eq (f : ℕ → ℕ) (w Φ n r : ℕ) :
    sumRow f w Φ n r = ((rowList n r).map fun y ↦ f (readField w Φ y.val)).sum := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    rw [sumRow_succ, ih, rowList, List.map_cons, List.sum_cons, Fin.val_ofNat]

/-! ### The invariant graph -/

/-- The neighbours of `x` in the invariant graph, in the order of the table. -/
private def neighborList (x : Fin 1600) : List (Fin 1600) := rowList 312 (row x.val)

/-- The set of neighbours of `x` in the invariant graph. -/
private def neighbors (x : Fin 1600) : Finset (Fin 1600) := (neighborList x).toFinset

private theorem checkRow_eq_true (x : Fin 1600) : checkRow x.val = true :=
  (Nat.force_eq x.val checkRow).symm.trans (checkRow_all.2 x.val (List.mem_range.mpr x.isLt))

private theorem checkRow_spec (x : Fin 1600) : ∃ m, maskRow 312 (row x.val) 0 = some m ∧
    testRow aTable m 312 (row (readField 12 aTable x.val)) = true ∧
      testRow bTable m 312 (row (readField 12 bTable (readField 12 bTable x.val))) = true := by
  have h := checkRow_eq_true x
  rw [checkRow] at h
  cases hm : maskRow 312 (row x.val) 0 with
  | none =>
    rw [hm] at h
    exact Bool.noConfusion h
  | some m =>
    rw [hm] at h
    exact ⟨m, rfl, by simpa only [Nat.force_eq, Bool.and_eq_true] using h⟩

private theorem nodup_neighborList (x : Fin 1600) : (neighborList x).Nodup := by
  obtain ⟨m, hm, -⟩ := checkRow_spec x
  rw [maskRow_eq] at hm
  exact (Nat.setBits?_eq_some_iff.mp hm).1.of_map _

private theorem card_neighbors (x : Fin 1600) : (neighbors x).card = 312 := by
  rw [neighbors, List.toFinset_card_of_nodup (nodup_neighborList x), neighborList, length_rowList]

private theorem testBit_eq_true_iff_mem_neighbors {x : Fin 1600} {m : ℕ}
    (hm : maskRow 312 (row x.val) 0 = some m) (y : Fin 1600) :
    m.testBit y.val = true ↔ y ∈ neighbors x := by
  rw [maskRow_eq] at hm
  rw [Nat.testBit_of_setBits?_eq_some hm y.val, neighbors, List.mem_toFinset, neighborList]
  simp [Fin.val_inj]

private theorem smul_neighbors_eq {g : Equiv.Perm (Fin 1600)} {T : ℕ}
    (hT : ∀ x : Fin 1600, readField 12 T x.val = (g x).val) {x x' : Fin 1600} {m : ℕ}
    (hm : maskRow 312 (row x.val) 0 = some m) (ht : testRow T m 312 (row x'.val) = true) :
    g • neighbors x' = neighbors x := by
  refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_
  · obtain ⟨y', hy', rfl⟩ := Finset.mem_smul_finset.mp hy
    rw [testRow_eq, List.all_eq_true] at ht
    have := ht y' (List.mem_toFinset.mp hy')
    rw [hT] at this
    exact (testBit_eq_true_iff_mem_neighbors hm _).mp this
  · rw [Finset.card_smul_finset, card_neighbors, card_neighbors]

private theorem a_apply_a (x : Fin 1600) : a (a x) = x := by
  have h : a ^ 2 = 1 := orderOf_a ▸ pow_orderOf_eq_one a
  simpa [pow_succ] using congrArg (fun g : Equiv.Perm (Fin 1600) ↦ g x) h

private theorem b_apply_b_apply_b (x : Fin 1600) : b (b (b x)) = x := by
  have h : b ^ 3 = 1 := orderOf_b ▸ pow_orderOf_eq_one b
  simpa [pow_succ] using congrArg (fun g : Equiv.Perm (Fin 1600) ↦ g x) h

private theorem neighbors_apply {h : Equiv.Perm (Fin 1600)} (hh : h ∈ TitsGroup) (x : Fin 1600) :
    neighbors (h x) = h • neighbors x := by
  rw [titsGroup_def] at hh
  refine apply_smul_eq_of_mem_closure (f := neighbors) ?_ hh x
  rintro _ (rfl | rfl) p
  · obtain ⟨m, hm, ht, -⟩ := checkRow_spec (a p)
    rw [readField_aTable, a_apply_a] at ht
    exact (smul_neighbors_eq readField_aTable hm ht).symm
  · obtain ⟨m, hm, -, ht⟩ := checkRow_spec (b p)
    rw [readField_bTable, readField_bTable, b_apply_b_apply_b] at ht
    exact (smul_neighbors_eq readField_bTable hm ht).symm

private theorem mem_neighbors_apply_iff {h : Equiv.Perm (Fin 1600)} (hh : h ∈ TitsGroup)
    {p : Fin 1600} (hp : h p = p) (z : Fin 1600) : h z ∈ neighbors p ↔ z ∈ neighbors p := by
  conv_lhs => rw [← hp, neighbors_apply hh]
  exact Finset.smul_mem_smul_finset_iff h

/-! ### Colourings fixed by point stabilizers -/

private theorem land_one_shiftRight_maskOf (p z : Fin 1600) :
    Nat.land 1 (Nat.shiftRight (maskOf p.val) z.val) = if z ∈ neighbors p then 1 else 0 := by
  obtain ⟨m, hm, -⟩ := checkRow_spec p
  rw [Nat.land_one_shiftRight, maskOf, hm, Option.getD_some]
  by_cases hz : z ∈ neighbors p
  · simp [hz, (testBit_eq_true_iff_mem_neighbors hm z).mpr hz]
  · have hbit : m.testBit z.val = false := by
      simpa using (testBit_eq_true_iff_mem_neighbors hm z).not.mpr hz
    simp [hz, hbit]

private theorem pattern_apply {h : Equiv.Perm (Fin 1600)} (hh : h ∈ TitsGroup)
    {ps : List (Fin 1600)} (hps : ∀ p ∈ ps, h p = p) (z : Fin 1600) :
    pattern (ps.map fun p ↦ p.val) (h z).val = pattern (ps.map fun p ↦ p.val) z.val := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hp := hps p List.mem_cons_self
    have hbeq : Nat.beq (h z).val p.val = Nat.beq z.val p.val := by
      rw [Bool.eq_iff_iff, Nat.beq_eq, Nat.beq_eq, Fin.val_inj, Fin.val_inj]
      exact ⟨fun hz ↦ h.injective (hz.trans hp.symm), fun hz ↦ hz ▸ hp⟩
    simp only [List.map_cons, pattern, hbeq, land_one_shiftRight_maskOf,
      mem_neighbors_apply_iff hh hp, ih fun q hq ↦ hps q (List.mem_cons_of_mem p hq)]

private theorem readField_mark_apply {h : Equiv.Perm (Fin 1600)} (hh : h ∈ TitsGroup)
    {w Φ : ℕ} (hΦ : ∀ z : Fin 1600, readField w Φ (h z).val = readField w Φ z.val)
    {ps : List (Fin 1600)} (hps : ∀ p ∈ ps, h p = p) (w' : ℕ) (z : Fin 1600) :
    readField w' (mark w Φ (ps.map fun p ↦ p.val) w') (h z).val =
      readField w' (mark w Φ (ps.map fun p ↦ p.val) w') z.val := by
  have hlt (k : ℕ) : Nat.mod
      (Nat.add (Nat.mul 3 (readField w Φ k)) (pattern (ps.map fun p ↦ p.val) k))
      (Nat.shiftLeft 1 w') < 2 ^ w' := by
    -- `Nat.mod` is the function behind `%`, so `Nat.mod_lt` applies as it stands.
    rw [Nat.shiftLeft_eq', Nat.one_shiftLeft]
    exact Nat.mod_lt _ (Nat.two_pow_pos w')
  rw [mark, readField_pack _ (hlt _), readField_pack _ (hlt _), hΦ, pattern_apply hh hps]

private theorem refineAt_apply {h : Equiv.Perm (Fin 1600)} (hh : h ∈ TitsGroup)
    {w Φ : ℕ} (hΦ : ∀ z : Fin 1600, readField w Φ (h z).val = readField w Φ z.val) (f : ℕ → ℕ)
    (z : Fin 1600) : refineAt f w Φ (h z).val = refineAt f w Φ z.val := by
  have key (x : Fin 1600) :
      sumRow f w Φ 312 (row x.val) = ∑ y ∈ neighbors x, f (readField w Φ y.val) := by
    rw [sumRow_eq, neighbors, List.sum_toFinset _ (nodup_neighborList x), neighborList]
  rw [refineAt, refineAt, key, key, hΦ, neighbors_apply hh, Finset.smul_finset_def,
    Finset.sum_image fun _ _ _ _ hxy ↦ MulAction.injective h hxy]
  simp only [Equiv.Perm.smul_def, hΦ]

private theorem readField_refine_apply {h : Equiv.Perm (Fin 1600)} (hh : h ∈ TitsGroup)
    {w Φ : ℕ} (hΦ : ∀ z : Fin 1600, readField w Φ (h z).val = readField w Φ z.val) (f : ℕ → ℕ)
    (z : Fin 1600) : readField 20 (refine f w Φ) (h z).val = readField 20 (refine f w Φ) z.val := by
  have hlt (k : ℕ) : refineAt f w Φ k < 2 ^ 20 :=
    (Nat.mod_lt _ (by norm_num)).trans (by norm_num)
  rw [refine, readField_pack _ (hlt _), readField_pack _ (hlt _), refineAt_apply hh hΦ]

/-! ### Basic orbits -/

/-- The first basic orbit of the Tits group model consists of all `1600` points. -/
theorem ncard_orbit_stabilizerChain_zero :
    (orbit (TitsGroup.stabilizerChain basePoint 0) (basePoint 0)).ncard = 1600 := by
  rw [Subgroup.stabilizerChain_zero]
  simp [orbit_eq_univ]

/-- The second basic orbit of the Tits group model, the orbit of `64` under the stabilizer of
`0`, has `312` points. -/
theorem ncard_orbit_stabilizerChain_one :
    (orbit (TitsGroup.stabilizerChain basePoint 1) (basePoint 1)).ncard = 312 := by
  have hsub : orbit (TitsGroup.stabilizerChain basePoint 1) (basePoint 1) ⊆
      (neighbors (basePoint 0) : Set (Fin 1600)) := by
    rintro _ ⟨g, rfl⟩
    have hg := (Subgroup.stabilizerChain_le _ _ _) g.property
    have h0 : (g : Equiv.Perm (Fin 1600)) (basePoint 0) = basePoint 0 :=
      apply_basePoint g.property zero_lt_one
    obtain ⟨m, hm, -⟩ := checkRow_spec (basePoint 0)
    have hmem : basePoint 1 ∈ neighbors (basePoint 0) := by
      rw [← testBit_eq_true_iff_mem_neighbors hm]
      have ht := checkRow_all.1
      rwa [maskOf, hm, Option.getD_some] at ht
    exact Finset.mem_coe.mpr ((mem_neighbors_apply_iff hg h0 _).mpr hmem)
  apply le_antisymm
  · calc
      _ ≤ (neighbors (basePoint 0) : Set (Fin 1600)).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = 312 := by rw [Set.ncard_coe_finset, card_neighbors]
  · rw [← card_filter_rankOne_lt, ← Fin.ncard_setOf_val]
    exact Set.ncard_le_ncard (subset_orbit_stabilizerChain words_spec.1 words_spec.2.1)
      (Set.toFinite _)

/-- The first `n` base points, as the list of natural numbers `ps`: the pattern relative to `ps`
is a colouring that the elements of the model fixing those base points preserve. -/
private theorem readField_mark_basePoint_apply {g : Equiv.Perm (Fin 1600)} {n : ℕ}
    (hg : g ∈ TitsGroup.stabilizerChain basePoint n) {ps : List ℕ}
    (hps : ((List.range n).map basePoint).map (fun p ↦ p.val) = ps) (w' : ℕ) (z : Fin 1600) :
    readField w' (mark 0 0 ps w') (g z).val = readField w' (mark 0 0 ps w') z.val := by
  subst hps
  refine readField_mark_apply (Subgroup.stabilizerChain_le _ _ _ hg)
    (fun z ↦ by simp only [Nat.readField_eq_bitField, Nat.bitField_zero]) (fun p hp ↦ ?_) w' z
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
  exact apply_basePoint hg (List.mem_range.mp hj)

private theorem map_val_map_basePoint_range_two :
    ((List.range 2).map basePoint).map (fun p ↦ p.val) = [0, 64] := by
  simp [List.range_succ]

private theorem map_val_map_basePoint_range_three :
    ((List.range 3).map basePoint).map (fun p ↦ p.val) = [0, 64, 4] := by
  simp [List.range_succ]

/-- The third basic orbit of the Tits group model, the orbit of `4` under the stabilizer of `0`
and `64`, has `36` points. -/
theorem ncard_orbit_stabilizerChain_two :
    (orbit (TitsGroup.stabilizerChain basePoint 2) (basePoint 2)).ncard = 36 := by
  rw [← card_filter_rankTwo_lt, ← Fin.ncard_setOf_val]
  congr 1
  refine Set.Subset.antisymm ?_
    (subset_orbit_stabilizerChain words_spec.2.2.1 words_spec.2.2.2)
  rintro _ ⟨g, rfl⟩
  have hg := (Subgroup.stabilizerChain_le _ _ _) g.property
  have hΦ (z : Fin 1600) : readField 20 tableTwo ((g : Equiv.Perm (Fin 1600)) z).val =
      readField 20 tableTwo z.val :=
    readField_refine_apply hg
      (readField_mark_basePoint_apply g.property map_val_map_basePoint_range_two 4) _ z
  exact table_spec.1 _ (List.mem_range.mpr (Fin.isLt _)) (hΦ (basePoint 2))
    (refineAt_apply hg hΦ _ (basePoint 2))

/-- The points `0, 64, 4` form a base of the Tits group model: only the identity fixes all
three. -/
theorem stabilizerChain_three_eq_bot : TitsGroup.stabilizerChain basePoint 3 = ⊥ := by
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro g hg
  have hG := (Subgroup.stabilizerChain_le _ _ _) hg
  have hΦ (z : Fin 1600) : readField 20 tableThree (g z).val = readField 20 tableThree z.val :=
    readField_refine_apply hG
      (readField_mark_basePoint_apply hg map_val_map_basePoint_range_three 8) _ z
  obtain ⟨hmark, hinj⟩ := table_spec.2
  have hval : ∀ q ∈ markers, (Fin.ofNat 1600 q).val = q := by decide
  have hfix : ∀ p ∈ markers.map (Fin.ofNat 1600), g p = p := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    apply Fin.ext
    rw [hval q hq]
    exact hmark q hq _ (List.mem_range.mpr (Fin.isLt _)) (by rw [hΦ, hval q hq])
  have hF (z : Fin 1600) := readField_mark_apply hG hΦ hfix 20 z
  have hmap : (markers.map (Fin.ofNat 1600)).map (fun p ↦ p.val) = markers := by decide
  rw [hmap] at hF
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hinj
  have hnodup := (Nat.setBits?_eq_some_iff.mp hm).1
  ext z : 1
  rw [Equiv.Perm.one_apply]
  exact Fin.ext (List.inj_on_of_nodup_map hnodup (List.mem_range.mpr (g z).isLt)
    (List.mem_range.mpr z.isLt) (hF z))

end

end TauCeti.TitsGroup

namespace TauCeti

open MulAction

/-- The ATLAS degree-`1600` permutation model of the Tits group `²F₄(2)′` has order
`17971200 = 1600 * 312 * 36 = 2¹¹ · 3³ · 5² · 13`. -/
theorem card_titsGroup : Nat.card TitsGroup = 17971200 := by
  rw [← TitsGroup.prod_ncard_orbit_stabilizerChain_eq_card _
    TitsGroup.stabilizerChain_three_eq_bot]
  -- The default simp set would first rewrite the base points inside the orbits to `0`, `64`
  -- and `4`, after which the three orbit lengths no longer apply.
  norm_num only [Finset.prod_range_succ, Finset.prod_range_zero,
    TitsGroup.ncard_orbit_stabilizerChain_zero, TitsGroup.ncard_orbit_stabilizerChain_one,
    TitsGroup.ncard_orbit_stabilizerChain_two]

namespace TitsGroup

/-- Every point stabilizer of the Tits group model has order `11232`, the order of `L₃(3):2`. -/
theorem card_stabilizer (x : Fin 1600) : Nat.card (stabilizer TitsGroup x) = 11232 := by
  have h := (stabilizer TitsGroup x).index_mul_card
  rw [index_stabilizer_of_transitive, Nat.card_fin, card_titsGroup] at h
  omega

/-- The stabilizer of the point `0` in the Tits group model, as the second member of the
stabilizer chain along `basePoint`, has order `11232`. -/
theorem card_stabilizerChain_one : Nat.card (TitsGroup.stabilizerChain basePoint 1) = 11232 := by
  have h : (orbit (TitsGroup.stabilizerChain basePoint 0) (basePoint 0)).ncard *
      Nat.card (TitsGroup.stabilizerChain basePoint 1) =
        Nat.card (TitsGroup.stabilizerChain basePoint 0) :=
    TitsGroup.ncard_orbit_mul_card_stabilizerChain_succ basePoint 0
  rw [ncard_orbit_stabilizerChain_zero, Subgroup.stabilizerChain_zero, card_titsGroup] at h
  omega

end TitsGroup

end TauCeti
