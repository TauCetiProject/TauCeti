/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.Stabilizer.Sift
public import TauCeti.GroupTheory.Perm.BitTable
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Mathieu.TwentyFour.PermutationModel

/-!
# Representatives along a base of the permutation model of `M₂₄`

This file sets up the sifting computation behind `TauCeti.Sporadic.card_M24`: the lists
`TauCeti.Sporadic.M24.transversal i`, for `i < 7`, of elements of the model `TauCeti.Sporadic.M24`
that fix `0, …, i - 1` and send `i` to each point of its basic orbit, and the check
`TauCeti.Sporadic.M24.siftPairCheck i j` that every product of an element of the `j`-th list with
an element of the `i`-th list sifts through these lists. The pair checks are run by
`decide +kernel` in the modules `…TwentyFour.Order.Sift.LevelZero.Low`,
`…TwentyFour.Order.Sift.LevelZero.High`, `…TwentyFour.Order.Sift.LevelOne` and
`…TwentyFour.Order.Sift.LevelsTwoToSix`, which Lake can build in parallel, and combined in
`TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Mathieu.TwentyFour.Order`.

The kernel evaluates a permutation stored as a table of images much faster than a product of
cycles or a long word, so every permutation here is built by `Equiv.Perm.ofBitTables` from
two natural numbers that encode its tables of images and inverse images, five bits per point. Each
representative of `transversal` is a single such table, so a sift only composes as many tables as
it passes levels. These tables are not trusted: `transversal_eq_transversalWords` checks that they
agree with products of at most three of fourteen tables of elements of `M24` and their inverses
(the two ATLAS generators, and twelve further elements, those of level `i` fixing `0, …, i - 1`,
each checked to be a word in the tables of the previous level), which is how
`TauCeti.Sporadic.M24.mem_transversal` places them in `M24`.

## Main declarations

* `TauCeti.Sporadic.M24.transversal`: the representatives along the base `0, 1, 2, 3, 4, 5, 6`.
* `TauCeti.Sporadic.M24.mem_transversal`: they lie in `M24`.
* `TauCeti.Sporadic.M24.transversalCheck_eq_true`: they are nonempty, fix earlier base points,
  and have distinct images of the current base point.
* `TauCeti.Sporadic.M24.sift_a`, `TauCeti.Sporadic.M24.sift_b`: the two ATLAS generators sift
  through `transversal`.
* `TauCeti.Sporadic.M24.siftPairCheck`: the sifting check for a pair of levels.
* `TauCeti.Sporadic.M24.siftPairCheck_eq_true_iff`: its characterization as sifting of every
  product `s * r`.
-/

public section

namespace TauCeti.Sporadic

namespace M24

open Equiv.Perm (ofBitTables)

/-- The generator `M24.a`, given by its table of images; it is an involution. By `aTable_eq` it
equals `M24.a`. -/
private def aTable : Equiv.Perm (Fin 24) :=
  ofBitTables 5 24
    (Nat.ofDigits 32 [3, 6, 16, 0, 12, 8, 1, 14, 5, 18, 17, 20,
      4, 15, 7, 13, 2, 10, 9, 23, 11, 22, 21, 19])
    (Nat.ofDigits 32 [3, 6, 16, 0, 12, 8, 1, 14, 5, 18, 17, 20,
      4, 15, 7, 13, 2, 10, 9, 23, 11, 22, 21, 19])

/-- The generator `M24.b`, given by its tables of images and inverse images. By `bTable_eq` it
equals `M24.b`. -/
private def bTable : Equiv.Perm (Fin 24) :=
  ofBitTables 5 24
    (Nat.ofDigits 32 [3, 20, 8, 5, 17, 0, 6, 7, 14, 4, 10, 11,
      16, 1, 2, 12, 15, 9, 23, 19, 13, 21, 18, 22])
    (Nat.ofDigits 32 [5, 13, 14, 0, 9, 3, 6, 7, 2, 17, 10, 11,
      15, 20, 8, 16, 12, 4, 22, 19, 1, 21, 23, 18])

/-- A permutation of `M24` fixing `0`, given by its tables of images and inverse images;
by `g1_eq` it is a word in the ATLAS generators. -/
private def g1 : Equiv.Perm (Fin 24) :=
  ofBitTables 5 24
    (Nat.ofDigits 32 [0, 6, 12, 5, 15, 2, 13, 8, 3, 22, 4, 1,
      9, 16, 7, 20, 14, 10, 17, 18, 11, 23, 21, 19])
    (Nat.ofDigits 32 [0, 11, 5, 8, 10, 3, 1, 14, 7, 12, 17, 20,
      2, 6, 16, 4, 13, 18, 19, 23, 15, 22, 9, 21])

/-- A permutation of `M24` fixing `0`, given by its tables of images and inverse images;
by `h1_eq` it is a word in the ATLAS generators. -/
private def h1 : Equiv.Perm (Fin 24) :=
  ofBitTables 5 24
    (Nat.ofDigits 32 [0, 3, 11, 15, 5, 8, 2, 19, 4, 9, 12, 6,
      23, 7, 18, 1, 16, 17, 22, 13, 20, 21, 14, 10])
    (Nat.ofDigits 32 [0, 15, 6, 1, 8, 4, 11, 13, 5, 9, 23, 2,
      10, 19, 22, 3, 16, 17, 14, 7, 20, 21, 18, 12])

/-- A permutation of `M24` fixing `0, 1`, given by its tables of images and inverse images;
by `g2_eq` it is a word in the tables of the previous level. -/
private def g2 : Equiv.Perm (Fin 24) :=
  ofBitTables 5 24
    (Nat.ofDigits 32 [0, 1, 6, 11, 20, 22, 15, 5, 9, 13, 3, 8,
      10, 17, 16, 7, 4, 21, 14, 23, 2, 19, 18, 12])
    (Nat.ofDigits 32 [0, 1, 20, 10, 16, 7, 2, 15, 11, 8, 12, 3,
      23, 9, 18, 6, 14, 13, 22, 21, 4, 17, 5, 19])

/-- A permutation of `M24` fixing `0, 1`, given by its tables of images and inverse images;
by `h2_eq` it is a word in the tables of the previous level. -/
private def h2 : Equiv.Perm (Fin 24) :=
  ofBitTables 5 24
    (Nat.ofDigits 32 [0, 1, 13, 22, 17, 6, 18, 4, 9, 3, 7, 16,
      19, 5, 21, 14, 8, 20, 11, 10, 23, 12, 2, 15])
    (Nat.ofDigits 32 [0, 1, 22, 9, 7, 13, 5, 10, 16, 8, 19, 18,
      21, 2, 15, 23, 11, 4, 6, 12, 17, 14, 3, 20])

/-- A permutation of `M24` fixing `0, 1, 2`, given by its tables of images and inverse images;
by `g3_eq` it is a word in the tables of the previous level. -/
private def g3 : Equiv.Perm (Fin 24) :=
  ofBitTables 5 24
    (Nat.ofDigits 32 [0, 1, 2, 5, 20, 19, 22, 11, 17, 3, 4, 15,
      12, 10, 21, 6, 14, 16, 13, 23, 18, 8, 7, 9])
    (Nat.ofDigits 32 [0, 1, 2, 9, 10, 3, 15, 22, 21, 23, 13, 7,
      12, 18, 16, 11, 17, 8, 20, 5, 4, 14, 6, 19])

/-- A permutation of `M24` fixing `0, 1, 2`, given by its tables of images and inverse images;
by `h3_eq` it is a word in the tables of the previous level. -/
private def h3 : Equiv.Perm (Fin 24) :=
  ofBitTables 5 24
    (Nat.ofDigits 32 [0, 1, 2, 21, 20, 14, 11, 13, 7, 4, 19, 16,
      23, 22, 9, 15, 3, 8, 10, 12, 5, 6, 17, 18])
    (Nat.ofDigits 32 [0, 1, 2, 16, 9, 20, 21, 8, 17, 14, 18, 6,
      19, 7, 5, 15, 11, 22, 23, 10, 4, 3, 13, 12])

/-- A permutation of `M24` fixing `0, 1, 2, 3`, given by its tables of images and inverse images;
by `g4_eq` it is a word in the tables of the previous level. -/
private def g4 : Equiv.Perm (Fin 24) :=
  ofBitTables 5 24
    (Nat.ofDigits 32 [0, 1, 2, 3, 12, 21, 17, 11, 22, 5, 14, 18,
      8, 9, 6, 7, 13, 20, 23, 4, 10, 16, 19, 15])
    (Nat.ofDigits 32 [0, 1, 2, 3, 19, 9, 14, 15, 12, 13, 20, 7,
      4, 16, 10, 23, 21, 6, 11, 22, 17, 5, 8, 18])

/-- A permutation of `M24` fixing `0, 1, 2, 3`, given by its tables of images and inverse images;
by `h4_eq` it is a word in the tables of the previous level. -/
private def h4 : Equiv.Perm (Fin 24) :=
  ofBitTables 5 24
    (Nat.ofDigits 32 [0, 1, 2, 3, 20, 23, 13, 15, 14, 12, 18, 10,
      5, 11, 17, 22, 21, 16, 6, 9, 7, 8, 4, 19])
    (Nat.ofDigits 32 [0, 1, 2, 3, 22, 12, 18, 20, 21, 19, 11, 13,
      9, 6, 8, 7, 17, 14, 10, 23, 4, 16, 15, 5])

/-- A permutation of `M24` fixing `0, 1, 2, 3, 4`, given by its tables of images and inverse images;
by `g5_eq` it is a word in the tables of the previous level. -/
private def g5 : Equiv.Perm (Fin 24) :=
  ofBitTables 5 24
    (Nat.ofDigits 32 [0, 1, 2, 3, 4, 9, 21, 19, 18, 20, 23, 8,
      15, 12, 14, 13, 10, 7, 11, 17, 5, 22, 6, 16])
    (Nat.ofDigits 32 [0, 1, 2, 3, 4, 20, 22, 17, 11, 5, 16, 18,
      13, 15, 14, 12, 23, 19, 8, 7, 9, 6, 21, 10])

/-- A permutation of `M24` fixing `0, 1, 2, 3, 4`, given by its tables of images and inverse images;
by `h5_eq` it is a word in the tables of the previous level. -/
private def h5 : Equiv.Perm (Fin 24) :=
  ofBitTables 5 24
    (Nat.ofDigits 32 [0, 1, 2, 3, 4, 6, 19, 21, 20, 18, 23, 7,
      14, 13, 15, 12, 10, 8, 22, 5, 17, 11, 9, 16])
    (Nat.ofDigits 32 [0, 1, 2, 3, 4, 19, 5, 11, 17, 22, 16, 21,
      15, 13, 12, 14, 23, 20, 9, 6, 8, 7, 18, 10])

/-- A permutation of `M24` fixing `0, 1, 2, 3, 4`, given by its tables of images and inverse images;
by `k5_eq` it is a word in the tables of the previous level. -/
private def k5 : Equiv.Perm (Fin 24) :=
  ofBitTables 5 24
    (Nat.ofDigits 32 [0, 1, 2, 3, 4, 11, 14, 15, 12, 13, 23, 17,
      19, 18, 21, 20, 10, 5, 9, 8, 7, 6, 22, 16])
    (Nat.ofDigits 32 [0, 1, 2, 3, 4, 17, 21, 20, 19, 18, 16, 5,
      8, 9, 6, 7, 23, 11, 13, 12, 15, 14, 22, 10])

/-- A permutation of `M24` fixing `0, 1, 2, 3, 4, 5`, given by its tables of images and inverse
images; by `g6_eq` it is a word in the tables of the previous level. -/
private def g6 : Equiv.Perm (Fin 24) :=
  ofBitTables 5 24
    (Nat.ofDigits 32 [0, 1, 2, 3, 4, 5, 19, 18, 21, 20, 16, 17,
      7, 6, 9, 8, 23, 22, 12, 13, 14, 15, 11, 10])
    (Nat.ofDigits 32 [0, 1, 2, 3, 4, 5, 13, 12, 15, 14, 23, 22,
      18, 19, 20, 21, 10, 11, 7, 6, 9, 8, 17, 16])

private theorem g1_eq : g1 = bTable⁻¹ * aTable := by
  decide +kernel

private theorem h1_eq : h1 = bTable * aTable * bTable * aTable * bTable * aTable * bTable * aTable *
    bTable * aTable * bTable⁻¹ * aTable * bTable⁻¹ * aTable * bTable⁻¹ * aTable * bTable⁻¹ *
    aTable * bTable⁻¹ * aTable * bTable⁻¹ := by
  decide +kernel

private theorem g2_eq : g2 = h1 * g1 * h1 * g1⁻¹ * h1 := by
  decide +kernel

private theorem h2_eq : h2 = g1⁻¹ * g1⁻¹ * h1 * g1⁻¹ * h1 * g1 * g1 * g1 * g1 := by
  decide +kernel

private theorem g3_eq : g3 = g2 * h2 * g2⁻¹ * h2 * h2 * g2 * g2 := by
  decide +kernel

private theorem h3_eq : h3 = g2 * g2 * g2 * h2 * h2 * h2 * g2 := by
  decide +kernel

private theorem g4_eq : g4 = h3⁻¹ * h3⁻¹ * g3⁻¹ * g3⁻¹ * h3 * g3 * h3 := by
  decide +kernel

private theorem h4_eq : h4 = h3 * h3 * g3⁻¹ * g3⁻¹ * h3 * h3 := by
  decide +kernel

private theorem g5_eq : g5 = g4⁻¹ * h4 * h4 * g4⁻¹ := by
  decide +kernel

private theorem h5_eq : h5 = g4⁻¹ * h4 * g4 * h4 * g4⁻¹ * g4⁻¹ * h4 := by
  decide +kernel

private theorem k5_eq : k5 = h4⁻¹ * g4⁻¹ * h4 * g4⁻¹ * g4⁻¹ * h4⁻¹ * g4⁻¹ := by
  decide +kernel

private theorem g6_eq : g6 = g5 * h5 * h5 * k5⁻¹ := by
  decide +kernel

private theorem aTable_eq : aTable = a := by decide +kernel

private theorem bTable_eq : bTable = b := by decide +kernel

/-- The fourteen tables lie in `M24`. -/
private theorem tables_mem :
    aTable ∈ M24 ∧ bTable ∈ M24 ∧ g1 ∈ M24 ∧ h1 ∈ M24 ∧ g2 ∈ M24 ∧ h2 ∈ M24 ∧ g3 ∈ M24 ∧
      h3 ∈ M24 ∧ g4 ∈ M24 ∧ h4 ∈ M24 ∧ g5 ∈ M24 ∧ h5 ∈ M24 ∧ k5 ∈ M24 ∧ g6 ∈ M24 := by
  have ha : aTable ∈ M24 := aTable_eq ▸ a_mem
  have hb : bTable ∈ M24 := bTable_eq ▸ b_mem
  have hg1 : g1 ∈ M24 := by
    simp only [g1_eq, mul_mem_cancel_right ha, inv_mem_iff, hb]
  have hh1 : h1 ∈ M24 := by
    simp only [h1_eq, mul_mem_cancel_right ha, mul_mem_cancel_right hb,
      mul_mem_cancel_right (inv_mem hb), hb]
  have hg2 : g2 ∈ M24 := by
    simp only [g2_eq, mul_mem_cancel_right hg1, mul_mem_cancel_right (inv_mem hg1),
      mul_mem_cancel_right hh1, hh1]
  have hh2 : h2 ∈ M24 := by
    simp only [h2_eq, mul_mem_cancel_right hg1, mul_mem_cancel_right (inv_mem hg1),
      mul_mem_cancel_right hh1, inv_mem_iff, hg1]
  have hg3 : g3 ∈ M24 := by
    simp only [g3_eq, mul_mem_cancel_right hg2, mul_mem_cancel_right (inv_mem hg2),
      mul_mem_cancel_right hh2, hg2]
  have hh3 : h3 ∈ M24 := by
    simp only [h3_eq, mul_mem_cancel_right hg2, mul_mem_cancel_right hh2, hg2]
  have hg4 : g4 ∈ M24 := by
    simp only [g4_eq, mul_mem_cancel_right hg3, mul_mem_cancel_right (inv_mem hg3),
      mul_mem_cancel_right hh3, mul_mem_cancel_right (inv_mem hh3), inv_mem_iff, hh3]
  have hh4 : h4 ∈ M24 := by
    simp only [h4_eq, mul_mem_cancel_right (inv_mem hg3), mul_mem_cancel_right hh3, hh3]
  have hg5 : g5 ∈ M24 := by
    simp only [g5_eq, mul_mem_cancel_right (inv_mem hg4), mul_mem_cancel_right hh4, inv_mem_iff,
      hg4]
  have hh5 : h5 ∈ M24 := by
    simp only [h5_eq, mul_mem_cancel_right hg4, mul_mem_cancel_right (inv_mem hg4),
      mul_mem_cancel_right hh4, inv_mem_iff, hg4]
  have hk5 : k5 ∈ M24 := by
    simp only [k5_eq, mul_mem_cancel_right (inv_mem hg4), mul_mem_cancel_right hh4,
      mul_mem_cancel_right (inv_mem hh4), inv_mem_iff, hh4]
  have hg6 : g6 ∈ M24 := by
    simp only [g6_eq, mul_mem_cancel_right hh5, mul_mem_cancel_right (inv_mem hk5), hg5]
  exact ⟨ha, hb, hg1, hh1, hg2, hh2, hg3, hh3, hg4, hh4, hg5, hh5, hk5, hg6⟩

/- The representatives of `transversal` as words: for `i < 7`, the list `transversalWords i`
consists of elements of `M24`, written as products of at most three of the tables above and their
inverses, that fix `0, …, i - 1` and send `i` to each point of its basic orbit, in increasing
order. -/
private def transversalWords : ℕ → List (Equiv.Perm (Fin 24))
  | 0 => [1, h1⁻¹ * aTable, g1 * bTable⁻¹, aTable, h1⁻¹ * bTable⁻¹, bTable⁻¹, h2 * bTable⁻¹,
      g2⁻¹ * bTable⁻¹, g1⁻¹ * aTable, h2⁻¹ * aTable, g2⁻¹ * aTable, g2 * aTable, h4⁻¹ * bTable⁻¹,
      h2⁻¹ * bTable⁻¹, h3 * bTable⁻¹, h1 * aTable, h3⁻¹ * aTable, k5⁻¹ * bTable⁻¹,
      g5 * g1⁻¹ * aTable, g3 * bTable⁻¹, h3⁻¹ * bTable⁻¹, h3 * aTable, h2 * aTable, h4 * bTable⁻¹]
  | 1 => [1, h1 * g1, h1, g1⁻¹ * h1⁻¹, h2⁻¹ * g1, g1, g3⁻¹ * g1⁻¹, g2 * g1⁻¹, h2⁻¹ * h1, h4 * g1⁻¹,
      g1⁻¹, g5⁻¹ * h1⁻¹, g1 * g1, g4⁻¹ * g1, h1⁻¹, h2 * g1⁻¹, g4 * g1, h2 * g1, h5 * g1,
      g1⁻¹ * g1⁻¹, h3⁻¹ * g1, g3 * g1, h2⁻¹ * h1⁻¹]
  | 2 => [1, h2⁻¹ * h2⁻¹, g2⁻¹ * g2⁻¹, h2⁻¹ * g2, g2, h4 * g2⁻¹, h5⁻¹ * g2⁻¹, g5⁻¹ * g2⁻¹,
      g4 * g2⁻¹, h3 * g2, g5 * h2, h2, g4⁻¹ * g2, g2 * g2, g4⁻¹ * h2, g4 * g2, h2 * g2, h5 * g2,
      g2⁻¹, h3⁻¹ * g2, h2⁻¹, h2 * g2⁻¹]
  | 3 => [1, h3 * g3⁻¹, g3, h5 * g3, h5⁻¹ * h3, g3 * h3, g3⁻¹, g5 * h3⁻¹, k5 * g3, h4⁻¹ * g3,
      g4⁻¹ * g3⁻¹, h3 * g3, g6 * h3, h3⁻¹, k5⁻¹ * g3, h5 * g3⁻¹, g3 * g3, h3⁻¹ * g3, h3,
      h5⁻¹ * g3⁻¹, h4 * g3]
  | 4 => [1, h4 * g4, h5⁻¹ * g4⁻¹, g6 * g4, g4 * g4, h4⁻¹ * g4, g4 * h4, g6 * h4⁻¹, g4, g5⁻¹ * g4,
      h5 * g4, g5 * g4, g4⁻¹ * g5⁻¹ * g4, g5 * g4⁻¹, g6⁻¹ * g4, g4⁻¹, h4, g5⁻¹ * h4⁻¹, h4⁻¹,
      h4⁻¹ * g4⁻¹]
  | 5 => [1, h5, k5 * g5⁻¹, h5⁻¹ * g5⁻¹, g5, k5, k5⁻¹ * h5⁻¹, k5 * g5, g6⁻¹ * g5, k5⁻¹ * g5⁻¹, k5⁻¹,
      h5 * g5, h5⁻¹, g5⁻¹, g5 * h5, h5⁻¹ * g5]
  | 6 => [1, g6⁻¹, g6]
  | _ => []

/-- Representatives along the base `0, 1, 2, 3, 4, 5, 6`: for `i < 7`, the list `transversal i`
consists of elements of `M24` that fix `0, …, i - 1` and send `i` to each point of its basic
orbit, in increasing order, each given by its encoded tables of images and inverse images. By
`transversal_eq_transversalWords` they are products of at most three of the tables above and their
inverses. -/
@[expose] def transversal : ℕ → List (Equiv.Perm (Fin 24))
  | 0 => [
      ofBitTables 5 24 984818244535754528103549039458486304 984818244535754528103549039458486304,
      ofBitTables 5 24 318761372040381774190576859386757473 716145883039807323114860899041988611,
      ofBitTables 5 24 731757119226047389843796683103673858 878244443567606982275014546552193379,
      ofBitTables 5 24 817395973838868159142633316802379971 817395973838868159142633316802379971,
      ofBitTables 5 24 597985314597536853254350044690143844 418848300037299464946549629773032611,
      ofBitTables 5 24 778400363491633063509805295524133285 938078705133617800621527216201835139,
      ofBitTables 5 24 476881681549289911628412771200160934 546582424779347072172499877470816899,
      ofBitTables 5 24 939199365490018434744443633930357031 695251452417673915298261521225063043,
      ofBitTables 5 24 984331538492150637969135426378675240 984736708841975188624820170766159907,
      ofBitTables 5 24 516778852539498311492019600806128809 560955103990054355451847951862381763,
      ofBitTables 5 24 894580523990289450553666073195984970 178790202855436177084600291170059459,
      ofBitTables 5 24 980786831585136456961106364149535211 966188973782078157370439563632749763,
      ofBitTables 5 24 422525355069472629598250892709077196 811873331659498813516695642798465667,
      ofBitTables 5 24 275761388001265480654131698985876557 509522427835026460733313167562180227,
      ofBitTables 5 24 438994238327632358023639364209223374 666136870348918559261372765492978307,
      ofBitTables 5 24 567834352927519085365554907372863567 178743101235998680235598852620748195,
      ofBitTables 5 24 419813413279152864334212842619154096 386877001680100788550604847459287235,
      ofBitTables 5 24 553549293322423387116713765257615665 646693780918535261934046832516833923,
      ofBitTables 5 24 673220968178785408441611284075524146 523759199895177399624766339144749091,
      ofBitTables 5 24 552008248001802560563282742741062995 797120264129848282210681536829858435,
      ofBitTables 5 24 971082887259844016853506108992525556 967309325570158128671150862971347587,
      ofBitTables 5 24 506959546786788098574370203088457077 185640522297142725234833591239786691,
      ofBitTables 5 24 431062649518157499593362797587604054 457218913974923099335882111701308611,
      ofBitTables 5 24 274219807751029607195266546715870583 16207796901638754318970965777883779]
  | 1 => [
      ofBitTables 5 24 984818244535754528103549039458486304 984818244535754528103549039458486304,
      ofBitTables 5 24 567672578932139436110485563729271872 108652175712711031534744770597717120,
      ofBitTables 5 24 434434544797811022291537707864140896 522703343804975942732858772529650144,
      ofBitTables 5 24 108652175712711031534744770597717120 567672578932139436110485563729271872,
      ofBitTables 5 24 517467894909228472393062273617679520 172752319634862022862119812867594592,
      ofBitTables 5 24 817436350505961095423145850164129984 884900916304075698512419093414679904,
      ofBitTables 5 24 611651047817437970310420611943009504 924372858362189308212137773790998720,
      ofBitTables 5 24 806843631991972403760659219631888640 750712496757913318509421662547619008,
      ofBitTables 5 24 809289776355974105541208962936588576 132825344272276108111469321584725472,
      ofBitTables 5 24 348074801167064719236059206783556928 109625914159636013642215345179766976,
      ofBitTables 5 24 884900916304075698512419093414679904 817436350505961095423145850164129984,
      ofBitTables 5 24 550638956308850122157257934026889600 667788876612271591024937599959018592,
      ofBitTables 5 24 778319139763541733916971754311460256 929792152764001725303448294212734592,
      ofBitTables 5 24 921074102444227842338668216726098368 196558521845210448087945945230349664,
      ofBitTables 5 24 522703343804975942732858772529650144 434434544797811022291537707864140896,
      ofBitTables 5 24 502454204832920508889655757178706432 463709498066873797070136146945332416,
      ofBitTables 5 24 187554913338080735978195760885441056 798460535519783779487389455222052192,
      ofBitTables 5 24 431589854766859271379484516422995520 634132152437305554960228414220805472,
      ofBitTables 5 24 222629483685761017894424695682579040 731392618937521448150280697700160864,
      ofBitTables 5 24 929792152764001725303448294212734592 778319139763541733916971754311460256,
      ofBitTables 5 24 419773294121873002461094947837333152 812638926685488123734754180768404832,
      ofBitTables 5 24 966151848790267538129943198127731392 957342547503037165450644214166984032,
      ofBitTables 5 24 880684189929057276840883154013165280 56763342152888329202191516315360352]
  | 2 => [
      ofBitTables 5 24 984818244535754528103549039458486304 984818244535754528103549039458486304,
      ofBitTables 5 24 718449421961700587496287132711128096 599202257277147993061663425951765536,
      ofBitTables 5 24 881940696794700301839715461830676512 434497880368442977653374607868312608,
      ofBitTables 5 24 880609795066523869914255250863756320 276149288957054443697353081335489568,
      ofBitTables 5 24 522600030421436695696484654370887712 796415025749861053193349947367706656,
      ofBitTables 5 24 404375793181406782202041304574663712 923118858620752143216010948321318944,
      ofBitTables 5 24 274710326373369238292087499698741280 183380497624508370292497564995786784,
      ofBitTables 5 24 317506174817242661763438528481993760 186383509748499700208622061029267488,
      ofBitTables 5 24 194240223874025783564261546714933280 594139686333463509298080307201021984,
      ofBitTables 5 24 968853401700143690194796285208833056 967491719590914586941815146989178912,
      ofBitTables 5 24 543224697657735943263511599371202592 807615543240075187316564449811552288,
      ofBitTables 5 24 626188115789830457603008110580675616 835251660504122401158410446470174752,
      ofBitTables 5 24 181328002807698854250390374550059040 277073584505437608372446742187429920,
      ofBitTables 5 24 434497880368442977653374607868312608 881940696794700301839715461830676512,
      ofBitTables 5 24 958164649007061242759280106966106144 971430113636524528890437706316044320,
      ofBitTables 5 24 362328102733601789833635967667880992 928423698538236426179451370605989920,
      ofBitTables 5 24 803930687201040818296616193998997536 179881802046057411555189873179890720,
      ofBitTables 5 24 610300893100663000568448749965397024 527640636896099502930885098739159072,
      ofBitTables 5 24 796415025749861053193349947367706656 522600030421436695696484654370887712,
      ofBitTables 5 24 819493494613071092343254943772398624 930810141502000914092258737619783712,
      ofBitTables 5 24 835251660504122401158410446470174752 626188115789830457603008110580675616,
      ofBitTables 5 24 424005518479302272019061287636163616 98031639361208611139374366057744416]
  | 3 => [
      ofBitTables 5 24 984818244535754528103549039458486304 984818244535754528103549039458486304,
      ofBitTables 5 24 513130312233101510031436217813436448 511669587560689793673080220811724832,
      ofBitTables 5 24 383280157434642327657467586342455328 797590769016078156694091039462688800,
      ofBitTables 5 24 775790141157916537158828786388764704 566880027127632841153480703317674016,
      ofBitTables 5 24 400034382244720043846844551308478496 475367248839383305980488244302186528,
      ofBitTables 5 24 561685053090392395962319264966510624 442858338059410470639134165329971232,
      ofBitTables 5 24 797590769016078156694091039462688800 383280157434642327657467586342455328,
      ofBitTables 5 24 638780209833003800562529113431410720 797469375534282207735507144122468384,
      ofBitTables 5 24 559968829714018756645816310540109856 548450797785858163940986370744682528,
      ofBitTables 5 24 816055350665396490652730270450845728 221553296372075056611391924720666656,
      ofBitTables 5 24 932447397703961636725237571402500128 279659738349507843267935117653477408,
      ofBitTables 5 24 183325834919310163159975107088549920 522204132906531444282915569008150560,
      ofBitTables 5 24 527795498881185527138465982047553568 486187947361153326547521682238081056,
      ofBitTables 5 24 515462653747992768314619696707536928 770008224508098570916224604729673760,
      ofBitTables 5 24 774439851124537415781356257247004704 714578039150121975714561951634065440,
      ofBitTables 5 24 232969086823073228170526259188140064 183497103266474170618503305363621920,
      ofBitTables 5 24 139600391824092422164253703175505952 227824825790576605470763569236379680,
      ofBitTables 5 24 592641084230239219792667220992722976 841764858608469355819097125558880288,
      ofBitTables 5 24 770008224508098570916224604729673760 515462653747992768314619696707536928,
      ofBitTables 5 24 256213231969448036692735994108774432 586060987493591350842881892702914592,
      ofBitTables 5 24 518507892129688120968919561054947360 139596988788595410073505894060296224]
  | 4 => [
      ofBitTables 5 24 984818244535754528103549039458486304 984818244535754528103549039458486304,
      ofBitTables 5 24 926402410035156450515532307957385248 404577765522795169075022053926602784,
      ofBitTables 5 24 396709459292715532339530271574558752 547245620403413352276397566199957536,
      ofBitTables 5 24 350135408373119744554229673323759648 880598148271369768589966753498499104,
      ofBitTables 5 24 296506505030831431964761253497374752 472872029529714571815602174952572960,
      ofBitTables 5 24 321328754959913741386356822681684000 939013982902630414349158469176756256,
      ofBitTables 5 24 182636979866267158969001938383898656 443148443149310877984371573058013216,
      ofBitTables 5 24 219014945825957391591756468321355808 893658712905180031381877822549231648,
      ofBitTables 5 24 648400934434185252709546878302259232 758300600887835835526072212581877792,
      ofBitTables 5 24 508500462375849386236115846700304416 890815085602930590052750476667095072,
      ofBitTables 5 24 505385852585944084940287934241802272 845670569192013035294796592289253408,
      ofBitTables 5 24 562501117564317622705799588847126560 837842865304953728084405731401500704,
      ofBitTables 5 24 186382178058255905582489558455519264 673237336293339082267006234237437984,
      ofBitTables 5 24 480661664769173249955387183067138080 603002838932325972267470984853948448,
      ofBitTables 5 24 880529300312506678388079643209074720 840800323324553802795456722860345376,
      ofBitTables 5 24 758300600887835835526072212581877792 648400934434185252709546878302259232,
      ofBitTables 5 24 794755176063269281786664444256946208 227818019336310417608549579624646688,
      ofBitTables 5 24 847282865898423397187178941824206880 889372899071905107827869350547785760,
      ofBitTables 5 24 227818019336310417608549579624646688 794755176063269281786664444256946208,
      ofBitTables 5 24 443148443149310877984371573058013216 182636979866267158969001938383898656]
  | 5 => [
      ofBitTables 5 24 984818244535754528103549039458486304 984818244535754528103549039458486304,
      ofBitTables 5 24 676764654522778485313617378611922976 439043429113455168428019335026542624,
      ofBitTables 5 24 963756063580986241276476805842307104 963756063580986241276476805842307104,
      ofBitTables 5 24 673931686848794317345434590521690144 441678989762420979843376876613634080,
      ofBitTables 5 24 673301894795940552443675286444279840 442898392926131680349049105873471520,
      ofBitTables 5 24 693424221344253763708424730760546336 444528795548448088640049156766926880,
      ofBitTables 5 24 682325199199483746910844485300750368 427864583667154075815103828431308832,
      ofBitTables 5 24 434463377591003469465723336659142688 692457209937126642073112765928671264,
      ofBitTables 5 24 432955117134899299722682105377949728 688484469824104575927506391992993824,
      ofBitTables 5 24 683662532090599557562770674092705824 424048878723800795602124099505195040,
      ofBitTables 5 24 444528795548448088640049156766926880 693424221344253763708424730760546336,
      ofBitTables 5 24 440420174456236883720813339643840544 675703015752946826823929466493962272,
      ofBitTables 5 24 439043429113455168428019335026542624 676764654522778485313617378611922976,
      ofBitTables 5 24 442898392926131680349049105873471520 673301894795940552443675286444279840,
      ofBitTables 5 24 441678989762420979843376876613634080 673931686848794317345434590521690144,
      ofBitTables 5 24 962628063874469147314640689217767456 962628063874469147314640689217767456]
  | 6 => [
      ofBitTables 5 24 984818244535754528103549039458486304 984818244535754528103549039458486304,
      ofBitTables 5 24 687017433738808091105162297172133920 430289315157808703429931904287213600,
      ofBitTables 5 24 430289315157808703429931904287213600 687017433738808091105162297172133920]
  | _ => []

private theorem transversal_eq_transversalWords :
    ∀ i < 7, transversal i = transversalWords i := by
  intro i hi
  interval_cases i <;> decide +kernel

/-- The representatives along the base lie in `M24`. -/
theorem mem_transversal : ∀ i < 7, ∀ r ∈ transversal i, r ∈ M24 := by
  obtain ⟨ha, hb, hg1, hh1, hg2, hh2, hg3, hh3, hg4, hh4, hg5, hh5, hk5, hg6⟩ := tables_mem
  intro i hi
  rw [transversal_eq_transversalWords i hi]
  interval_cases i <;>
  simp only [transversalWords, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, mul_mem_cancel_right ha, mul_mem_cancel_right (inv_mem hb),
    mul_mem_cancel_right hg1, mul_mem_cancel_right (inv_mem hg1), mul_mem_cancel_right hh1,
    mul_mem_cancel_right (inv_mem hh1), mul_mem_cancel_right hg2,
    mul_mem_cancel_right (inv_mem hg2), mul_mem_cancel_right hh2,
    mul_mem_cancel_right (inv_mem hh2), mul_mem_cancel_right hg3,
    mul_mem_cancel_right (inv_mem hg3), mul_mem_cancel_right hh3,
    mul_mem_cancel_right (inv_mem hh3), mul_mem_cancel_right hg4,
    mul_mem_cancel_right (inv_mem hg4), mul_mem_cancel_right hh4,
    mul_mem_cancel_right (inv_mem hh4), mul_mem_cancel_right hg5,
    mul_mem_cancel_right (inv_mem hg5), mul_mem_cancel_right hh5,
    mul_mem_cancel_right (inv_mem hh5), inv_mem_iff, one_mem, ha, hb, hg1, hh1, hg2, hh2, hg3, hh3,
    hg4, hh4, hg5, hh5, hk5, hg6, and_self]

/-- The lists `transversal 0, …, transversal 6` are nonempty, their elements fix all earlier
base points `0, …, i - 1`, and their images of `i` are distinct. -/
theorem transversalCheck_eq_true :
    TauCeti.transversalCheck (Fin.ofNat 24) transversal 7 = true := by
  decide +kernel

/-- The ATLAS generator `M24.a` sifts through `transversal`. -/
theorem sift_a : TauCeti.sift (Fin.ofNat 24) transversal 0 7 1 a = true := by
  rw [← aTable_eq]
  decide +kernel

/-- The ATLAS generator `M24.b` sifts through `transversal`. -/
theorem sift_b : TauCeti.sift (Fin.ofNat 24) transversal 0 7 1 b = true := by
  rw [← bTable_eq]
  decide +kernel

/-- The sifting check for one pair of levels `i ≤ j`: every product `s * r` of an element `s` of
`transversal j` with an element `r` of `transversal i` sifts through the lists from the `i`-th on.
The body is exposed so that `decide` can run the check in an importing module. -/
@[expose] def siftPairCheck (i j : ℕ) : Bool :=
  (transversal j).all fun s ↦ (transversal i).all fun r ↦
    TauCeti.sift (Fin.ofNat 24) transversal i (7 - i) 1 (s * r)

/-- The pair check `siftPairCheck i j` succeeds exactly when every product `s * r` of an
element `s` of `transversal j` with an element `r` of `transversal i` sifts from level `i` on. -/
@[simp]
theorem siftPairCheck_eq_true_iff (i j : ℕ) :
    siftPairCheck i j = true ↔ ∀ s ∈ transversal j, ∀ r ∈ transversal i,
      TauCeti.sift (Fin.ofNat 24) transversal i (7 - i) 1 (s * r) = true := by
  simp only [siftPairCheck, List.all_eq_true]

end M24

end TauCeti.Sporadic
