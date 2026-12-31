/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.InvariantRelation.BitMask

/-!
# Permutations that switch a graph kept as bit masks

Seidel switching of a graph with respect to a set `s` of points exchanges adjacency and
non-adjacency between the points of `s` and the other points, and keeps it otherwise: the switched
graph has the edge between `x` and `y` exactly when an odd number of the statements "`x` and `y` are
adjacent", "`x` is in `s`" and "`y` is in `s`" hold. A permutation that maps a graph onto a switched
graph preserves the two-graph of the graph, the set of the triples of points with an odd number of
edges.

The graph is kept as the function `row : ℕ → ℕ` that gives the bit mask of the neighbours of a
point, as in `TauCeti/GroupTheory/Perm/InvariantRelation/BitMask`, and `s` as a bit mask. In terms
of the rows, switching replaces the row of a point `x` outside `s` by its exclusive or with `s`,
and the row of a point in `s` by the complement of that.

## Main declarations

* `TauCeti.testBit_bitRow_apply_apply_of_deltaSwaps_switch`: a permutation switches a graph with
  respect to `s` when a composition of delta swaps moves the bits of a mask as the permutation moves
  the points, and sends the switched row of every point to the row of its image. The case `s = 0` is
  `TauCeti.testBit_bitRow_apply_apply_of_deltaSwaps`.

## References

* D. E. Taylor, *Regular 2-graphs*, Proc. London Math. Soc. (3) 35 (1977), 257–274.
-/

public section

namespace TauCeti

/-- **A permutation switches a graph kept as bit masks when a composition of delta swaps carries it
out on the switched rows.** The rows and the set `s` are masks of `n` bits; the composition `l` of
delta swaps sends the bit of every point to the bit of its image under `g`, and the row of every
point `x`, switched with respect to `s`, to the row of `g x`. The switched row of `x` is the
exclusive or of the row with `s`, complemented when `x` is in `s`. -/
theorem testBit_bitRow_apply_apply_of_deltaSwaps_switch {n : ℕ} {row : ℕ → ℕ} {l : List (ℕ × ℕ)}
    {g : Equiv.Perm (Fin n)} {s : ℕ} (hs : s < 2 ^ n) (hrow : ∀ x : Fin n, row x < 2 ^ n)
    (hbit : ∀ x : Fin n, Nat.deltaSwaps l (2 ^ (x : ℕ)) = 2 ^ (g x : ℕ))
    (hl : ∀ x : Fin n, Nat.deltaSwaps l
      (row x ^^^ s ^^^ (bif s.testBit x then 2 ^ n - 1 else 0)) = row (g x)) (x y : Fin n) :
    (row (g x)).testBit (g y) = ((row x).testBit y ^^ s.testBit x ^^ s.testBit y) := by
  have hmask : (bif s.testBit x then 2 ^ n - 1 else 0) < 2 ^ n := by
    cases s.testBit x
    exacts [Nat.two_pow_pos n, Nat.sub_one_lt (Nat.two_pow_pos n).ne']
  have hbit_mask : (bif s.testBit x then 2 ^ n - 1 else 0).testBit y = s.testBit x := by
    cases s.testBit x
    exacts [Nat.zero_testBit y, (Nat.testBit_two_pow_sub_one n y).trans (decide_eq_true y.isLt)]
  have h := testBit_deltaSwaps_apply hbit
    (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (hrow x) hs) hmask) y
  rwa [hl, Nat.testBit_xor, Nat.testBit_xor, hbit_mask, Bool.xor_right_comm] at h

end TauCeti
