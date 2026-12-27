/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Descent.Class
public import TauCeti.Combinatorics.Enumerative.IncreasingTree.Children
public import TauCeti.Combinatorics.Enumerative.Zigzag
import TauCeti.Combinatorics.Enumerative.Descent.Periodic

/-!
# André's theorem: the zigzag numbers count alternating permutations

The alternating permutations of `Fin n`, those with `σ 0 > σ 1 < σ 2 > ⋯`, are counted by the Euler
zigzag number `E_n`, and so are the reverse alternating ones, with `σ 0 < σ 1 > σ 2 < ⋯`. In terms
of the number `β_n(S)` of permutations of `Fin n` with descent set `S`, `TauCeti.betaDescent n S`,
this says that `β_n(S) = E_n` when `S` is the set of the odd or of the even numbers in
`{1, …, n - 1}`. For odd `n` the zigzag number `E_n` therefore also counts the complete increasing
binary trees labeled by `Fin n`.

## Main results

* `TauCeti.betaDescent_filter_even_eq_zigzag`, `TauCeti.betaDescent_filter_odd_eq_zigzag`: the
  numbers `β_n(S)` for the even and for the odd numbers in `{1, …, n - 1}` are `E_n`.
* `TauCeti.card_filter_isAlternating_eq_zigzag`,
  `TauCeti.card_filter_isReverseAlternating_eq_zigzag`: **André's theorem**, there are `E_n`
  alternating and `E_n` reverse alternating permutations of `Fin n`.
* `TauCeti.ncard_increasingBinaryTrees_isComplete_eq_zigzag`: for odd `n`, there are `E_n` complete
  increasing binary trees labeled by `Fin n`.

## Implementation notes

The descent classes of the even numbers and the zigzag numbers satisfy the same recursion, which
gives the term of index `n` from the terms of even index below `n`
(`TauCeti.betaDescent_filter_dvd_eq_sum` with `k = 2`, and `TauCeti.zigzag_eq_sum_even`).

## References

* D. André, *Sur les permutations alternées*, Journal de Mathématiques Pures et Appliquées (3) 7
  (1881), 167–184.
* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §1.6.1, Proposition 1.6.1,
  pp. 54–55, and Proposition 1.5.3, p. 52.
* The statements on reverse alternating permutations and on complete trees follow
  `eulerNumber_eq_card_isReverseAlternating` in
  `EnumerativeCombinatorics/Permutation/DescentSet.lean` and `ncard_complete_increasingBinaryTree`
  in `EnumerativeCombinatorics/Permutation/IncreasingTree.lean` of
  AxiomMath/EnumerativeCombinatorics by Colin Defant (Apache-2.0), commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa. There the Euler number is defined as the number of
  alternating permutations.
-/

public section

open Finset

namespace TauCeti

/-- The permutations of `Fin n` whose descent positions, counted from `1`, are the even numbers in
`{1, …, n - 1}` are counted by the zigzag number `E_n`. -/
@[simp]
theorem betaDescent_filter_even_eq_zigzag (n : ℕ) :
    betaDescent n {s ∈ Icc 1 (n - 1) | Even s} = zigzag n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have h := betaDescent_filter_dvd_eq_sum (k := 2) hn n.le_succ
    simp only [← even_iff_two_dvd] at h
    rw [← Int.natCast_inj, h, zigzag_eq_sum_even hn.ne']
    exact sum_congr rfl fun j hj ↦ by rw [ih j (mem_range.1 (mem_filter.1 hj).1)]

/-- The permutations of `Fin n` whose descent positions, counted from `1`, are the odd numbers in
`{1, …, n - 1}` are counted by the zigzag number `E_n`. -/
@[simp]
theorem betaDescent_filter_odd_eq_zigzag (n : ℕ) :
    betaDescent n {s ∈ Icc 1 (n - 1) | Odd s} = zigzag n := by
  rw [← betaDescent_filter_even_eq_zigzag, ← betaDescent_Icc_sdiff (filter_subset _ _),
    ← filter_not]
  simp only [Nat.not_odd_iff_even]

/-- **André's theorem**: the alternating permutations of `Fin n`, those with
`σ 0 > σ 1 < σ 2 > ⋯`, are counted by the zigzag number `E_n`. -/
@[simp]
theorem card_filter_isAlternating_eq_zigzag (n : ℕ) :
    #{σ : Equiv.Perm (Fin n) | IsAlternating σ} = zigzag n := by
  simp only [isAlternating_iff_descentSubset_eq, ← betaDescent_def,
    betaDescent_filter_odd_eq_zigzag]

/-- **André's theorem** for reverse alternating permutations: the permutations of `Fin n` with
`σ 0 < σ 1 > σ 2 < ⋯` are counted by the zigzag number `E_n`. -/
@[simp]
theorem card_filter_isReverseAlternating_eq_zigzag (n : ℕ) :
    #{σ : Equiv.Perm (Fin n) | IsReverseAlternating σ} = zigzag n := by
  simp only [isReverseAlternating_iff_descentSubset_eq, ← betaDescent_def,
    betaDescent_filter_even_eq_zigzag]

/-- For odd `n`, the complete increasing binary trees labeled by `Fin n`, those in which every
vertex has no child or two children, are counted by the zigzag number `E_n`. For even `n ≥ 2` there
are none, by `BinaryTree.IsComplete.odd_numNodes`. -/
theorem ncard_increasingBinaryTrees_isComplete_eq_zigzag {n : ℕ} (hn : Odd n) :
    {t ∈ increasingBinaryTrees n | t.IsComplete}.ncard = zigzag n := by
  rw [ncard_increasingBinaryTrees_isComplete hn, card_filter_isAlternating_eq_zigzag]

end TauCeti
