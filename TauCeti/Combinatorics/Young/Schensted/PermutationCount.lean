/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.RSK
public import TauCeti.Combinatorics.Young.Schensted.Descent
public import TauCeti.Combinatorics.Young.Schensted.GreeneTheorem
import TauCeti.Data.Fintype.BigOperators

/-!
# Counting permutations by their longest subsequences

A permutation `σ` of `Fin n` is read as the word `σ(0) ⋯ σ(n - 1)`. The Robinson--Schensted
correspondence matches the permutations whose insertion tableau has shape `μ` with the pairs of
standard Young tableaux of shape `μ`, so there are `(f^μ)²` of them, where `f^μ` is the number of
standard Young tableaux of shape `μ`. Hence the permutations whose shape has a given property are
counted by a sum of squares (`Nat.card_perm_wordShape`).

By Greene's theorem the length `is(σ)` of a longest increasing subsequence of `σ` is the length of
the first row of the shape, and the length `ds(σ)` of a longest decreasing subsequence is the length
of its first column. So the numbers of permutations with given `is(σ)`, with given `ds(σ)`, or with
both given, are sums of squares over the shapes with a first row, or a first column, of the given
length. For example, the shapes `(1, 1, 1)`, `(2, 1)` and `(3)` have `1`, `2` and `1` standard Young
tableaux, so `is(σ)` is `1`, `2` and `3` for `1`, `4` and `1` of the permutations of three letters.

The numbers `is(σ)` and `ds(σ)` are the Greene invariants `(List.ofFn σ).maxUnionLength (· ≤ ·) 1`
and `(List.ofFn σ).maxUnionLength (· > ·) 1` (see `List.le_maxUnionLength_one_iff`). The letters of
a permutation are distinct, so its weakly increasing subsequences are strictly increasing.

With the descent set of the inverse fixed to `S` and that of the permutation fixed to `T`,
the count for given `is(σ)` and `ds(σ)` is instead a sum of products `d_μ(S) d_μ(T)` over
the same shapes. Here `d_μ(S)` counts standard tableaux of shape `μ` with descent set `S`.

## Main statements

* `Nat.card_perm_wordShape`: the number of permutations whose shape has a given property.
* `Nat.card_perm_maxUnionLength_le_eq`, `Nat.card_perm_maxUnionLength_gt_eq`: the number of
  permutations with a given `is(σ)`, and with a given `ds(σ)`.
* `Nat.card_perm_maxUnionLength_eq`: the number of permutations with given `is(σ)` and `ds(σ)`.
* `Nat.card_perm_descentSet_pair_maxUnionLength`: the count with both lengths and both
  descent sets fixed.

## References

* C. Schensted, *Longest increasing and decreasing subsequences*, Canadian Journal of Mathematics 13
  (1961), 179–191.
* C. Greene, *An extension of Schensted's theorem*, Advances in Math. 14 (1974), 254–265.
* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Cambridge University Press (1999),
  Corollaries 7.23.12 and 7.23.18 and Proposition 7.23.20.
* C. Defant, AxiomMath/EnumerativeCombinatorics,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0. In
  `EnumerativeCombinatorics/YoungTableau/Schensted.lean`,
  `EnumerativeCombinatorics.card_filter_lisLength_eq` is `Nat.card_perm_maxUnionLength_le_eq`,
  `EnumerativeCombinatorics.card_lisLength_ldsLength_eq_sum_numSYT_sq` is
  `Nat.card_perm_maxUnionLength_eq`, and
  `EnumerativeCombinatorics.sum_filter_rskShape_eq_sum_partition`, which also records the two
  descent sets, is the model for `Nat.card_perm_wordShape`.
  The restricted-shape summation in `sum_card_descentSet_fundamentalQSym_eq_sum_schurFun`
  also gives the descent-refined count, by taking a fixed pair of descent sets.
-/

public section

open Finset TauCeti

namespace Nat

/-- **Counting permutations by shape**: the permutations of `Fin n` whose insertion tableau has a
shape with the property `p` number `∑ (f^μ)²`, summed over the partitions `μ` of `n` whose diagram
has the property `p`, where `f^μ` is the number of standard Young tableaux of shape `μ`. -/
theorem card_perm_wordShape (n : ℕ) (p : YoungDiagram → Prop) [DecidablePred p] :
    #{σ : Equiv.Perm (Fin n) | p (List.ofFn σ).wordShape} =
      ∑ μ : n.Partition with p (YoungDiagram.ofPartition μ),
        standardCount (YoungDiagram.ofPartition μ) ^ 2 := by
  simpa [standardCount_def, sq] using
    Fintype.card_filter_equiv_sigma (rsk n).symm fun μ => p (YoungDiagram.ofPartition μ)

/-- **Permutations by the length of a longest increasing subsequence**: the permutations of `Fin n`
whose longest increasing subsequences have length `p` number `∑ (f^μ)²`, summed over the partitions
`μ` of `n` with first row of length `p`. -/
theorem card_perm_maxUnionLength_le_eq (n p : ℕ) :
    #{σ : Equiv.Perm (Fin n) | (List.ofFn σ).maxUnionLength (· ≤ ·) 1 = p} =
      ∑ μ : n.Partition with (YoungDiagram.ofPartition μ).rowLen 0 = p,
        standardCount (YoungDiagram.ofPartition μ) ^ 2 := by
  simpa only [List.maxUnionLength_le_eq_sum_rowLen, sum_range_one] using
    card_perm_wordShape n fun μ => μ.rowLen 0 = p

/-- **Permutations by the length of a longest decreasing subsequence**: the permutations of `Fin n`
whose longest decreasing subsequences have length `q` number `∑ (f^μ)²`, summed over the partitions
`μ` of `n` with `q` rows. -/
theorem card_perm_maxUnionLength_gt_eq (n q : ℕ) :
    #{σ : Equiv.Perm (Fin n) | (List.ofFn σ).maxUnionLength (· > ·) 1 = q} =
      ∑ μ : n.Partition with (YoungDiagram.ofPartition μ).colLen 0 = q,
        standardCount (YoungDiagram.ofPartition μ) ^ 2 := by
  simpa only [List.maxUnionLength_gt_eq_sum_colLen, sum_range_one] using
    card_perm_wordShape n fun μ => μ.colLen 0 = q

/-- **Permutations by the lengths of longest increasing and decreasing subsequences**: the
permutations of `Fin n` whose longest increasing subsequences have length `p` and whose longest
decreasing subsequences have length `q` number `∑ (f^μ)²`, summed over the partitions `μ` of `n`
with first row of length `p` and with `q` rows. -/
theorem card_perm_maxUnionLength_eq (n p q : ℕ) :
    #{σ : Equiv.Perm (Fin n) | (List.ofFn σ).maxUnionLength (· ≤ ·) 1 = p ∧
        (List.ofFn σ).maxUnionLength (· > ·) 1 = q} =
      ∑ μ : n.Partition with (YoungDiagram.ofPartition μ).rowLen 0 = p ∧
          (YoungDiagram.ofPartition μ).colLen 0 = q,
        standardCount (YoungDiagram.ofPartition μ) ^ 2 := by
  simpa only [List.maxUnionLength_le_eq_sum_rowLen, List.maxUnionLength_gt_eq_sum_colLen,
    sum_range_one] using card_perm_wordShape n fun μ => μ.rowLen 0 = p ∧ μ.colLen 0 = q

/-- **Pairs of descent sets, refined by longest subsequences**: the permutations `σ` of `Fin n`
with `Des(σ⁻¹) = S`, `Des(σ) = T`, longest increasing subsequence of length `p` and longest
decreasing subsequence of length `q` number `∑ d_μ(S) d_μ(T)` over the partitions `μ` of `n`
whose diagram has first row `p` and first column `q`. Here `d_μ(S)` counts standard tableaux
of shape `μ` with descent set `S`. The weakly increasing filter measures the strictly
increasing length because the letters of `σ` are distinct. -/
theorem card_perm_descentSet_pair_maxUnionLength (n p q : ℕ) (S T : Finset ℕ) :
    #{σ : Equiv.Perm (Fin n) |
        descentSet ⇑σ⁻¹ = S ∧ descentSet σ = T ∧
          (List.ofFn σ).maxUnionLength (· ≤ ·) 1 = p ∧
            (List.ofFn σ).maxUnionLength (· > ·) 1 = q} =
      ∑ μ : n.Partition with
          (YoungDiagram.ofPartition μ).rowLen 0 = p ∧
            (YoungDiagram.ofPartition μ).colLen 0 = q,
        standardDescentCount (YoungDiagram.ofPartition μ) S *
          standardDescentCount (YoungDiagram.ofPartition μ) T := by
  classical
  simp only [List.maxUnionLength_le_eq_sum_rowLen, List.maxUnionLength_gt_eq_sum_colLen,
    sum_range_one, ← Equiv.Perm.ofPartition_rsk_apply, ← card_perm_rsk_fst_eq_descentSet_pair]
  have h := Finset.sum_card_fiberwise_eq_card_filter
    ({σ : Equiv.Perm (Fin n) | descentSet ⇑σ⁻¹ = S ∧ descentSet σ = T})
    ({μ : n.Partition |
      (YoungDiagram.ofPartition μ).rowLen 0 = p ∧
        (YoungDiagram.ofPartition μ).colLen 0 = q})
    (fun σ : Equiv.Perm (Fin n) => (rsk n σ).1)
  simpa only [Finset.filter_filter, Finset.mem_filter, Finset.mem_univ, true_and,
    and_assoc, and_left_comm, and_comm] using h.symm

end Nat
