/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Schensted.Descent
public import TauCeti.Combinatorics.Young.Schensted.GreeneTheorem

/-!
# Longest increasing and decreasing subsequences of a permutation

A permutation `σ` of `Fin n`, read in one-line notation, has a longest weakly increasing
subsequence and a longest strictly decreasing subsequence. Their lengths are the Greene
invariants `I_1` and `D_1` of the word of `σ`. By Greene's theorem and Schensted's theorem these
lengths are the first row and the first column of the shape of the Robinson–Schensted tableaux of
`σ`.

The lengths refine the count of permutations by the descent sets of the permutation and of its
inverse: the permutations with `Des(σ⁻¹) = S`, `Des(σ) = T`, longest increasing subsequence of
length `p` and longest decreasing subsequence of length `q` number
`∑ d_μ(S) d_μ(T)` over the partitions `μ` of `n` whose diagram has first row `p` and first column
`q`.

For example, `σ = 1 2 0` has longest increasing subsequence of length `2` and longest decreasing
subsequence of length `2`, matching the shape `(2, 1)`.

## Main result

* `TauCeti.card_perm_descentSet_pair_longest`: the refinement of the count of pairs of descent
  sets by these two lengths, expressed using `List.maxUnionLength`.

## References

* C. Schensted, *Longest increasing and decreasing subsequences*, Canadian Journal of Mathematics
  13 (1961), 179–191.
* C. Greene, *An extension of Schensted's theorem*, Advances in Math. 14 (1974), 254–265.
* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, §7.23, Proposition 7.23.20.
-/

public section

open Finset List

namespace TauCeti

/-- **Pairs of descent sets, refined by longest subsequences**: the permutations `σ` of `Fin n`
with `Des(σ⁻¹) = S`, `Des(σ) = T`, longest increasing subsequence of length `p` and longest
decreasing subsequence of length `q` number `∑ d_μ(S) d_μ(T)` over the partitions `μ` of `n`
whose diagram has first row `p` and first column `q`. -/
theorem card_perm_descentSet_pair_longest (n p q : ℕ) (S T : Finset ℕ) :
    #{σ : Equiv.Perm (Fin n) |
        descentSet ⇑σ⁻¹ = S ∧ descentSet σ = T ∧
          (ofFn σ).maxUnionLength (· ≤ ·) 1 = p ∧
            (ofFn σ).maxUnionLength (· > ·) 1 = q} =
      ∑ μ : n.Partition with
          (YoungDiagram.ofPartition μ).rowLen 0 = p ∧
            (YoungDiagram.ofPartition μ).colLen 0 = q,
        standardDescentCount (YoungDiagram.ofPartition μ) S *
          standardDescentCount (YoungDiagram.ofPartition μ) T := by
  classical
  simp only [maxUnionLength_le_eq_sum_rowLen, maxUnionLength_gt_eq_sum_colLen, sum_range_one,
    ← Equiv.Perm.ofPartition_rsk_apply, ← card_perm_rsk_fst_eq_descentSet_pair]
  have h := Finset.sum_card_fiberwise_eq_card_filter
    ({σ : Equiv.Perm (Fin n) | descentSet ⇑σ⁻¹ = S ∧ descentSet σ = T})
    ({μ : n.Partition |
      (YoungDiagram.ofPartition μ).rowLen 0 = p ∧
        (YoungDiagram.ofPartition μ).colLen 0 = q})
    (fun σ : Equiv.Perm (Fin n) => (rsk n σ).1)
  simp only [Finset.filter_filter, Finset.mem_filter, Finset.mem_univ, true_and] at h
  convert h.symm using 2
  · ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  · congr 1
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    tauto

end TauCeti
