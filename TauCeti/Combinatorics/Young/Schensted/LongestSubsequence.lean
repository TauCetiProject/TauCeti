/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Schensted.Descent
public import TauCeti.Combinatorics.Young.Schensted.GreeneTheorem
import TauCeti.Combinatorics.Young.Schensted.WordShape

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

## Main definitions

* `Equiv.Perm.longestIncreasingLength`: the length of a longest weakly increasing subsequence.
* `Equiv.Perm.longestDecreasingLength`: the length of a longest strictly decreasing subsequence.

## Main results

* `Equiv.Perm.longestIncreasingLength_eq_rowLen_zero`,
  `Equiv.Perm.longestDecreasingLength_eq_colLen_zero`: the two lengths are the first row and the
  first column of the Robinson–Schensted shape.
* `TauCeti.card_perm_descentSet_pair_longest`: the refinement of the count of pairs of descent
  sets by these two lengths.

## References

* C. Schensted, *Longest increasing and decreasing subsequences*, Canadian Journal of Mathematics
  13 (1961), 179–191.
* C. Greene, *An extension of Schensted's theorem*, Advances in Math. 14 (1974), 254–265.
* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, §7.23, Proposition 7.23.20.
-/

public section

open Finset List

namespace Equiv.Perm

variable {n : ℕ}

/-- The length of a longest weakly increasing subsequence of a permutation, read in one-line
notation. For a permutation this is the same as the length of a longest strictly increasing
subsequence. -/
noncomputable def longestIncreasingLength (σ : Equiv.Perm (Fin n)) : ℕ :=
  (ofFn σ).maxUnionLength (· ≤ ·) 1

/-- The length of a longest strictly decreasing subsequence of a permutation, read in one-line
notation. -/
noncomputable def longestDecreasingLength (σ : Equiv.Perm (Fin n)) : ℕ :=
  (ofFn σ).maxUnionLength (· > ·) 1

/-- The shape of the insertion tableau of a permutation is the Young diagram of its
Robinson–Schensted shape. -/
private theorem wordShape_ofFn (σ : Equiv.Perm (Fin n)) :
    (ofFn σ).wordShape = YoungDiagram.ofPartition (TauCeti.rsk n σ).1 :=
  YoungDiagram.rowLen_injective <| funext fun r => by
    rw [rowLen_wordShape, ← List.getD_map (f := length) (d := []), List.length_nil,
      ← rowLens_ofPartition_rsk_apply, YoungDiagram.getD_rowLens]

/-- **Schensted's theorem for increasing subsequences**: the length of a longest increasing
subsequence of `σ` is the first row of its Robinson–Schensted shape. -/
theorem longestIncreasingLength_eq_rowLen_zero (σ : Equiv.Perm (Fin n)) :
    σ.longestIncreasingLength = (YoungDiagram.ofPartition (TauCeti.rsk n σ).1).rowLen 0 := by
  rw [longestIncreasingLength, maxUnionLength_le_eq_sum_rowLen, sum_range_one, wordShape_ofFn]

/-- **Schensted's theorem for decreasing subsequences**: the length of a longest decreasing
subsequence of `σ` is the first column of its Robinson–Schensted shape. -/
theorem longestDecreasingLength_eq_colLen_zero (σ : Equiv.Perm (Fin n)) :
    σ.longestDecreasingLength = (YoungDiagram.ofPartition (TauCeti.rsk n σ).1).colLen 0 := by
  rw [longestDecreasingLength, maxUnionLength_gt_eq_sum_colLen, sum_range_one, wordShape_ofFn]

end Equiv.Perm

namespace TauCeti

open Equiv.Perm

/-- **Pairs of descent sets, refined by longest subsequences**: the permutations `σ` of `Fin n`
with `Des(σ⁻¹) = S`, `Des(σ) = T`, longest increasing subsequence of length `p` and longest
decreasing subsequence of length `q` number `∑ d_μ(S) d_μ(T)` over the partitions `μ` of `n`
whose diagram has first row `p` and first column `q`. -/
theorem card_perm_descentSet_pair_longest (n p q : ℕ) (S T : Finset ℕ) :
    #{σ : Equiv.Perm (Fin n) |
        descentSet ⇑σ⁻¹ = S ∧ descentSet σ = T ∧
          σ.longestIncreasingLength = p ∧ σ.longestDecreasingLength = q} =
      ∑ μ : n.Partition with
          (YoungDiagram.ofPartition μ).rowLen 0 = p ∧
            (YoungDiagram.ofPartition μ).colLen 0 = q,
        standardDescentCount (YoungDiagram.ofPartition μ) S *
          standardDescentCount (YoungDiagram.ofPartition μ) T := by
  rw [card_filter]
  have hsum :
      ∑ σ : Equiv.Perm (Fin n),
          (if descentSet ⇑σ⁻¹ = S ∧ descentSet σ = T ∧
              σ.longestIncreasingLength = p ∧ σ.longestDecreasingLength = q then
            (1 : ℕ) else 0) =
        ∑ σ : Equiv.Perm (Fin n),
          (if descentSet ⇑σ⁻¹ = S ∧ descentSet σ = T ∧
              (YoungDiagram.ofPartition (rsk n σ).1).rowLen 0 = p ∧
                (YoungDiagram.ofPartition (rsk n σ).1).colLen 0 = q then
            (1 : ℕ) else 0) :=
    sum_congr rfl fun σ _ => by
      simp [longestIncreasingLength_eq_rowLen_zero, longestDecreasingLength_eq_colLen_zero]
  rw [hsum, sum_perm_descentSet_inv_descentSet n fun ν A B =>
      if A = S ∧ B = T ∧ (YoungDiagram.ofPartition ν).rowLen 0 = p ∧
          (YoungDiagram.ofPartition ν).colLen 0 = q then (1 : ℕ) else 0,
    sum_filter]
  refine sum_congr rfl fun μ _ => ?_
  by_cases hμ : (YoungDiagram.ofPartition μ).rowLen 0 = p ∧
      (YoungDiagram.ofPartition μ).colLen 0 = q
  · rw [ite_eq_left hμ, standardDescentCount_def, standardDescentCount_def, card_filter,
      card_filter]
    simp only [hμ, and_true]
    rw [sum_mul]
    refine sum_congr rfl fun P _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun Q _ => ?_
    by_cases hP : P.descents = S <;> by_cases hQ : Q.descents = T <;> simp [hP, hQ]
  · rw [ite_eq_right hμ]
    refine sum_eq_zero fun P _ => sum_eq_zero fun Q _ => ?_
    exact ite_eq_right fun h => hμ ⟨h.2.2.1, h.2.2.2⟩

end TauCeti
