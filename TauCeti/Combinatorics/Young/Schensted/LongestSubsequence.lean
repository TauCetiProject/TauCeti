/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Schensted.Descent
public import TauCeti.Combinatorics.Young.Schensted.GreeneTheorem
import Mathlib.Data.List.Pairwise
import TauCeti.Data.List.Sort
import TauCeti.Combinatorics.Young.Schensted.Growth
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

* `Equiv.Perm.longestIncreasingLength_def`, `Equiv.Perm.longestDecreasingLength_def`: the two
  lengths unfold to Greene's `maxUnionLength`.
* `Equiv.Perm.longestIncreasingLength_eq_maxUnionLength_lt`: weakly and strictly increasing
  subsequences have the same longest length.
* `Equiv.Perm.le_longestIncreasingLength_iff`, `Equiv.Perm.le_longestDecreasingLength_iff`:
  `m` is at most the length exactly when the one-line notation has a strictly increasing,
  respectively strictly decreasing, subsequence of length `m`.
* `Equiv.Perm.longestIncreasingLength_eq_rowLen_zero`,
  `Equiv.Perm.longestDecreasingLength_eq_colLen_zero`: the two lengths are the first row and the
  first column of the Robinson–Schensted shape.
* `TauCeti.sum_perm_longestLength_descentSet`: a sum over permutations of a function of the two
  lengths and the two descent sets is a sum over tableau pairs of each shape.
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

/-- Unfolds `Equiv.Perm.longestIncreasingLength`. -/
theorem longestIncreasingLength_def (σ : Equiv.Perm (Fin n)) :
    σ.longestIncreasingLength = (ofFn σ).maxUnionLength (· ≤ ·) 1 :=
  (rfl)

/-- Unfolds `Equiv.Perm.longestDecreasingLength`. -/
theorem longestDecreasingLength_def (σ : Equiv.Perm (Fin n)) :
    σ.longestDecreasingLength = (ofFn σ).maxUnionLength (· > ·) 1 :=
  (rfl)

/-- **Weakly and strictly increasing subsequences have the same length**: a permutation has no
repeated values, so a weakly increasing subsequence is strictly increasing. -/
theorem longestIncreasingLength_eq_maxUnionLength_lt (σ : Equiv.Perm (Fin n)) :
    σ.longestIncreasingLength = (ofFn σ).maxUnionLength (· < ·) 1 := by
  have hnodup : (ofFn σ).Nodup := nodup_ofFn.2 σ.injective
  refine eq_of_forall_le_iff fun m => ?_
  simp only [longestIncreasingLength_def, le_maxUnionLength_one_iff, ← sortedLE_iff_pairwise,
    ← sortedLT_iff_pairwise]
  exact exists_congr fun s =>
    and_congr_right fun hs => and_congr_left' (hnodup.sublist hs).sortedLT_iff_sortedLE.symm

/-- `m ≤ σ.longestIncreasingLength` exactly when the one-line notation of `σ` has a strictly
increasing subsequence of length `m`. -/
theorem le_longestIncreasingLength_iff {m : ℕ} (σ : Equiv.Perm (Fin n)) :
    m ≤ σ.longestIncreasingLength ↔
      ∃ s, s <+ ofFn σ ∧ s.Pairwise (· < ·) ∧ s.length = m := by
  rw [longestIncreasingLength_eq_maxUnionLength_lt, le_maxUnionLength_one_iff]

/-- `m ≤ σ.longestDecreasingLength` exactly when the one-line notation of `σ` has a strictly
decreasing subsequence of length `m`. -/
theorem le_longestDecreasingLength_iff {m : ℕ} (σ : Equiv.Perm (Fin n)) :
    m ≤ σ.longestDecreasingLength ↔
      ∃ s, s <+ ofFn σ ∧ s.Pairwise (· > ·) ∧ s.length = m := by
  rw [longestDecreasingLength_def, le_maxUnionLength_one_iff]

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

/-- A sum over permutations of a function of the longest increasing and decreasing lengths and of
the two descent sets is the corresponding sum over pairs of standard tableaux of each shape. -/
theorem sum_perm_longestLength_descentSet {M : Type*} [AddCommMonoid M] (n : ℕ)
    (F : ℕ → ℕ → Finset ℕ → Finset ℕ → M) :
    ∑ σ : Equiv.Perm (Fin n),
        F σ.longestIncreasingLength σ.longestDecreasingLength (descentSet ⇑σ⁻¹)
          (descentSet σ) =
      ∑ μ : n.Partition, ∑ P : StandardYoungTableau (YoungDiagram.ofPartition μ),
        ∑ Q : StandardYoungTableau (YoungDiagram.ofPartition μ),
          F ((YoungDiagram.ofPartition μ).rowLen 0) ((YoungDiagram.ofPartition μ).colLen 0)
            P.descents Q.descents := by
  simp only [longestIncreasingLength_eq_rowLen_zero, longestDecreasingLength_eq_colLen_zero]
  exact sum_perm_descentSet_inv_descentSet n fun μ A B =>
    F ((YoungDiagram.ofPartition μ).rowLen 0) ((YoungDiagram.ofPartition μ).colLen 0) A B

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
  simp only [longestIncreasingLength_eq_rowLen_zero, longestDecreasingLength_eq_colLen_zero]
  have hfiber :
      #{σ : Equiv.Perm (Fin n) |
          descentSet ⇑σ⁻¹ = S ∧ descentSet σ = T ∧
            (YoungDiagram.ofPartition (rsk n σ).1).rowLen 0 = p ∧
              (YoungDiagram.ofPartition (rsk n σ).1).colLen 0 = q} =
        ∑ μ : n.Partition with
            (YoungDiagram.ofPartition μ).rowLen 0 = p ∧
              (YoungDiagram.ofPartition μ).colLen 0 = q,
          #{σ : Equiv.Perm (Fin n) |
              (rsk n σ).1 = μ ∧ descentSet ⇑σ⁻¹ = S ∧ descentSet σ = T} := by
    rw [card_eq_sum_card_fiberwise (t := univ.filter fun μ : n.Partition =>
        (YoungDiagram.ofPartition μ).rowLen 0 = p ∧
          (YoungDiagram.ofPartition μ).colLen 0 = q)]
    · refine sum_congr rfl fun μ hμ => ?_
      have hμ' := (Finset.mem_filter.1 hμ).2
      congr 1
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨h1, h2, -, -⟩, h3⟩
        exact ⟨h3, h1, h2⟩
      · rintro ⟨rfl, h1, h2⟩
        exact ⟨⟨h1, h2, hμ'⟩, rfl⟩
    · intro σ hσ
      exact Finset.mem_filter.2 ⟨mem_univ _, (Finset.mem_filter.1 hσ).2.2.2⟩
  rw [hfiber]
  exact sum_congr rfl fun μ _ => card_perm_rsk_fst_eq_descentSet_pair μ S T

end TauCeti
