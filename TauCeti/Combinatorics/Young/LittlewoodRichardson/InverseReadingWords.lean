/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.LittlewoodRichardson.Basic
public import TauCeti.Combinatorics.Young.StandardTableau.Skew.ReadingPerm
import TauCeti.Combinatorics.Young.LittlewoodRichardson.Rectification
import TauCeti.Combinatorics.Young.Schensted.Reversal
import TauCeti.Combinatorics.Young.Schensted.Symmetry

/-!
# Pairs of standard skew tableaux with inverse reading permutations

For two skew shapes `λ / μ` and `λ' / μ'` with `n` cells, the number of pairs `(P, Q)` of standard
tableaux of these shapes whose reading permutations are inverse to each other is
`∑_ν c^λ_(μν) c^λ'_(μ'ν)`, the sum running over the partitions `ν` of `n`
(`TauCeti.SkewStandardYoungTableau.natCard_readingPerm_eq_inv`).

The pairs correspond to the permutations `σ` such that `σ` is a reading permutation for the first
shape and `σ⁻¹` is one for the second. Both sets of reading permutations are closed under equal
recording tableaux, and inversion exchanges the insertion and recording tableaux, so by the
Robinson--Schensted correspondence the number of such `σ` is the sum over the shapes of the products
of the numbers of reading permutations with a fixed insertion tableau. These numbers are
Littlewood--Richardson coefficients of the transposed shape
(`TauCeti.SkewStandardYoungTableau.natCard_knuthEquiv_readingPerm`), since the reading permutation
is the Knuth reading word read backwards, and reversal transposes the insertion tableau.

For example, let the shapes be `(3, 2, 1) / (2, 1)` and `(2, 1)`. Every permutation of `Fin 3` is
the reading permutation of a tableau of the first shape, so the number of pairs is the number of
standard tableaux of shape `(2, 1)`, which is `2`. The Littlewood--Richardson coefficients of the
partitions `(3)`, `(2, 1)` and `(1, 1, 1)` are `1, 2, 1` for the first shape and `0, 1, 0` for the
second, and `1 · 0 + 2 · 1 + 1 · 0 = 2`.

No symmetric functions are used. The sum is the Hall inner product of the two skew Schur functions.

## Main results

* `TauCeti.SkewStandardYoungTableau.natCard_knuthEquiv_readingPerm`: the number of standard tableaux
  of a skew shape whose reading permutation lies in a given Knuth class.
* `TauCeti.SkewStandardYoungTableau.natCard_readingPerm_eq_inv`: the number of pairs of standard
  tableaux with inverse reading permutations.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Cambridge University Press (1999),
  Appendix 1, Theorem A1.3.9, p. 435, attributed there to S. V. Kerov and to A. M. Garsia and
  J. B. Remmel.
* C. Defant, AxiomMath/EnumerativeCombinatorics,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0. The results correspond
  to `EnumerativeCombinatorics.card_isRevReadingWord_rsk_fst_eq` and
  `EnumerativeCombinatorics.card_areInverseWords_eq`, and to the part of
  `EnumerativeCombinatorics.hallInner_skewSchurFun_eq_card_inverseWords` that does not involve
  symmetric functions, in
  `EnumerativeCombinatorics/YoungTableau/LittlewoodRichardson/InverseReadingWords.lean`. Here the
  insertion tableau of the reversed word is that of the permutation `σ * Fin.revPerm`.
-/

public section

namespace TauCeti.SkewStandardYoungTableau

open List

variable {inner outer inner' outer' : YoungDiagram} {n : ℕ}

/-- **Littlewood--Richardson coefficients count reading permutations in a Knuth class**: for a
permutation `σ` whose word has shape `ν`, the number of standard tableaux of shape `outer / inner`
whose reading permutation is Knuth equivalent to `σ` is the Littlewood--Richardson coefficient of
the transposed shape `νᵗ`. -/
theorem natCard_knuthEquiv_readingPerm (h : outer.card - inner.card = n)
    (σ : Equiv.Perm (Fin n)) :
    Nat.card {T : SkewStandardYoungTableau inner outer //
        KnuthEquiv (ofFn (T.readingPerm h)) (ofFn σ)} =
      Nat.card (LRTableau inner outer (ofFn σ).wordShape.transpose) := by
  -- The insertion tableau of the reversed word of `σ` is that of `σ * Fin.revPerm`.
  have hshape : YoungDiagram.ofPartition (rsk n (σ * Fin.revPerm)).1 =
      (ofFn σ).wordShape.transpose := by
    rw [Equiv.Perm.ofPartition_rsk_apply, Equiv.Perm.ofFn_mul_revPerm,
      (nodup_ofFn.mpr σ.injective).wordShape_reverse]
  have hU := Equiv.Perm.map_val_toRows_rsk_apply (σ * Fin.revPerm)
  rw [Equiv.Perm.ofFn_mul_revPerm] at hU
  rw [← hshape, ← natCard_robinsonSchensted_fst_eq_natCard_lrTableau
    (rsk n (σ * Fin.revPerm)).2.1]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun T => ?_)
  rw [hU, T.knuthReadingWord_toSemistandard_eq_reverse h, ← map_reverse,
    robinsonSchensted_map_of_strictMono Fin.val_strictMono,
    (map_injective_iff.mpr (map_injective_iff.mpr Fin.val_injective)).eq_iff,
    ← knuthEquiv_iff_robinsonSchensted_fst_eq,
    (nodup_ofFn.mpr (T.readingPerm h).injective).knuthEquiv_reverse_iff]

/-- For a fixed insertion tableau `P` of shape `μ`, the number of recording tableaux that give the
reading permutation of a standard tableau of shape `outer / inner` is the Littlewood--Richardson
coefficient of the conjugate partition. -/
private theorem natCard_rsk_symm_mem_range_readingPerm (h : outer.card - inner.card = n)
    (μ : n.Partition) (P : StandardYoungTableau (.ofPartition μ)) :
    Nat.card {Q // (rsk n).symm ⟨μ, P, Q⟩ ∈
        Set.range fun T : SkewStandardYoungTableau inner outer => T.readingPerm h} =
      Nat.card (LRTableau inner outer (.ofPartition μ.conjugate)) := by
  have hinj : Function.Injective fun Q => (rsk n).symm ⟨μ, P, Q⟩ := fun Q Q' hQ => by
    simpa using hQ
  have hP := natCard_knuthEquiv_readingPerm (inner := inner) h ((rsk n).symm ⟨μ, P, P⟩)
  simp only [Equiv.Perm.knuthEquiv_ofFn_rsk_symm_iff] at hP
  rw [← Equiv.Perm.ofPartition_rsk_apply, Equiv.apply_symm_apply,
    ← YoungDiagram.ofPartition_conjugate] at hP
  -- Both sides count the permutations in the intersection of the two ranges.
  rw [← hP]
  calc
    _ = Nat.card ↥((fun Q => (rsk n).symm ⟨μ, P, Q⟩) ''
          ((fun Q => (rsk n).symm ⟨μ, P, Q⟩) ⁻¹'
            Set.range fun T : SkewStandardYoungTableau inner outer => T.readingPerm h)) :=
      (Nat.card_image_of_injective hinj _).symm
    _ = Nat.card ↥((fun T : SkewStandardYoungTableau inner outer => T.readingPerm h) ''
          ((fun T : SkewStandardYoungTableau inner outer => T.readingPerm h) ⁻¹'
            Set.range fun Q => (rsk n).symm ⟨μ, P, Q⟩)) := by
      rw [Set.image_preimage_eq_range_inter, Set.inter_comm, ← Set.image_preimage_eq_range_inter]
    _ = _ := Nat.card_image_of_injective (readingPerm_injective h) _

/-- **Counting pairs of standard skew tableaux with inverse reading permutations**: for skew shapes
`λ / μ` and `λ' / μ'` with `n` cells, the number of pairs `(P, Q)` of standard tableaux of these
shapes such that the reading permutation of `Q` is the inverse of that of `P` is
`∑_ν c^λ_(μν) c^λ'_(μ'ν)`, the sum running over the partitions `ν` of `n`, with the
Littlewood--Richardson coefficient `c^λ_(μν) = Nat.card (LRTableau μ λ ν)`. -/
theorem natCard_readingPerm_eq_inv (h : outer.card - inner.card = n)
    (h' : outer'.card - inner'.card = n) :
    Nat.card {PQ : SkewStandardYoungTableau inner outer × SkewStandardYoungTableau inner' outer' //
        PQ.2.readingPerm h' = (PQ.1.readingPerm h)⁻¹} =
      ∑ ν : n.Partition, Nat.card (LRTableau inner outer (.ofPartition ν)) *
        Nat.card (LRTableau inner' outer' (.ofPartition ν)) := by
  have hclosed {inner outer : YoungDiagram} (h : outer.card - inner.card = n)
      ⦃σ τ : Equiv.Perm (Fin n)⦄
      (hστ : (robinsonSchensted (ofFn σ)).2 = (robinsonSchensted (ofFn τ)).2) :
      σ ∈ Set.range (fun T : SkewStandardYoungTableau inner outer => T.readingPerm h) →
        τ ∈ Set.range (fun T : SkewStandardYoungTableau inner outer => T.readingPerm h) := by
    rintro ⟨T, rfl⟩
    exact T.exists_readingPerm_eq_of_robinsonSchensted_snd_eq h hστ.symm
  have hconj : Function.Involutive (Nat.Partition.conjugate (n := n)) :=
    Nat.Partition.conjugate_conjugate
  calc
    _ = Nat.card {σ : Equiv.Perm (Fin n) //
          σ ∈ Set.range (fun T : SkewStandardYoungTableau inner outer => T.readingPerm h) ∧
            σ⁻¹ ∈ Set.range fun U : SkewStandardYoungTableau inner' outer' =>
              U.readingPerm h'} := by
      refine Nat.card_congr (Equiv.ofBijective
        (fun PQ => ⟨PQ.val.1.readingPerm h, ⟨_, rfl⟩, ⟨_, PQ.property⟩⟩) ⟨?_, ?_⟩)
      · rintro ⟨⟨T, U⟩, hU⟩ ⟨⟨T', U'⟩, hU'⟩ hT
        obtain rfl : T = T' := by simpa using hT
        obtain rfl : U = U' := readingPerm_inj.mp (hU.trans hU'.symm)
        rfl
      · rintro ⟨_, ⟨T, rfl⟩, ⟨U, hU⟩⟩
        exact ⟨⟨(T, U), hU⟩, rfl⟩
    _ = ∑ μ : n.Partition, Nat.card (LRTableau inner outer (.ofPartition μ.conjugate)) *
          Nat.card (LRTableau inner' outer' (.ofPartition μ.conjugate)) := by
      rw [natCard_mem_and_inv_mem (hclosed h) (hclosed h') fun _ => .rowSuperstandard _]
      simp only [natCard_rsk_symm_mem_range_readingPerm]
    _ = _ := Equiv.sum_comp hconj.toPerm fun ν =>
      Nat.card (LRTableau inner outer (.ofPartition ν)) *
        Nat.card (LRTableau inner' outer' (.ofPartition ν))

end TauCeti.SkewStandardYoungTableau
