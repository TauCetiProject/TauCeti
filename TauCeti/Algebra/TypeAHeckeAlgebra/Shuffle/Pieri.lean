/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Shuffle.BaseChange
public import TauCeti.Algebra.TypeAHeckeAlgebra.Shuffle.Character
public import TauCeti.Algebra.TypeAHeckeAlgebra.Shuffle.Seminormal
public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Character
import TauCeti.RepresentationTheory.Symmetric.Specht.Pieri

/-!
# The positive-real parabolic Pieri rule for seminormal shuffles

Let `ν` be a partition of `l` and `Λ` a partition of `k + l`. The shuffle module `Sh_k(S^ν)`
(`TauCeti.TypeAHeckeAlgebra.shuffleRep`) of the seminormal block of `ν` models the parabolic
induction of `triv_k ⊠ S^ν` to the Hecke algebra `H_(k+l)(q)`. This file computes the dimension of
the image of the central Young idempotent `z_Λ` on it: for every positive real parameter `q` it is
the number `f^Λ` of standard tableaux of shape `Λ` when `Λ / ν` is a horizontal strip
(`YoungDiagram.InterlacedBy`), and zero otherwise. Equivalently, on the fixed regular shuffle
carrier the continuous projection `z_Λ(Q) B_t(Q)` has rank `f^Λ` on horizontal strips and rank zero
otherwise.

## The argument

* **Traces through characters.** In characteristic zero, the image of `z_Λ` on a module whose
  character is the sum of the seminormal characters over a set of shapes has dimension `f^Λ` or
  `0` according as `Λ` lies in the set
  (`TauCeti.TypeAHeckeAlgebra.finrank_range_seminormalCentralIdempotent_of_character_eq_sum`).
* **Characters at parameter one.** The seminormal block of `ν` at parameter one has the Specht
  character `χ^ν`
  (`TauCeti.TypeAHeckeAlgebra.character_groupRepresentationEquiv_seminormalBlockRep_one`). Over
  `ℂ` the character of `Sh_k(S^ν)` is the induction product of the trivial
  character and `χ^ν`, which the Pieri rule for induced characters expands as the sum of the
  `χ^Λ` over the horizontal strips `Λ / ν`, as
`TauCeti.TypeAHeckeAlgebra.character_groupRepresentationEquiv_shuffleRep_seminormalBlockRep_one`
  states.
* **Transport.** These dimensions are the same over `ℝ` and `ℂ`
  (`TauCeti.TypeAHeckeAlgebra.finrank_range_shuffleRep_seminormalCentralIdempotent_map`) and are
  constant in the positive real parameter
  (`TauCeti.TypeAHeckeAlgebra.finrank_range_shuffleRep_seminormal_eq`).

## Main results

* `TauCeti.TypeAHeckeAlgebra.character_groupRepresentationEquiv_shuffleRep_seminormalBlockRep_one`:
  over `ℂ` at parameter one, `Sh_k(S^ν)` has the sum of the seminormal characters of the
  horizontal strips over `ν` as its character.
* `TauCeti.TypeAHeckeAlgebra.finrank_range_shuffleRep_seminormalCentralIdempotent_one`: the Pieri
  dimensions over `ℂ` at parameter one, for all `k` and `l`.
* `TauCeti.TypeAHeckeAlgebra.finrank_range_shuffleRep_seminormalCentralIdempotent`: the Pieri
  dimensions over `ℝ` at every positive parameter, for a nonempty rest block.
* `TauCeti.TypeAHeckeAlgebra.rank_regularShuffleYoungProjector_mul_regularShuffleRightProjector`:
  `rank (z_Λ(Q) B_t(Q))` is `f^Λ` on horizontal strips and `0` otherwise, for every `Q > 0`.

## References

* R. Dipper and G. James, *Representations of Hecke algebras of general linear groups*,
  Proc. London Math. Soc. (3) 52 (1986), 20–52, for parabolic induction.
* H. Wenzl, *Hecke algebras of type A and subfactors*, Invent. Math. 92 (1988), 349–383,
  Section 2.
* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Chapter I, Sections 5
  and 7, for the Pieri rule.
-/

public section

open _root_.Representation YoungDiagram Module

namespace TauCeti.TypeAHeckeAlgebra

section Complex

variable (k : ℕ) {l : ℕ}

open scoped Classical in
/-- **The character of a seminormal shuffle at parameter one.** Over `ℂ`, the shuffle module
`Sh_k(S^ν)` of the seminormal block of a partition `ν` at parameter one has, as a representation of
`S_(k+l)`, the sum of the characters of the seminormal blocks of the partitions `Λ` for which
`Λ / ν` is a horizontal strip. -/
theorem character_groupRepresentationEquiv_shuffleRep_seminormalBlockRep_one (ν : l.Partition)
    (hl : ∀ d : ℕ, 0 < d → d ≤ l → additiveContent (((1 : ℂˣ) : ℂ) ^ 2) d ≠ 0)
    (hn : ∀ d : ℕ, 0 < d → d ≤ k + l → additiveContent (((1 : ℂˣ) : ℂ) ^ 2) d ≠ 0) :
    (groupRepresentationEquiv (permCoxeterSystem (k + l)) inv_one.symm
        (shuffleRep k (seminormalBlockRep hl ν))).character =
      ∑ Λ : (k + l).Partition with (ofPartition Λ).InterlacedBy (ofPartition ν),
        (groupRepresentationEquiv (permCoxeterSystem (k + l)) inv_one.symm
          (seminormalBlockRep hn Λ)).character := by
  have h := ofCharacter_shuffleRep_one k (seminormalBlockRep hl ν)
  rw [ofCharacter_groupRepresentationEquiv_seminormalBlockRep_one,
    Nat.Partition.inductionProduct_trivial_spechtCharacter] at h
  simp_rw [← ofCharacter_groupRepresentationEquiv_seminormalBlockRep_one _ hn] at h
  funext σ
  simpa [Finset.sum_apply] using congrArg (fun f => f.val σ) h

open scoped Classical in
/-- **The parabolic Pieri rule for seminormal shuffles at parameter one.** Over `ℂ`, the image of
the central Young idempotent of a partition `Λ` of `k + l` on the shuffle module `Sh_k(S^ν)` of the
seminormal block of `ν` has dimension `f^Λ` when `Λ / ν` is a horizontal strip, and is zero
otherwise. -/
theorem finrank_range_shuffleRep_seminormalCentralIdempotent_one (ν : l.Partition)
    (hl : ∀ d : ℕ, 0 < d → d ≤ l → additiveContent (((1 : ℂˣ) : ℂ) ^ 2) d ≠ 0)
    (hn : ∀ d : ℕ, 0 < d → d ≤ k + l → additiveContent (((1 : ℂˣ) : ℂ) ^ 2) d ≠ 0)
    (Λ : (k + l).Partition) :
    finrank ℂ (LinearMap.range
        (shuffleRep k (seminormalBlockRep hl ν) (seminormalCentralIdempotent hn Λ))) =
      if (ofPartition Λ).InterlacedBy (ofPartition ν) then standardCount (ofPartition Λ)
      else 0 := by
  rw [finrank_range_seminormalCentralIdempotent_of_character_eq_sum _ inv_one.symm hn _ _
    (character_groupRepresentationEquiv_shuffleRep_seminormalBlockRep_one k ν hl hn)]
  simp

end Complex

section Real

variable {k n : ℕ}

open scoped Classical in
/-- **The positive-real parabolic Pieri rule, in dimensions.** For a positive real parameter `q`
and partitions `ν` of `n + 1` and `Λ` of `k + (n + 1)`, the image of the central Young idempotent
`z_Λ` on the shuffle module `Sh_k(S^ν)` of the seminormal block of `ν` has dimension `f^Λ` when
`Λ / ν` is a horizontal strip, and is zero otherwise. The dimension does not depend on `q`
(`TauCeti.TypeAHeckeAlgebra.finrank_range_shuffleRep_seminormal_eq`), and at `q = 1` it is
computed over `ℂ` from symmetric-group characters. -/
theorem finrank_range_shuffleRep_seminormalCentralIdempotent (q : ℝˣ) (hq : 0 < (q : ℝ))
    (ν : (n + 1).Partition) (Λ : (k + (n + 1)).Partition) :
    finrank ℝ (LinearMap.range
        (shuffleRep k (seminormalBlockRep (additiveContent_sq_ne_zero hq) ν)
          (seminormalCentralIdempotent (additiveContent_sq_ne_zero hq) Λ))) =
      if (ofPartition Λ).InterlacedBy (ofPartition ν) then standardCount (ofPartition Λ)
      else 0 := by
  have h1 : algebraMap ℝ ℂ ((1 : ℝˣ) : ℝ) = ((1 : ℂˣ) : ℂ) := by simp
  have hc : ∀ {m : ℕ} (d : ℕ), 0 < d → d ≤ m → additiveContent (((1 : ℂˣ) : ℂ) ^ 2) d ≠ 0 :=
    fun d hd _ => by simpa [additiveContent_one] using hd.ne'
  rw [← sum_seminormalPathIdempotent_eq_seminormalCentralIdempotent,
    finrank_range_shuffleRep_seminormal_eq q 1 hq one_pos Λ
      ⟨ν, StandardYoungTableau.rowSuperstandard _⟩,
    sum_seminormalPathIdempotent_eq_seminormalCentralIdempotent,
    ← finrank_range_shuffleRep_seminormalCentralIdempotent_map h1 ν Λ
      (additiveContent_sq_ne_zero one_pos)]
  exact finrank_range_shuffleRep_seminormalCentralIdempotent_one k ν hc hc Λ

open scoped Classical in
/-- **The rank of `z_Λ B_t` on the regular shuffle carrier.** For every positive parameter `Q`,
the product of the continuous central Young projector of `Λ` and the right path projector of a
tableau `t` of shape `ν` has rank `f^Λ` when `Λ / ν` is a horizontal strip, and rank zero
otherwise. -/
theorem rank_regularShuffleYoungProjector_mul_regularShuffleRightProjector {Q : ℝ} (hQ : 0 < Q)
    (Λ : (k + (n + 1)).Partition)
    (t : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    (regularShuffleYoungProjector k Q Λ * regularShuffleRightProjector k Q t).rank =
      if (ofPartition Λ).InterlacedBy (ofPartition t.1) then standardCount (ofPartition Λ)
      else 0 := by
  rw [rank_regularShuffleYoungProjector_mul_regularShuffleRightProjector_eq k
      (Q' := ((1 : ℝˣ) : ℝ) ^ 2) hQ (by simp) Λ t,
    ← finrank_range_shuffleRep_seminormal_eq_rank 1 one_pos Λ t,
    sum_seminormalPathIdempotent_eq_seminormalCentralIdempotent]
  exact finrank_range_shuffleRep_seminormalCentralIdempotent 1 one_pos t.1 Λ

end Real

end TauCeti.TypeAHeckeAlgebra
