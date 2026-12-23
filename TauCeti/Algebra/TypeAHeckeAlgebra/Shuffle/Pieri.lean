/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Shuffle.BaseChange
public import TauCeti.Algebra.TypeAHeckeAlgebra.Shuffle.Character
public import TauCeti.Algebra.TypeAHeckeAlgebra.Shuffle.InnerProduct
public import TauCeti.Algebra.TypeAHeckeAlgebra.Shuffle.Seminormal
public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Character
public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Decomposition
public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Orthogonal
import TauCeti.LinearAlgebra.LinearMap.Range
import TauCeti.RepresentationTheory.Symmetric.Specht.Pieri

/-!
# The positive-real parabolic Pieri rule for seminormal shuffles

Let `ν` be a partition of `l` and `Λ` a partition of `k + l`. The shuffle module `Sh_k(S^ν)`
(`TauCeti.TypeAHeckeAlgebra.shuffleRep`) of the seminormal block of `ν` models the parabolic
induction of `triv_k ⊠ S^ν` to the Hecke algebra `H_(k+l)(q)`. This file computes the dimension of
the image of the central Young idempotent `z_Λ` on it: it is the number `f^Λ` of standard tableaux
of shape `Λ` when `Λ / ν` is a horizontal strip (`YoungDiagram.InterlacedBy`), and zero otherwise.
At `q = 1` this holds over every field of characteristic zero, for all `k` and `l`; for every
positive real parameter `q` it is proved when the rest block is nonempty, that is for `l ≥ 1`.
Equivalently, on the fixed regular shuffle carrier the continuous projection `z_Λ(Q) B_t(Q)` has
rank `f^Λ` on horizontal strips and rank zero otherwise. Since `f^Λ` is the dimension of the
seminormal block `S^Λ`, these dimensions give the Pieri rule as an isomorphism of representations,
`Sh_k(S^ν) ≅ ⊕_(Λ / ν horizontal strip) S^Λ`, with multiplicity one. At a positive real parameter
and for a nonempty rest block, with the blocks in Young's orthogonal form and `Sh_k(S^ν)` carrying
the orthonormal-mask inner product, the isomorphism can be taken unitary, which is the orthogonal
form of the decomposition.

## The argument

* **Traces through characters.** In characteristic zero, the image of `z_Λ` on a
  finite-dimensional module whose character is the sum of the seminormal characters over a set of
  shapes has dimension `f^Λ` or `0` according as `Λ` lies in the set
  (`TauCeti.TypeAHeckeAlgebra.finrank_range_seminormalCentralIdempotent_of_character_eq_sum`).
* **Characters at parameter one.** The seminormal block of `ν` at parameter one has the Specht
  character `χ^ν`
  (`TauCeti.TypeAHeckeAlgebra.character_groupRepresentationEquiv_seminormalBlockRep_one`). Over
  `ℂ` the character of `Sh_k(S^ν)` is the induction product of the trivial
  character and `χ^ν`, which the Pieri rule for induced characters expands as the sum of the
  `χ^Λ` over the horizontal strips `Λ / ν`, as
`TauCeti.TypeAHeckeAlgebra.character_groupRepresentationEquiv_shuffleRep_seminormalBlockRep_one`
  states.
* **Transport.** At parameter one these dimensions are the same over `ℚ` and over every field of
  characteristic zero
  (`TauCeti.TypeAHeckeAlgebra.finrank_range_shuffleRep_seminormalCentralIdempotent_map`), and over
  `ℝ` they are constant in the positive real parameter
  (`TauCeti.TypeAHeckeAlgebra.finrank_range_shuffleRep_seminormal_eq`).
* **Decomposition.** A finite-dimensional representation of the split Hecke algebra whose Young
  summands have these dimensions is the product of the corresponding seminormal blocks
  (`TauCeti.TypeAHeckeAlgebra.exists_linearEquiv_pi_seminormalBlockRep`), and a unitary one is
  unitarily equivalent to their orthogonal direct sum in Young's orthogonal form
  (`TauCeti.TypeAHeckeAlgebra.exists_linearIsometryEquiv_pi_seminormalOrthogonalBlockRep`).

## Main results

* `TauCeti.TypeAHeckeAlgebra.character_groupRepresentationEquiv_shuffleRep_seminormalBlockRep_one`:
  over `ℂ` at parameter one, `Sh_k(S^ν)` has the sum of the seminormal characters of the
  horizontal strips over `ν` as its character.
* `TauCeti.TypeAHeckeAlgebra.finrank_range_shuffleRep_seminormalCentralIdempotent_one`: the Pieri
  dimensions at parameter one over every field of characteristic zero, for all `k` and `l`.
* `TauCeti.TypeAHeckeAlgebra.finrank_range_shuffleRep_seminormalCentralIdempotent`: the Pieri
  dimensions over `ℝ` at every positive parameter, for a nonempty rest block.
* `TauCeti.TypeAHeckeAlgebra.rank_regularShuffleYoungProjector_mul_regularShuffleRightProjector`:
  `rank (z_Λ(Q) B_t(Q))` is `f^Λ` on horizontal strips and `0` otherwise, for every `Q > 0`.
* `TauCeti.TypeAHeckeAlgebra.exists_linearEquiv_pi_seminormalBlockRep_shuffleRep_one`: the
  isomorphism `Sh_k(S^ν) ≅ ⊕ S^Λ` at parameter one over every field of characteristic zero.
* `TauCeti.TypeAHeckeAlgebra.exists_linearEquiv_pi_seminormalBlockRep_shuffleRep`: the same
  isomorphism over `ℝ` at every positive parameter, for a nonempty rest block.
* `TauCeti.TypeAHeckeAlgebra.exists_linearIsometryEquiv_pi_seminormalOrthogonalBlockRep_shuffleHilbertRep`:
  over `ℝ` at every positive parameter, for a nonempty rest block, a unitary isomorphism of the
  Hilbert carrier of `Sh_k(S^ν)` with the orthogonal direct sum of the blocks `S^Λ` in Young's
  orthogonal form.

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

section One

variable (k : ℕ) {l : ℕ}

open scoped Classical in
/-- **The character of a seminormal shuffle at parameter one.** Over `ℂ`, the shuffle module
`Sh_k(S^ν)` of the seminormal block of a partition `ν` at parameter one has, as a representation of
`S_(k+l)`, the sum of the characters of the seminormal blocks of the partitions `Λ` for which
`Λ / ν` is a horizontal strip. -/
theorem character_groupRepresentationEquiv_shuffleRep_seminormalBlockRep_one (ν : l.Partition) :
    (groupRepresentationEquiv (permCoxeterSystem (k + l)) inv_one.symm
        (shuffleRep k (seminormalBlockRep (additiveContent_sq_ne_zero_of_eq_inv (R := ℂ)
          inv_one.symm) ν))).character =
      ∑ Λ : (k + l).Partition with (ofPartition Λ).InterlacedBy (ofPartition ν),
        (groupRepresentationEquiv (permCoxeterSystem (k + l)) inv_one.symm
          (seminormalBlockRep (additiveContent_sq_ne_zero_of_eq_inv (R := ℂ) inv_one.symm)
            Λ)).character := by
  have h := ofCharacter_shuffleRep_one k
    (seminormalBlockRep (additiveContent_sq_ne_zero_of_eq_inv (R := ℂ) inv_one.symm) ν)
  rw [ofCharacter_groupRepresentationEquiv_seminormalBlockRep_one,
    Nat.Partition.inductionProduct_trivial_spechtCharacter] at h
  simp_rw [← ofCharacter_groupRepresentationEquiv_seminormalBlockRep_one] at h
  funext σ
  simpa [Finset.sum_apply] using congrArg (fun f => f.val σ) h

open scoped Classical in
/-- **The parabolic Pieri rule for seminormal shuffles at parameter one.** Over a field of
characteristic zero, the image of the central Young idempotent of a partition `Λ` of `k + l` on
the shuffle module `Sh_k(S^ν)` of the seminormal block of `ν` has dimension `f^Λ` when `Λ / ν` is
a horizontal strip, and is zero otherwise. -/
theorem finrank_range_shuffleRep_seminormalCentralIdempotent_one {K : Type*} [Field K]
    [CharZero K] (ν : l.Partition) (Λ : (k + l).Partition) :
    finrank K (LinearMap.range
        (shuffleRep k (seminormalBlockRep (additiveContent_sq_ne_zero_of_eq_inv (R := K)
            inv_one.symm) ν)
          (seminormalCentralIdempotent (additiveContent_sq_ne_zero_of_eq_inv (R := K)
            inv_one.symm) Λ))) =
      if (ofPartition Λ).InterlacedBy (ofPartition ν) then standardCount (ofPartition Λ)
      else 0 := by
  have hK : algebraMap ℚ K ((1 : ℚˣ) : ℚ) = ((1 : Kˣ) : K) := by simp
  have hC : algebraMap ℚ ℂ ((1 : ℚˣ) : ℚ) = ((1 : ℂˣ) : ℂ) := by simp
  have hℚ := additiveContent_sq_ne_zero_of_eq_inv (R := ℚ) (m := k + l) inv_one.symm
  have hℂ : finrank ℂ (LinearMap.range
      (shuffleRep k (seminormalBlockRep (additiveContent_sq_ne_zero_of_eq_inv (R := ℂ)
          inv_one.symm) ν)
        (seminormalCentralIdempotent (additiveContent_sq_ne_zero_of_eq_inv (R := ℂ)
          inv_one.symm) Λ))) =
      if (ofPartition Λ).InterlacedBy (ofPartition ν) then standardCount (ofPartition Λ)
      else 0 := by
    rw [finrank_range_seminormalCentralIdempotent_of_character_eq_sum _ inv_one.symm _ _
      (character_groupRepresentationEquiv_shuffleRep_seminormalBlockRep_one k ν)]
    simp
  exact (finrank_range_shuffleRep_seminormalCentralIdempotent_map hK ν Λ hℚ).trans
    ((finrank_range_shuffleRep_seminormalCentralIdempotent_map hC ν Λ hℚ).symm.trans hℂ)

open scoped Classical in
/-- **The parabolic Pieri rule at parameter one, as an isomorphism.** Over a field of
characteristic zero, the shuffle module `Sh_k(S^ν)` of the seminormal block of a partition `ν` of
`l` at parameter one is isomorphic, as a representation of `H_(k+l)(1)`, to the product of the
seminormal blocks `S^Λ` over the partitions `Λ` of `k + l` for which `Λ / ν` is a horizontal strip,
each occurring once. -/
theorem exists_linearEquiv_pi_seminormalBlockRep_shuffleRep_one {K : Type*} [Field K]
    [CharZero K] (ν : l.Partition) :
    ∃ φ : (Π Λ : {Λ : (k + l).Partition // (ofPartition Λ).InterlacedBy (ofPartition ν)},
          StandardYoungTableau (ofPartition Λ.val) → K) ≃ₗ[K]
        (ShuffleMask k l → StandardYoungTableau (ofPartition ν) → K),
      ∀ a w, φ (fun Λ => seminormalBlockRep (additiveContent_sq_ne_zero_of_eq_inv (R := K)
          inv_one.symm) Λ.val a (w Λ)) =
        shuffleRep k (seminormalBlockRep (additiveContent_sq_ne_zero_of_eq_inv (R := K)
          inv_one.symm) ν) a (φ w) :=
  exists_linearEquiv_pi_seminormalBlockRep _ _ _
    (finrank_range_shuffleRep_seminormalCentralIdempotent_one k ν)

end One

section Real

variable {k n : ℕ}

open scoped Classical in
/-- **The positive-real parabolic Pieri rule, in dimensions.** For a positive real parameter `q`
and partitions `ν` of `n + 1` and `Λ` of `k + (n + 1)`, the image of the central Young idempotent
`z_Λ` on the shuffle module `Sh_k(S^ν)` of the seminormal block of `ν` has dimension `f^Λ` when
`Λ / ν` is a horizontal strip, and is zero otherwise. -/
theorem finrank_range_shuffleRep_seminormalCentralIdempotent (q : ℝˣ) (hq : 0 < (q : ℝ))
    (ν : (n + 1).Partition) (Λ : (k + (n + 1)).Partition) :
    finrank ℝ (LinearMap.range
        (shuffleRep k (seminormalBlockRep (additiveContent_sq_ne_zero hq) ν)
          (seminormalCentralIdempotent (additiveContent_sq_ne_zero hq) Λ))) =
      if (ofPartition Λ).InterlacedBy (ofPartition ν) then standardCount (ofPartition Λ)
      else 0 := by
  rw [← sum_seminormalPathIdempotent_eq_seminormalCentralIdempotent,
    finrank_range_shuffleRep_seminormal_eq q 1 hq one_pos Λ
      ⟨ν, StandardYoungTableau.rowSuperstandard _⟩,
    sum_seminormalPathIdempotent_eq_seminormalCentralIdempotent]
  exact finrank_range_shuffleRep_seminormalCentralIdempotent_one k ν Λ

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

open scoped Classical in
/-- **The positive-real parabolic Pieri rule.** For a positive real parameter `q` and a partition
`ν` of `n + 1`, the shuffle module `Sh_k(S^ν)` of the seminormal block of `ν`, which models the
parabolic induction of `triv_k ⊠ S^ν` to `H_(k+(n+1))(q)`, is isomorphic as a representation to
the product of the seminormal blocks `S^Λ` over the partitions `Λ` of `k + (n + 1)` for which
`Λ / ν` is a horizontal strip, each occurring once. -/
theorem exists_linearEquiv_pi_seminormalBlockRep_shuffleRep (q : ℝˣ) (hq : 0 < (q : ℝ))
    (ν : (n + 1).Partition) :
    ∃ φ : (Π Λ : {Λ : (k + (n + 1)).Partition // (ofPartition Λ).InterlacedBy (ofPartition ν)},
          StandardYoungTableau (ofPartition Λ.val) → ℝ) ≃ₗ[ℝ]
        (ShuffleMask k (n + 1) → StandardYoungTableau (ofPartition ν) → ℝ),
      ∀ a w, φ (fun Λ => seminormalBlockRep (additiveContent_sq_ne_zero hq) Λ.val a (w Λ)) =
        shuffleRep k (seminormalBlockRep (additiveContent_sq_ne_zero hq) ν) a (φ w) :=
  exists_linearEquiv_pi_seminormalBlockRep _ _ _
    (finrank_range_shuffleRep_seminormalCentralIdempotent q hq ν)

/-- Passing from the seminormal block to Young's orthogonal form, and to the Hilbert carrier of the
shuffle module, does not change the dimension of the image of an element. -/
theorem finrank_range_shuffleHilbertRep_seminormalOrthogonalBlockRep {q : ℝˣ} {l : ℕ}
    (hn : ∀ d : ℕ, 0 < d → d ≤ l → additiveContent ((q : ℝ) ^ 2) d ≠ 0) (ν : l.Partition)
    (x : TypeAHeckeAlgebra ℝ q (k + l)) :
    finrank ℝ (LinearMap.range (shuffleHilbertRep k (seminormalOrthogonalBlockRep hn ν) x)) =
      finrank ℝ (LinearMap.range (shuffleRep k (seminormalBlockRep hn ν) x)) := by
  set D := seminormalOrthonormalEquiv (sq_pos_of_ne_zero q.ne_zero) (ofPartition ν)
  let E : (ShuffleMask k l → StandardYoungTableau (ofPartition ν) → ℝ) ≃ₗ[ℝ]
      PiLp 2 fun _ : ShuffleMask k l => EuclideanSpace ℝ (StandardYoungTableau (ofPartition ν)) :=
    (LinearEquiv.piCongrRight fun _ => D).trans (WithLp.linearEquiv 2 ℝ _).symm
  have h := compLeft_comp_shuffleRep (k := k) D.toLinearMap
    (fun i => LinearMap.ext fun φ =>
      (seminormalOrthogonalBlockRep_seminormalOrthonormalEquiv hn ν _ φ).symm) x
  have hE : shuffleHilbertRep k (seminormalOrthogonalBlockRep hn ν) x ∘ₗ E.toLinearMap =
      E.toLinearMap ∘ₗ shuffleRep k (seminormalBlockRep hn ν) x := by
    refine LinearMap.ext fun f => PiLp.ext fun S => ?_
    have hf : (LinearEquiv.piCongrRight fun _ => D) f =
        D.toLinearMap.compLeft (ShuffleMask k l) f := by
      funext S
      simp only [LinearEquiv.piCongrRight_apply, LinearMap.compLeft_apply,
        LinearEquiv.coe_toLinearMap, Function.comp_apply]
    simpa [E, hf] using (congrFun (LinearMap.congr_fun h f) S).symm
  exact LinearMap.finrank_range_eq_of_comp_eq _ E E.surjective hE

open scoped Classical in
/-- **The orthogonal positive-real parabolic Pieri rule.** For a positive real parameter `q` and a
partition `ν` of `n + 1`, give the block `S^ν` Young's orthogonal form, so that the shuffle module
`Sh_k(S^ν)` is a Hilbert space with the orthonormal-mask inner product and symmetric generators.
Then `Sh_k(S^ν)` is unitarily equivalent, as a representation of `H_(k+(n+1))(q)`, to the
orthogonal direct sum of Young's orthogonal forms of the blocks `S^Λ` over the partitions `Λ` of
`k + (n + 1)` for which `Λ / ν` is a horizontal strip, each occurring once. -/
theorem exists_linearIsometryEquiv_pi_seminormalOrthogonalBlockRep_shuffleHilbertRep (q : ℝˣ)
    (hq : 0 < (q : ℝ)) (ν : (n + 1).Partition) :
    ∃ φ : PiLp 2 (fun Λ : {Λ : (k + (n + 1)).Partition //
          (ofPartition Λ).InterlacedBy (ofPartition ν)} =>
          EuclideanSpace ℝ (StandardYoungTableau (ofPartition Λ.val))) ≃ₗᵢ[ℝ]
        PiLp 2 (fun _ : ShuffleMask k (n + 1) =>
          EuclideanSpace ℝ (StandardYoungTableau (ofPartition ν))),
      ∀ a w, φ (WithLp.toLp 2 fun Λ =>
          seminormalOrthogonalBlockRep (additiveContent_sq_ne_zero hq) Λ.val a (w Λ)) =
        shuffleHilbertRep k (seminormalOrthogonalBlockRep (additiveContent_sq_ne_zero hq) ν) a
          (φ w) :=
  exists_linearIsometryEquiv_pi_seminormalOrthogonalBlockRep
    (isSymmetric_shuffleHilbertRep_T k _ (star_trivial _)
      (isSymmetric_seminormalOrthogonalBlockRep_T _ ν)) _ _ fun Λ => by
    rw [finrank_range_shuffleHilbertRep_seminormalOrthogonalBlockRep,
      finrank_range_shuffleRep_seminormalCentralIdempotent q hq ν Λ]

end Real

end TauCeti.TypeAHeckeAlgebra
