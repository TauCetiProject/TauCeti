/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.PlanePartition.Merge

/-!
# Symmetric plane partitions as reverse semistandard tableaux

The merge of two reverse semistandard tableaux `P` and `Q` of the same shape is a plane partition,
every plane partition is the merge of a unique pair, and the merge is symmetric if and only if
`P = Q` (`TauCeti.ReverseSSYT.isSymmetric_merge`). So the symmetric plane partitions are the merges
of a reverse semistandard tableau with itself. If `P` has shape `ν`, then the merge of `P` with
itself has trace `|ν|` and size `2 |P| + |ν|`, and it has at most `r` rows if and only if the
entries of `P` are smaller than `r`. This turns the enumeration of symmetric plane partitions by
trace and size into that of single tableaux by shape and size.

## Main definitions

* `TauCeti.ReverseSSYT.mergeSelfEquiv`: merging a tableau with itself, as an equivalence between
  the reverse semistandard tableaux of all shapes and the symmetric plane partitions.
* `TauCeti.BoundedReverseSSYT.mergeSelfEquiv`: its restriction to the tableaux with entries smaller
  than `r` and the symmetric plane partitions with at most `r` rows.
* `TauCeti.BoundedReverseSSYT.mergeSelfEquivOfTrace`: the further restriction to the shapes of the
  partitions of `k` and the symmetric plane partitions of trace `k`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Section 7.20, pp. 370–371, the proof of
  Theorem 7.20.4.
* C. Defant (AxiomProver), the repository `AxiomMath/EnumerativeCombinatorics`, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, Apache-2.0, file
  `EnumerativeCombinatorics/PlanePartition/Symmetric.lean`. The equivalence
  `TauCeti.ReverseSSYT.mergeSelfEquiv` is the inverse of its
  `symmPlanePartitionEquivReverseTableau`, and is proved as there (`piPrimeSelf_injective`,
  `range_piPrimeSelf`) by restricting the bijection for pairs of tableaux to equal pairs.
-/

public section

namespace TauCeti

namespace ReverseSSYT

variable {ν : YoungDiagram}

/-- **Symmetric plane partitions are the reverse semistandard tableaux of all shapes**, through the
merge of a tableau with itself. -/
noncomputable def mergeSelfEquiv :
    (Σ ν : YoungDiagram, ReverseSSYT ν) ≃ {π : PlanePartition // π.IsSymmetric} :=
  .ofBijective (fun x => ⟨x.2.merge x.2, isSymmetric_merge.2 rfl⟩) <| by
    refine ⟨fun x y h => ?_, fun ⟨π, hπ⟩ => ?_⟩
    · exact congrArg (Sigma.map id fun _ => Prod.fst) <| merge_bijective.injective
        (a₁ := ⟨x.1, x.2, x.2⟩) (a₂ := ⟨y.1, y.2, y.2⟩) (Subtype.ext_iff.1 h)
    · obtain ⟨⟨ν, P, Q⟩, rfl⟩ := merge_bijective.surjective π
      obtain rfl : P = Q := isSymmetric_merge.1 hπ
      exact ⟨⟨ν, P⟩, rfl⟩

@[simp]
theorem val_mergeSelfEquiv_apply (x : Σ ν : YoungDiagram, ReverseSSYT ν) :
    (mergeSelfEquiv x).val = x.2.merge x.2 := (rfl)

/-- The equivalence recovers the tableau from its merge with itself. -/
@[simp]
theorem mergeSelfEquiv_symm_merge (P : ReverseSSYT ν) (h : (P.merge P).IsSymmetric) :
    mergeSelfEquiv.symm ⟨P.merge P, h⟩ = ⟨ν, P⟩ :=
  mergeSelfEquiv.symm_apply_apply ⟨ν, P⟩

/-- The tableau of a symmetric plane partition merges with itself to it. -/
@[simp]
theorem merge_mergeSelfEquiv_symm (π : {π : PlanePartition // π.IsSymmetric}) :
    (mergeSelfEquiv.symm π).2.merge (mergeSelfEquiv.symm π).2 = π.val := by
  rw [← val_mergeSelfEquiv_apply, Equiv.apply_symm_apply]

/-- The row lengths of the shape of the tableau of a symmetric plane partition are the diagonal
entries of the plane partition. -/
@[simp]
theorem rowLen_fst_mergeSelfEquiv_symm (π : {π : PlanePartition // π.IsSymmetric}) (i : ℕ) :
    (mergeSelfEquiv.symm π).1.rowLen i = π.val (i, i) := by
  rw [← merge_apply_diag (mergeSelfEquiv.symm π).2 (mergeSelfEquiv.symm π).2,
    merge_mergeSelfEquiv_symm]

end ReverseSSYT

namespace BoundedReverseSSYT

variable {r k : ℕ}

/-- **Symmetric plane partitions with at most `r` rows** are the reverse semistandard tableaux of
all shapes with entries smaller than `r`, through the merge of a tableau with itself. -/
noncomputable def mergeSelfEquiv (r : ℕ) :
    (Σ ν : YoungDiagram, BoundedReverseSSYT r ν) ≃
      {π : PlanePartition // π.IsSymmetric ∧ π.numRows ≤ r} :=
  .ofBijective (fun x => ⟨x.2.val.merge x.2.val, ReverseSSYT.isSymmetric_merge.2 rfl,
      ReverseSSYT.numRows_merge_le_iff.2 x.2.property⟩) <| by
    refine ⟨fun x y h => ?_, fun ⟨π, hπ, hr⟩ => ?_⟩
    · exact Function.injective_id.sigma_map (fun _ => Subtype.val_injective) <|
        ReverseSSYT.mergeSelfEquiv.injective <| Subtype.ext <| by
          simpa [Sigma.map] using Subtype.ext_iff.1 h
    · obtain ⟨⟨ν, P⟩, h⟩ := ReverseSSYT.mergeSelfEquiv.surjective ⟨π, hπ⟩
      obtain rfl : P.merge P = π := Subtype.ext_iff.1 h
      exact ⟨⟨ν, P, ReverseSSYT.numRows_merge_le_iff.1 hr⟩, rfl⟩

@[simp]
theorem val_mergeSelfEquiv_apply (x : Σ ν : YoungDiagram, BoundedReverseSSYT r ν) :
    (mergeSelfEquiv r x).val = x.2.val.merge x.2.val := (rfl)

/-- The equivalence recovers the bounded tableau from its merge with itself. -/
@[simp]
theorem mergeSelfEquiv_symm_merge {ν : YoungDiagram} (P : BoundedReverseSSYT r ν)
    (h : (P.val.merge P.val).IsSymmetric ∧ (P.val.merge P.val).numRows ≤ r) :
    (mergeSelfEquiv r).symm ⟨P.val.merge P.val, h⟩ = ⟨ν, P⟩ :=
  (mergeSelfEquiv r).symm_apply_apply ⟨ν, P⟩

/-- The bounded tableau of a symmetric plane partition with at most `r` rows merges with itself to
it. -/
@[simp]
theorem merge_mergeSelfEquiv_symm
    (π : {π : PlanePartition // π.IsSymmetric ∧ π.numRows ≤ r}) :
    ((mergeSelfEquiv r).symm π).2.val.merge ((mergeSelfEquiv r).symm π).2.val = π.val := by
  rw [← val_mergeSelfEquiv_apply, Equiv.apply_symm_apply]

/-- **Symmetric plane partitions of trace `k` with at most `r` rows** are the reverse semistandard
tableaux with entries smaller than `r` whose shape is the diagram of a partition of `k`, through the
merge of a tableau with itself. -/
noncomputable def mergeSelfEquivOfTrace (r k : ℕ) :
    (Σ μ : k.Partition, BoundedReverseSSYT r (YoungDiagram.ofPartition μ)) ≃
      {π : PlanePartition // (π.IsSymmetric ∧ π.numRows ≤ r) ∧ π.trace = k} :=
  (YoungDiagram.equivPartition.symm.sigmaCongrLeft
      (β := fun ν => BoundedReverseSSYT r ν.val)).trans <|
    (Equiv.subtypeSigmaEquiv (BoundedReverseSSYT r) (YoungDiagram.card · = k)).symm.trans <|
      ((mergeSelfEquiv r).subtypeEquiv fun x => by
        rw [val_mergeSelfEquiv_apply, ReverseSSYT.trace_merge]).trans <|
        Equiv.subtypeSubtypeEquivSubtypeInter _ (PlanePartition.trace · = k)

@[simp]
theorem val_mergeSelfEquivOfTrace_apply
    (x : Σ μ : k.Partition, BoundedReverseSSYT r (YoungDiagram.ofPartition μ)) :
    (mergeSelfEquivOfTrace r k x).val = x.2.val.merge x.2.val :=
  -- The other equivalences only repackage the shape and the bounds, so the underlying plane
  -- partition is by definition the one of `mergeSelfEquiv`.
  val_mergeSelfEquiv_apply ⟨YoungDiagram.ofPartition x.1, x.2⟩

/-- The equivalence recovers the partition of `k` and the bounded tableau from the merge of the
tableau with itself. -/
@[simp]
theorem mergeSelfEquivOfTrace_symm_merge {μ : k.Partition}
    (P : BoundedReverseSSYT r (YoungDiagram.ofPartition μ))
    (h : ((P.val.merge P.val).IsSymmetric ∧ (P.val.merge P.val).numRows ≤ r) ∧
      (P.val.merge P.val).trace = k) :
    (mergeSelfEquivOfTrace r k).symm ⟨P.val.merge P.val, h⟩ = ⟨μ, P⟩ :=
  (Equiv.symm_apply_eq _).2 (Subtype.ext (val_mergeSelfEquivOfTrace_apply ⟨μ, P⟩).symm)

/-- The bounded tableau of a symmetric plane partition of trace `k` with at most `r` rows merges
with itself to it. -/
@[simp]
theorem merge_mergeSelfEquivOfTrace_symm
    (π : {π : PlanePartition // (π.IsSymmetric ∧ π.numRows ≤ r) ∧ π.trace = k}) :
    ((mergeSelfEquivOfTrace r k).symm π).2.val.merge
      ((mergeSelfEquivOfTrace r k).symm π).2.val = π.val := by
  rw [← val_mergeSelfEquivOfTrace_apply, Equiv.apply_symm_apply]

/-- The size of the symmetric plane partition of trace `k` obtained from a bounded tableau is `k`
plus twice the size of the tableau. -/
theorem size_mergeSelfEquivOfTrace
    (x : Σ μ : k.Partition, BoundedReverseSSYT r (YoungDiagram.ofPartition μ)) :
    (mergeSelfEquivOfTrace r k x).val.size = 2 * x.2.val.size + k := by
  rw [val_mergeSelfEquivOfTrace_apply, ReverseSSYT.size_merge, YoungDiagram.card_ofPartition,
    two_mul]

end BoundedReverseSSYT

end TauCeti
