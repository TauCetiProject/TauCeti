/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Matrix.LineSum.Component
public import TauCeti.Order.Partition.Sum
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Setoid

/-!
# Decomposing a matrix with constant line sums into irreducible blocks

Let `A` be a matrix with rows `ι` and columns `κ`, all of whose row and column sums are equal to
`r ≠ 0`, and with entries in `ℕ` or in another canonically ordered cancellative additive monoid. Up
to the order of the rows and columns, `A` is block diagonal, and its blocks are its irreducible
components `Matrix.IsIrreducibleLineSumComponent`. This file turns that statement into a bijection:
`A` amounts to a partition of its rows and columns and, for each part, an irreducible matrix with
the same line sum. It is the reason why the generating function of all matrices with line sum `r` is
the exponential of that of the irreducible ones.

The rows and columns are partitioned together, as the disjoint union `ι ⊕ κ`. A part `B` has the set
of rows `B.toLeft` and the set of columns `B.toRight`. The partition that belongs to `A` is
`Matrix.supportPartition A`, whose parts are the connected components of the bipartite graph of the
nonzero entries. No condition on the partition is needed in the bijection: an irreducible matrix has
as many rows as columns and at least one row, so there is no family of irreducible matrices on a
partition with a part that violates this.

## Main definitions

* `Finpartition.lineSumBlocksEquiv P hr`: the matrices with line sum `r` and support partition `P`
  correspond to the families of irreducible matrices on the parts of `P`.
* `TauCeti.lineSumBlocksEquiv hr`: the matrices with line sum `r` correspond to the partitions of
  the rows and columns together with such a family.

## Main results

* `Matrix.HasMarginals.mem_parts_supportPartition_iff`: the parts of the support partition are the
  irreducible components.
* `Matrix.HasMarginals.supportPartition_eq_iff`: the support partition is the only partition into
  irreducible components.
* `Matrix.HasMarginals.supportPartition_le_iff`: the partitions coarser than the support partition
  are the partitions into components.
* `Matrix.HasMarginals.forall_apply_ne_iff`: no entry is equal to the line sum exactly when no
  irreducible component has just one row.
* `Matrix.HasMarginals.submatrix_eq_blockDiagonal'`: a matrix with constant line sums is block
  diagonal along every partition into components.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, 2nd edition, §5.5, Proposition 5.5.8 and
  the discussion preceding it.
* The gluing of blocks and the bijection are adapted from
  `exists_mem_lineSumMatrices_forall_block_eq`,
  `card_lineSumMatrices_filter_isIrreducibleComponent_pairSlice` and
  `prod_irreducibleComponents_ite_eq_ite` in
  `EnumerativeCombinatorics/ExponentialFormula/LineSumIrreducible.lean`, and the partition into
  components from `exists_rPartition_parts_eq_irreducibleComponents` in
  `EnumerativeCombinatorics/ExponentialFormula/LineSumComponent.lean`, of
  <https://github.com/AxiomMath/EnumerativeCombinatorics> (Colin Defant, Apache-2.0, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`). There the rows and columns are both labelled by
  `Fin n`, and the partitions are balanced partitions of `Fin 2 × Fin n`.
-/

public section

open Finset

namespace Matrix

variable {ι κ M : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [AddCommMonoid M] [PartialOrder M] [IsOrderedCancelAddMonoid M] [CanonicallyOrderedAdd M]
  {A : Matrix ι κ M} {r : M}

/-- **The parts of the support partition are the irreducible components**: if all line sums of `A`
are equal to `r ≠ 0`, then a set `B` of rows and columns is a part of the support partition exactly
when its rows and its columns form an irreducible component of `A`. -/
theorem HasMarginals.mem_parts_supportPartition_iff
    (hA : A.HasMarginals (fun _ => r) (fun _ => r)) (hr : r ≠ 0) {B : Finset (ι ⊕ κ)} :
    B ∈ A.supportPartition.parts ↔ A.IsIrreducibleLineSumComponent r B.toLeft B.toRight := by
  rw [supportPartition_def, SimpleGraph.mem_parts_blocks_reachableSetoid_iff,
    isIrreducibleLineSumComponent_iff_exists_supp_eq hr hA, toLeft_disjSum_toRight]

/-- If all line sums of `A` are equal to `r ≠ 0`, a partition `P` of the rows and columns together
is the support partition of `A` exactly when each of its parts is an irreducible component of
`A`. -/
theorem HasMarginals.supportPartition_eq_iff
    (hA : A.HasMarginals (fun _ => r) (fun _ => r)) (hr : r ≠ 0)
    {P : Finpartition (univ : Finset (ι ⊕ κ))} :
    A.supportPartition = P ↔
      ∀ B ∈ P.parts, A.IsIrreducibleLineSumComponent r B.toLeft B.toRight := by
  simp only [supportPartition_def, SimpleGraph.blocks_reachableSetoid_eq_iff, Subtype.forall,
    isIrreducibleLineSumComponent_iff_exists_supp_eq hr hA, toLeft_disjSum_toRight]

/-- If all line sums of `A` are equal to `r ≠ 0`, a partition `P` of the rows and columns together
is coarser than the support partition of `A` exactly when each of its parts is a component of
`A`. -/
theorem HasMarginals.supportPartition_le_iff
    (hA : A.HasMarginals (fun _ => r) (fun _ => r)) (hr : r ≠ 0)
    {P : Finpartition (univ : Finset (ι ⊕ κ))} :
    A.supportPartition ≤ P ↔ ∀ B ∈ P.parts, A.IsLineSumComponent r B.toLeft B.toRight := by
  rw [Finpartition.le_iff_forall_part_subset]
  refine ⟨fun h B hB => ?_, fun h v => ?_⟩
  · -- The row and the column of a nonzero entry lie in the same part of `P`.
    have key {i : ι} {j : κ} (hij : A i j ≠ 0) : .inl i ∈ B ↔ .inr j ∈ B := by
      have hadj : A.supportGraph.Adj (.inl i) (.inr j) := (A.supportGraph_adj_inl_inr i j).2 hij
      have hj : .inr j ∈ P.part (.inl i) := h _ (mem_part_supportPartition.2 hadj.reachable)
      have hi : .inl i ∈ P.part (.inr j) := h _ (mem_part_supportPartition.2 hadj.symm.reachable)
      exact ⟨fun hiB => P.part_eq_of_mem hB hiB ▸ hj, fun hjB => P.part_eq_of_mem hB hjB ▸ hi⟩
    refine (isLineSumComponent_iff_forall_mem_iff_mem hr hA).2
      ⟨?_, fun i j hij => by simpa using key hij⟩
    obtain ⟨i | j, hv⟩ := P.nonempty_of_mem_parts hB
    · exact ⟨i, mem_toLeft.2 hv⟩
    · obtain ⟨i, -, hij⟩ := exists_ne_zero_of_sum_ne_zero
        ((((hasMarginals_def _ _ _).1 hA).2 j).trans_ne hr)
      exact ⟨i, mem_toLeft.2 ((key hij).2 hv)⟩
  · -- The irreducible component of `v` is contained in every component that contains `v`.
    have hS := (hA.mem_parts_supportPartition_iff hr).1 (A.supportPartition.part_mem.2 (mem_univ v))
    have hP := h _ (P.part_mem.2 (mem_univ v))
    have hdisj : ¬Disjoint (A.supportPartition.part v).toLeft (P.part v).toLeft := by
      have hv := A.supportPartition.mem_part (mem_univ v)
      have hv' := P.mem_part (mem_univ v)
      rcases v with i | j
      · exact not_disjoint_iff.2 ⟨i, mem_toLeft.2 hv, mem_toLeft.2 hv'⟩
      · rw [hS.isLineSumComponent.disjoint_iff_disjoint hr hA hP]
        exact not_disjoint_iff.2 ⟨j, mem_toRight.2 hv, mem_toRight.2 hv'⟩
    rw [← toLeft_disjSum_toRight (u := A.supportPartition.part v), disjSum_subset]
    exact hS.subset_of_not_disjoint hr hA hP hdisj

/-- If all line sums of `A` are equal to `r ≠ 0`, no entry of `A` is equal to `r` exactly when no
part of the support partition contains just one row. -/
theorem HasMarginals.forall_apply_ne_iff
    (hA : A.HasMarginals (fun _ => r) (fun _ => r)) (hr : r ≠ 0) :
    (∀ i j, A i j ≠ r) ↔ ∀ B ∈ A.supportPartition.parts, #B.toLeft ≠ 1 := by
  constructor
  · intro h B hB hcard
    have hirr := (hA.mem_parts_supportPartition_iff hr).1 hB
    obtain ⟨i, hi⟩ := card_eq_one.1 hcard
    obtain ⟨j, hj⟩ := card_eq_one.1 (hirr.isLineSumComponent.card_eq.symm.trans hcard)
    rw [hi, hj, isIrreducibleLineSumComponent_singleton_iff] at hirr
    exact h i j hirr
  · intro h i j hij
    refine h (({i} : Finset ι).disjSum {j}) ?_ (by simp)
    rw [hA.mem_parts_supportPartition_iff hr, toLeft_disjSum, toRight_disjSum]
    exact isIrreducibleLineSumComponent_singleton_iff.2 hij

/-- If all line sums of `A` are equal to `r` and `P` is a partition of its rows and columns together
into components, then `A` is block diagonal along `P`: with the rows and columns listed part by
part, it is the block diagonal matrix of its submatrices on the parts. -/
theorem HasMarginals.submatrix_eq_blockDiagonal' (hA : A.HasMarginals (fun _ => r) (fun _ => r))
    {P : Finpartition (univ : Finset (ι ⊕ κ))}
    (hP : ∀ B ∈ P.parts, A.IsLineSumComponent r B.toLeft B.toRight) :
    A.submatrix P.sigmaToLeftEquiv P.sigmaToRightEquiv =
      blockDiagonal' fun B : P.parts =>
        A.submatrix (Subtype.val : B.val.toLeft → ι) (Subtype.val : B.val.toRight → κ) := by
  ext ⟨B, i⟩ ⟨C, j⟩
  by_cases hBC : B = C
  · subst hBC
    simp
  · rw [blockDiagonal'_apply_ne _ _ _ hBC, submatrix_apply, P.sigmaToLeftEquiv_apply,
      P.sigmaToRightEquiv_apply]
    by_contra h0
    -- A nonzero entry has its row and its column in the same component.
    have hj := ((hP B B.property).mem_iff_mem hA h0).1 i.property
    exact hBC (Subtype.ext (P.eq_of_mem_parts B.property C.property (mem_toRight.1 hj)
      (mem_toRight.1 j.property)))

/-- The matrix that is block diagonal along the partition `P` of its rows and columns, with
irreducible blocks of line sum `r ≠ 0`, has all line sums equal to `r` and support partition `P`. -/
private theorem hasMarginals_and_supportPartition_eq (hr : r ≠ 0)
    {P : Finpartition (univ : Finset (ι ⊕ κ))}
    {X : ∀ B : P.parts, Matrix B.val.toLeft B.val.toRight M}
    (hX : ∀ B, (X B).IsIrreducibleLineSumComponent r univ univ) :
    ((blockDiagonal' X).submatrix P.sigmaToLeftEquiv.symm
        P.sigmaToRightEquiv.symm).HasMarginals (fun _ => r) (fun _ => r) ∧
      ((blockDiagonal' X).submatrix P.sigmaToLeftEquiv.symm
        P.sigmaToRightEquiv.symm).supportPartition = P := by
  have hA : ((blockDiagonal' X).submatrix P.sigmaToLeftEquiv.symm
      P.sigmaToRightEquiv.symm).HasMarginals (fun _ => r) (fun _ => r) :=
    (hasMarginals_submatrix_equiv P.sigmaToLeftEquiv.symm P.sigmaToRightEquiv.symm
      (a := fun _ => r) (b := fun _ => r)).2 <| hasMarginals_blockDiagonal'.2 fun B =>
        ((isLineSumComponent_univ_iff hr).1 (hX B).isLineSumComponent).2
  refine ⟨hA, (hA.supportPartition_eq_iff hr).2 fun B hB => ?_⟩
  rw [isIrreducibleLineSumComponent_iff_submatrix (Equiv.refl _) (Equiv.refl _)]
  convert hX ⟨B, hB⟩
  ext i j
  simp [P.sigmaToLeftEquiv_symm_apply (B := ⟨B, hB⟩) i,
    P.sigmaToRightEquiv_symm_apply (B := ⟨B, hB⟩) j, blockDiagonal'_apply_eq]

end Matrix

open Matrix

variable {ι κ M : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [AddCommMonoid M] [PartialOrder M] [IsOrderedCancelAddMonoid M] [CanonicallyOrderedAdd M] {r : M}

namespace Finpartition

/-- **Attaching irreducible matrices to the parts of a partition**: for `r ≠ 0`, the matrices with
all line sums equal to `r` and support partition `P` correspond to the families of irreducible
matrices with line sum `r`, one with rows `B.toLeft` and columns `B.toRight` for each part `B` of
`P`. A matrix goes to its submatrices on the parts, and a family goes to the block diagonal matrix
with these blocks. -/
def lineSumBlocksEquiv (P : Finpartition (univ : Finset (ι ⊕ κ))) (hr : r ≠ 0) :
    {A : Matrix ι κ M // A.HasMarginals (fun _ => r) (fun _ => r) ∧ A.supportPartition = P} ≃
      ∀ B : P.parts, {X : Matrix B.val.toLeft B.val.toRight M //
        X.IsIrreducibleLineSumComponent r univ univ} where
  toFun A B := ⟨A.val.submatrix Subtype.val Subtype.val, by
    simpa only [Equiv.refl_apply] using
      (isIrreducibleLineSumComponent_iff_submatrix (Equiv.refl _) (Equiv.refl _)).1
        ((A.property.1.supportPartition_eq_iff hr).1 A.property.2 B B.property)⟩
  invFun X := ⟨(blockDiagonal' fun B => (X B).val).submatrix P.sigmaToLeftEquiv.symm
    P.sigmaToRightEquiv.symm, hasMarginals_and_supportPartition_eq hr fun B => (X B).property⟩
  left_inv A := Subtype.ext <| by
    dsimp only
    rw [← A.property.1.submatrix_eq_blockDiagonal' fun B hB =>
      ((A.property.1.supportPartition_eq_iff hr).1 A.property.2 B hB).isLineSumComponent]
    simp
  right_inv X := by
    ext B i j
    simp [blockDiagonal'_apply_eq]

-- `simp↓` here and below: simplify the application before `Finset.univ_eq_attach` rewrites the sets
-- of all rows and columns of a block inside its type.
/-- The irreducible blocks of a matrix are its submatrices on the parts of its support
partition. -/
@[simp↓]
theorem coe_lineSumBlocksEquiv_apply (P : Finpartition (univ : Finset (ι ⊕ κ))) (hr : r ≠ 0)
    (A : {A : Matrix ι κ M //
      A.HasMarginals (fun _ => r) (fun _ => r) ∧ A.supportPartition = P}) (B : P.parts) :
    (P.lineSumBlocksEquiv hr A B).val = A.val.submatrix Subtype.val Subtype.val :=
  (rfl)

/-- The matrix with given irreducible blocks is block diagonal, up to the order of the rows and
columns. -/
@[simp↓]
theorem coe_lineSumBlocksEquiv_symm_apply (P : Finpartition (univ : Finset (ι ⊕ κ)))
    (hr : r ≠ 0)
    (X : ∀ B : P.parts, {X : Matrix B.val.toLeft B.val.toRight M //
      X.IsIrreducibleLineSumComponent r univ univ}) :
    ((P.lineSumBlocksEquiv hr).symm X).val =
      (blockDiagonal' fun B => (X B).val).submatrix P.sigmaToLeftEquiv.symm
        P.sigmaToRightEquiv.symm :=
  (rfl)

end Finpartition

namespace TauCeti

/-- **Every matrix with constant line sums is built from irreducible ones**: for `r ≠ 0`, a matrix
with all line sums equal to `r` amounts to a partition `P` of its rows and columns together and, for
each part `B` of `P`, an irreducible matrix with line sum `r`, rows `B.toLeft` and columns
`B.toRight`. The partition is the support partition of the matrix, and the irreducible matrices are
its submatrices on the parts. -/
noncomputable def lineSumBlocksEquiv (hr : r ≠ 0) :
    {A : Matrix ι κ M // A.HasMarginals (fun _ => r) (fun _ => r)} ≃
      Σ P : Finpartition (univ : Finset (ι ⊕ κ)), ∀ B : P.parts,
        {X : Matrix B.val.toLeft B.val.toRight M // X.IsIrreducibleLineSumComponent r univ univ} :=
  (Equiv.sigmaFiberEquiv fun A => A.val.supportPartition).symm.trans <|
    Equiv.sigmaCongrRight fun P =>
      (Equiv.subtypeSubtypeEquivSubtypeInter _ fun A : Matrix ι κ M => A.supportPartition = P).trans
        (P.lineSumBlocksEquiv hr)

/-- The partition attached to a matrix with constant line sums is its support partition. -/
@[simp↓]
theorem lineSumBlocksEquiv_apply_fst (hr : r ≠ 0)
    (A : {A : Matrix ι κ M // A.HasMarginals (fun _ => r) (fun _ => r)}) :
    (lineSumBlocksEquiv hr A).1 = A.val.supportPartition :=
  (rfl)

/-- The irreducible matrices attached to a matrix with constant line sums are its submatrices on the
parts of its support partition. -/
@[simp↓]
theorem coe_lineSumBlocksEquiv_apply_snd (hr : r ≠ 0)
    (A : {A : Matrix ι κ M // A.HasMarginals (fun _ => r) (fun _ => r)})
    (B : (lineSumBlocksEquiv hr A).1.parts) :
    ((lineSumBlocksEquiv hr A).2 B).val = A.val.submatrix Subtype.val Subtype.val :=
  (rfl)

/-- The matrix attached to a partition and a family of irreducible matrices is block diagonal, up to
the order of the rows and columns. -/
@[simp↓]
theorem coe_lineSumBlocksEquiv_symm_apply (hr : r ≠ 0)
    (x : Σ P : Finpartition (univ : Finset (ι ⊕ κ)), ∀ B : P.parts,
      {X : Matrix B.val.toLeft B.val.toRight M // X.IsIrreducibleLineSumComponent r univ univ}) :
    ((lineSumBlocksEquiv hr).symm x).val =
      (blockDiagonal' fun B => (x.2 B).val).submatrix x.1.sigmaToLeftEquiv.symm
        x.1.sigmaToRightEquiv.symm :=
  (rfl)

end TauCeti
