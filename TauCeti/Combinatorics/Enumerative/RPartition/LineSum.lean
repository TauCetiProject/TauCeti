/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.IrreducibleLineSumCount
public import TauCeti.Combinatorics.Enumerative.RPartition.Sum
public import TauCeti.Data.Matrix.LineSum.Decomposition
import TauCeti.Combinatorics.Enumerative.LineSumDecomposition

/-!
# The `2`-partition of a matrix with constant line sums

Let `A` be a square matrix with rows and columns labelled by `ι`, all of whose row and column sums
are equal to `r ≠ 0`, and with entries in `ℕ` or in another canonically ordered cancellative
additive monoid. Its irreducible components are pairs `(S, T)` of a set of rows and a set of columns
of the same size, and every row and every column lies in exactly one of them. So the sets
`{0} × S ∪ {1} × T` are the parts of a `2`-partition of `ι`, a partition of `Fin 2 × ι` whose parts
have two slices of the same size. The coarser `2`-partitions are those whose parts are components of
`A`.

A matrix of natural numbers is determined by its `2`-partition and its irreducible submatrices on
the parts, and these can be prescribed. This turns a sum over the matrices with line sum `r`,
with a weight for each irreducible component, into a sum over all `2`-partitions, to which
the exponential formula for `2`-partitions applies when the weights depend only on the sizes of the
components.

## Main definitions

* `Matrix.HasMarginals.componentRPartition`: the `2`-partition of a matrix with constant line sums.

## Main results

* `Matrix.HasMarginals.sumOrderIso_componentRPartition`: it corresponds to the support partition of
  the matrix.
* `Matrix.HasMarginals.mem_parts_componentRPartition`,
  `Matrix.HasMarginals.parts_componentRPartition`: its parts are the irreducible components.
* `Matrix.HasMarginals.componentRPartition_eq_iff`: it is the only `2`-partition into irreducible
  components.
* `Matrix.HasMarginals.componentRPartition_le_iff`: the `2`-partitions that it refines are the
  `2`-partitions into components.
* `Matrix.HasMarginals.componentRPartition_eq_top_iff`: for a nonempty matrix, it is the coarsest
  `2`-partition exactly when the matrix is irreducible.
* `TauCeti.sum_marginMatrices_prod_supportPartition_eq_sum_rPartition`: the weighted count of the
  matrices with constant line sums as a sum over the `2`-partitions.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, 2nd edition, §5.5, the discussion preceding
  Proposition 5.5.8, and its proof.
* `Matrix.HasMarginals.parts_componentRPartition` is the statement of
  `exists_rPartition_parts_eq_irreducibleComponents` in
  `EnumerativeCombinatorics/ExponentialFormula/LineSumComponent.lean`, and
  `TauCeti.sum_marginMatrices_prod_supportPartition_eq_sum_rPartition` is adapted from
  `sum_lineSumMatrices_prod_irreducibleComponents_eq_sum_rPartition` in
  `EnumerativeCombinatorics/ExponentialFormula/LineSumIrreducible.lean`, of
  <https://github.com/AxiomMath/EnumerativeCombinatorics> (Colin Defant, Apache-2.0, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`). There the matrices have rows and columns labelled by
  `Fin n` and entries in `ℕ`, and the partition is built directly from the components. Here it is
  obtained from the connected components of the support graph.
-/

public section

open Finset TauCeti

namespace Matrix.HasMarginals

variable {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid M] [PartialOrder M]
  [IsOrderedCancelAddMonoid M] [CanonicallyOrderedAdd M] {A : Matrix ι ι M} {r : M}

/-- **The `2`-partition of a matrix with constant line sums.** For a square matrix `A` with all row
and column sums equal to `r ≠ 0`, it is the partition of `Fin 2 × ι` into the sets
`{0} × S ∪ {1} × T`, where `(S, T)` runs over the irreducible components of `A`. -/
noncomputable def componentRPartition (hA : A.HasMarginals (fun _ => r) (fun _ => r))
    (hr : r ≠ 0) : RPartition 2 ι :=
  RPartition.sumOrderIso.symm ⟨A.supportPartition, fun _ hB =>
    ((hA.mem_parts_supportPartition_iff hr).1 hB).isLineSumComponent.card_eq⟩

/-- The `2`-partition of `A`, as a partition of the rows and columns together, is the support
partition of `A`. -/
@[simp]
theorem sumOrderIso_componentRPartition (hA : A.HasMarginals (fun _ => r) (fun _ => r))
    (hr : r ≠ 0) :
    (RPartition.sumOrderIso (hA.componentRPartition hr)).val = A.supportPartition := by
  rw [componentRPartition, OrderIso.apply_symm_apply]

/-- A set of pairs is a part of the `2`-partition of `A` exactly when its two slices, as a set of
rows and a set of columns, form an irreducible component of `A`. -/
@[simp]
theorem mem_parts_componentRPartition (hA : A.HasMarginals (fun _ => r) (fun _ => r))
    (hr : r ≠ 0) {B : Finset (Fin 2 × ι)} :
    B ∈ (hA.componentRPartition hr).val.parts ↔
      A.IsIrreducibleLineSumComponent r (B.prodSlice 0) (B.prodSlice 1) := by
  rw [componentRPartition, RPartition.mem_parts_sumOrderIso_symm,
    hA.mem_parts_supportPartition_iff hr, toLeft_disjSum, toRight_disjSum]

/-- **The irreducible components form a `2`-partition**: the parts of the `2`-partition of `A` are
the sets `{0} × S ∪ {1} × T`, for the irreducible components `(S, T)` of `A`. -/
theorem parts_componentRPartition (hA : A.HasMarginals (fun _ => r) (fun _ => r)) (hr : r ≠ 0)
    [DecidablePred fun c : Finset ι × Finset ι => A.IsIrreducibleLineSumComponent r c.1 c.2] :
    (hA.componentRPartition hr).val.parts =
      ({c | A.IsIrreducibleLineSumComponent r c.1 c.2} : Finset (Finset ι × Finset ι)).image
        fun c => c.1.map (Function.Embedding.sectR 0 ι) ∪
          c.2.map (Function.Embedding.sectR 1 ι) := by
  ext B
  simp only [mem_parts_componentRPartition, mem_image, mem_filter, mem_univ, true_and]
  refine ⟨fun h => ⟨(B.prodSlice 0, B.prodSlice 1), h, ?_⟩, ?_⟩
  · exact ext_prodSlice (Fin.forall_fin_two.2 (by simp))
  · rintro ⟨c, hc, rfl⟩
    simpa using hc

/-- A `2`-partition is the `2`-partition of `A` exactly when each of its parts is an irreducible
component of `A`. -/
theorem componentRPartition_eq_iff (hA : A.HasMarginals (fun _ => r) (fun _ => r)) (hr : r ≠ 0)
    {π : RPartition 2 ι} :
    hA.componentRPartition hr = π ↔ ∀ B ∈ π.val.parts,
      A.IsIrreducibleLineSumComponent r (B.prodSlice 0) (B.prodSlice 1) := by
  rw [componentRPartition, OrderIso.symm_apply_eq, Subtype.ext_iff, hA.supportPartition_eq_iff hr,
    RPartition.parts_sumOrderIso, forall_mem_image]
  simp only [toLeft_disjSum, toRight_disjSum]

/-- A `2`-partition is coarser than the `2`-partition of `A` exactly when each of its parts is a
component of `A`. -/
theorem componentRPartition_le_iff (hA : A.HasMarginals (fun _ => r) (fun _ => r)) (hr : r ≠ 0)
    {π : RPartition 2 ι} :
    hA.componentRPartition hr ≤ π ↔ ∀ B ∈ π.val.parts,
      A.IsLineSumComponent r (B.prodSlice 0) (B.prodSlice 1) := by
  rw [componentRPartition, OrderIso.symm_apply_le, ← Subtype.coe_le_coe,
    hA.supportPartition_le_iff hr, RPartition.parts_sumOrderIso, forall_mem_image]
  simp only [toLeft_disjSum, toRight_disjSum]

/-- The `2`-partition of a nonempty matrix `A` is the coarsest one exactly when `A` is
irreducible. -/
@[simp]
theorem componentRPartition_eq_top_iff [Nonempty ι]
    (hA : A.HasMarginals (fun _ => r) (fun _ => r)) (hr : r ≠ 0) :
    hA.componentRPartition hr = ⊤ ↔ A.IsIrreducibleLineSumComponent r univ univ := by
  rw [componentRPartition_eq_iff, RPartition.coe_top,
    Finpartition.parts_top univ_nonempty.ne_empty]
  simp

end Matrix.HasMarginals

namespace TauCeti

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R] {r : ℕ}

/-- **Attaching irreducible matrices to the parts of a `2`-partition, with weights.** For `r ≠ 0`,
the sum over the matrices of natural numbers with all row and column sums equal to `r` of the
products of the weights `w B`, where `B` runs over the irreducible components as sets of rows and
columns, is a sum over the `2`-partitions `π`. The term of `π` is the product over its parts of
`f_r(m) w(S ⊔ T)`, where `S` and `T` are the two slices of the part, `m` is their size and `f_r(m)`
is the number of irreducible `m × m` matrices with line sum `r`. -/
theorem sum_marginMatrices_prod_supportPartition_eq_sum_rPartition (hr : r ≠ 0)
    (w : Finset (ι ⊕ ι) → R) :
    ∑ A ∈ marginMatrices (fun _ : ι => r) (fun _ : ι => r),
        ∏ B ∈ A.supportPartition.parts, w B =
      ∑ π : RPartition 2 ι, ∏ B ∈ π.val.parts,
        (irreducibleLineSumCount r #(B.prodSlice 0) : R) *
          w ((B.prodSlice 0).disjSum (B.prodSlice 1)) := by
  -- A part with more rows than columns, or fewer, carries no irreducible matrix.
  rw [sum_marginMatrices_prod_supportPartition hr w,
    ← sum_filter_of_ne (p := fun P => ∀ B ∈ P.parts, #B.toLeft = #B.toRight)
    fun P _ hP B hB => ?_]
  · rw [sum_subtype (p := fun P => ∀ B ∈ P.parts, #B.toLeft = #B.toRight) _ (by simp),
      ← RPartition.sumOrderIso.toEquiv.sum_comp]
    refine sum_congr rfl fun π _ => ?_
    rw [OrderIso.coe_toEquiv, prod_congr rfl fun B hB => by
      rw [natCard_isIrreducibleLineSumComponent_univ (Fintype.card_coe _)
        ((Fintype.card_coe _).trans ((RPartition.sumOrderIso π).property B hB).symm)],
      RPartition.prod_parts_sumOrderIso π fun B =>
        (irreducibleLineSumCount r #B.toLeft : R) * w B]
    simp only [toLeft_disjSum]
  · by_contra hcard
    refine hP (prod_eq_zero hB ?_)
    rw [Nat.card_eq_zero.2 (.inl ⟨fun X => hcard ?_⟩), Nat.cast_zero, zero_mul]
    simpa using X.property.isLineSumComponent.card_eq

end TauCeti
