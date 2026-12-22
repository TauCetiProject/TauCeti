/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.PathBranching
public import TauCeti.Combinatorics.Young.StandardTableau.Corner.Path

/-!
# Projector branching over the addable boxes

Adding a last strand sends a seminormal path idempotent to the sum of the path idempotents
obtained by putting the new largest label at each addable box of its endpoint shape. Every
addable box occurs, including when the starting shape is empty. The formula is over any field
and assumes the quantum-integer criterion at the larger level; in particular it includes
`q² = 1` in the characteristics allowed by that criterion.

The combinatorial equivalence `TauCeti.StandardYoungTableau.addLastEquiv` converts the joint
additive-content test into these explicit Young-graph branches. No spectral denominator is
extended to a singular fibre. This is the addable-box indexing for induction of path ideals.
Through their endpoint shapes, the one-box extensions of a path correspond to the partitions whose
Young diagrams contain its shape (`TauCeti.TypeAHeckeAlgebra.successorShapeEquiv`).

## References

* A. Mathas, *Seminormal forms and Gram determinants for cellular algebras*,
  J. Reine Angew. Math. 619 (2008), 141–173, Section 3.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

open YoungTableau StandardYoungTableau

variable {K : Type*} [Field K] {q : Kˣ} {n : ℕ}

/-- Adding a strand splits a path idempotent over all addable boxes, with one term per box. -/
theorem strandIncl_seminormalPathIdempotent_eq_sum_addables
    (hn : ∀ d : ℕ, 0 < d → d ≤ n + 1 → additiveContent ((q : K) ^ 2) d ≠ 0)
    (t : Σ p : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition p)) :
    strandIncl K q n
        (seminormalPathIdempotent (fun d hd hdn => hn d hd (hdn.trans (Nat.le_succ n))) t) =
      ∑ c : {c : ℕ × ℕ // YoungDiagram.IsAddable (YoungDiagram.ofPartition t.1) c},
        seminormalPathIdempotent hn (addLast t c) := by
  classical
  let e := addLastEquiv (additiveContent ((q : K) ^ 2))
    (fun μ hμ => μ.injOn_additiveContent_cellContent_of_forall_ne_zero
      (pow_ne_zero 2 q.ne_zero) (fun d hd hdμ => hn d hd (by omega))) t
  calc
    _ = ∑ u : {u : (Σ p : (n + 1).Partition,
        StandardYoungTableau (YoungDiagram.ofPartition p)) // ∀ i : Fin n,
          additiveContent ((q : K) ^ 2) (labelContent t.2.toTableau
            (Fin.cast (YoungDiagram.card_ofPartition t.1).symm i)) =
          additiveContent ((q : K) ^ 2) (labelContent u.2.toTableau
            (Fin.cast (YoungDiagram.card_ofPartition u.1).symm i.castSucc))},
        seminormalPathIdempotent hn u.val := by
      rw [strandIncl_seminormalPathIdempotent _ hn, ← Finset.sum_filter]
      exact Finset.sum_subtype _ (by simp [hasSameAdditiveContentPrefix_iff]) _
    _ = _ := (Fintype.sum_equiv e _ _ fun c =>
      congrArg (seminormalPathIdempotent hn) (addLastEquiv_apply _ _ t c).symm).symm

/-- Extending a path at an addable box keeps the additive contents of its old labels. -/
theorem hasSameAdditiveContentPrefix_addLast
    (t : Σ p : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition p))
    (c : {c : ℕ × ℕ // YoungDiagram.IsAddable (YoungDiagram.ofPartition t.1) c}) :
    HasSameAdditiveContentPrefix q t (addLast t c) :=
  (hasSameAdditiveContentPrefix_iff _ _).mpr fun i ↦ by rw [labelContent_addLast_castSucc]

/-- Under the quantum-integer criterion, the paths extending a path `t` by one label correspond,
through their endpoint shapes, to the partitions whose Young diagrams contain the shape of `t`.
These index the summands of one-box induction. -/
noncomputable def successorShapeEquiv
    (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0)
    (t : Σ p : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition p)) :
    {u // HasSameAdditiveContentPrefix q t u} ≃
      {ν : (n + 1).Partition // YoungDiagram.ofPartition t.1 ≤ YoungDiagram.ofPartition ν} :=
  Equiv.ofBijective
    (fun u ↦ ⟨u.val.1, by
      obtain ⟨c, -, hc⟩ := u.property.exists_isAddable_addCell_eq hn
      exact hc ▸ YoungDiagram.le_addCell _ c⟩)
    ⟨fun _ _ h ↦ hasSameAdditiveContentPrefix_shape_injective hn t (congrArg Subtype.val h),
      fun ν ↦ by
        obtain ⟨c, hc, hce⟩ := YoungDiagram.exists_isCorner_erase_eq_of_le ν.property
          (by simp only [YoungDiagram.card_ofPartition])
        have hca : YoungDiagram.IsAddable (YoungDiagram.ofPartition t.1) c :=
          hce ▸ hc.isAddable_erase
        refine ⟨⟨addLast t ⟨c, hca⟩, hasSameAdditiveContentPrefix_addLast t ⟨c, hca⟩⟩,
          Subtype.ext (YoungDiagram.ofPartition_injective ?_)⟩
        rw [ofPartition_addLast]
        -- The added box is `c`, which restores the corner erased from the diagram of `ν`.
        exact (congrArg (·.addCell c) hce.symm).trans hc.addCell_erase⟩

/-- The partition attached to a successor path by `successorShapeEquiv` is its endpoint shape. -/
@[simp]
theorem coe_successorShapeEquiv_apply
    (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0)
    (t : Σ p : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition p))
    (u : {u // HasSameAdditiveContentPrefix q t u}) :
    (successorShapeEquiv hn t u : (n + 1).Partition) = u.val.1 :=
  (rfl)

/-- The successor path attached to a partition by the inverse of `successorShapeEquiv` ends at
that partition. -/
@[simp]
theorem fst_successorShapeEquiv_symm_apply
    (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0)
    (t : Σ p : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition p))
    (ν : {ν : (n + 1).Partition // YoungDiagram.ofPartition t.1 ≤ YoungDiagram.ofPartition ν}) :
    ((successorShapeEquiv hn t).symm ν).val.1 = ν.val := by
  rw [← coe_successorShapeEquiv_apply hn t, Equiv.apply_symm_apply]

end TauCeti.TypeAHeckeAlgebra
