/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph
import Mathlib.Order.Antisymmetrization
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.SetTheory.Cardinal.Order
import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Homotopy
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.SimplicialApproximation
import TauCeti.AlgebraicTopology.SimplicialSet.Realization.OrderComplex

/-!
# Homotopies between realizations of monotone maps

A monotone map `f : P →o Q` induces a simplicial map of order complexes, and hence a continuous map
of their realizations. If `f ≤ g` pointwise, the maps induced by `f` and `g` are homotopic. In
general they are not contiguous: for `p < p'` the values `g p` and `f p'` need not be comparable.
The homotopy is that of the maps of nerves given by the natural transformation `f ⟶ g`
(`CategoryTheory.Functor.classifyingSpaceMap_homotopic_of_zigzag`), transported along the comparison
of the realization of the nerve with that of the order complex. This comparison is a homeomorphism
for partial orders, to which preorders are reduced by breaking ties.

Up to homotopy, every simplicial map `f` from a complex `K` to an order complex comes from a
monotone map: on the barycentric subdivision of `K`, its realization is homotopic to that of the
monotone map `f.topVertex` which sends a face `s` of `K` to a greatest element of `f(s)`.

## Main results

* `TauCeti.AbstractSimplicialComplex.homotopic_realizationMap_orderComplexMap_of_le`: comparable
  monotone maps have homotopic realizations.
* `PreAbstractSimplicialComplex.SimplicialMap.homotopic_realizationMap_topVertex`: on the
  barycentric subdivision, a simplicial map `f` to an order complex is homotopic to `f.topVertex`.

## References

* D. Quillen, *Homotopy properties of the poset of nontrivial p-subgroups of a group*, Adv. Math.
  28 (1978), 101–128, §1.3.
-/

public section

open PreAbstractSimplicialComplex

namespace TauCeti.AbstractSimplicialComplex

open _root_.AbstractSimplicialComplex

universe u v

/-- For partial orders `P`, the homotopy is that of the maps of nerves, read on order complexes. -/
private theorem homotopic_of_le_of_partialOrder {P Q : Type u} [PartialOrder P] [Preorder Q]
    [DecidableEq Q] {f g : P →o Q} (hfg : f ≤ g) :
    (orderComplexMap f).realizationMap.Homotopic (orderComplexMap g).realizationMap := by
  have key (h : P →o Q) : (orderComplexMap h).realizationMap =
      ((orderComplexRealizationMap Q).hom.comp h.toFunctor.classifyingSpaceMap.hom).comp
        (orderComplexRealizationHomeomorph P).symm.toContinuousMap := by
    ext1 x
    obtain ⟨y, rfl⟩ := (orderComplexRealizationHomeomorph P).surjective x
    rw [ContinuousMap.comp_apply, Homeomorph.coe_toContinuousMap, Homeomorph.symm_apply_apply,
      orderComplexRealizationHomeomorph_apply]
    exact (orderComplexRealizationMap_naturality_apply h y).symm
  rw [key f, key g]
  exact ((ContinuousMap.Homotopic.refl _).comp
    (CategoryTheory.Functor.classifyingSpaceMap_homotopic_of_zigzag
      (.of_hom { app p := CategoryTheory.homOfLE (hfg p) }))).comp (.refl _)

/-- Breaking the ties of a preorder `P` gives a partial order with the same chains, in any larger
universe. -/
private theorem exists_partialOrder_equiv (P : Type u) [Preorder P] :
    ∃ (P' : Type (max u v)) (_ : PartialOrder P') (e : P' ≃ P), Monotone e ∧
      ∀ p q, p ≤ q → e.symm p ≤ e.symm q ∨ e.symm q ≤ e.symm p := by
  -- Order `P` lexicographically by the class of `p` in the antisymmetrization and an injective
  -- function to a linear order.
  let φ (p : ULift.{v} P) : Antisymmetrization P (· ≤ ·) ×ₗ Cardinal.{u} :=
    toLex (toAntisymmetrization _ p.down, embeddingToCardinal p.down)
  have hφ : Function.Injective φ := fun p q h ↦
    ULift.down_injective (embeddingToCardinal.injective (congrArg (fun z ↦ (ofLex z).2) h))
  refine ⟨ULift.{v} P, PartialOrder.lift φ hφ, Equiv.ulift, fun p q h ↦ ?_, fun p q h ↦ ?_⟩
  · rcases Prod.Lex.le_iff.1 h with h | h
    · exact toAntisymmetrization_le_toAntisymmetrization_iff.1 h.le
    · exact toAntisymmetrization_le_toAntisymmetrization_iff.1 h.1.le
  · rcases (toAntisymmetrization_le_toAntisymmetrization_iff.2 h).lt_or_eq with h | h
    · exact .inl (Prod.Lex.le_iff.2 (.inl h))
    · exact (le_total (embeddingToCardinal p) (embeddingToCardinal q)).imp
        (fun h' ↦ Prod.Lex.le_iff.2 (.inr ⟨h, h'⟩)) fun h' ↦ Prod.Lex.le_iff.2 (.inr ⟨h.symm, h'⟩)

variable {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]

/-- **Comparable monotone maps have homotopic realizations.** If `f ≤ g` are monotone maps between
preorders, then the realizations of the simplicial maps of order complexes which they induce are
homotopic. -/
theorem homotopic_realizationMap_orderComplexMap_of_le [DecidableEq Q] {f g : P →o Q}
    (hfg : f ≤ g) :
    (orderComplexMap f).realizationMap.Homotopic (orderComplexMap g).realizationMap := by
  classical
  obtain ⟨P', _, e, he, he'⟩ := exists_partialOrder_equiv.{u, v} P
  let ι : SimplicialMap (orderComplex P).toPreAbstractSimplicialComplex
      (orderComplex P').toPreAbstractSimplicialComplex :=
    ⟨e.symm, fun σ hσ ↦ mem_orderComplex_iff'.2 ⟨(mem_orderComplex_iff'.1 hσ).1.image _, by
      simp only [Finset.forall_mem_image]
      intro p hp q hq
      exact (le_or_le_of_mem_orderComplex hσ hp hq).elim (he' p q) fun h ↦ (he' q p h).symm⟩⟩
  let d : ULift.{u} Q →o Q := ⟨ULift.down, fun _ _ h ↦ h⟩
  have key (h : P →o Q) : (orderComplexMap h).realizationMap =
      (orderComplexMap d).realizationMap.comp
        ((orderComplexMap (h.comp ⟨e, he⟩).uliftRightMap).realizationMap.comp ι.realizationMap) := by
    rw [← SimplicialMap.realizationMap_comp, ← SimplicialMap.realizationMap_comp]
    refine congrArg _ (DFunLike.ext _ _ fun p ↦ ?_)
    have hι : ι p = e.symm p := rfl
    have hd (q : ULift.{u} Q) : d q = q.down := rfl
    simp [hι, hd]
  rw [key f, key g]
  exact (ContinuousMap.Homotopic.refl _).comp
    ((homotopic_of_le_of_partialOrder fun p ↦ hfg (e p)).comp (.refl _))

end TauCeti.AbstractSimplicialComplex

namespace PreAbstractSimplicialComplex.SimplicialMap

open TauCeti.AbstractSimplicialComplex AbstractSimplicialComplex

variable {κ P : Type*} [Preorder P] [DecidableEq P]

/-- **Simplicial maps to order complexes are monotone up to homotopy.** Read on the barycentric
subdivision of `K`, the realization of a simplicial map `f` from `K` to the order complex of `P` is
homotopic to the realization of the monotone map `f.topVertex`. -/
theorem homotopic_realizationMap_topVertex {K : AbstractSimplicialComplex κ}
    (f : SimplicialMap K.toPreAbstractSimplicialComplex
      (orderComplex P).toPreAbstractSimplicialComplex) :
    (f.realizationMap.comp
      (barycentricSubdivisionRealizationHomeomorph K).toContinuousMap).Homotopic
        (orderComplexMap f.topVertex).realizationMap := by
  refine ⟨affineHomotopy _ _ fun x ↦ ?_⟩
  obtain ⟨s, hs⟩ := exists_isGreatest_of_mem_orderComplex (support_mem _ x)
  refine (orderComplex P).isRelLowerSet_faces.mem_of_le
    (f.map_face s.property) (Finset.union_subset ?_ ?_)
    ((support_nonempty _ _).mono Finset.subset_union_left)
  · rw [ContinuousMap.comp_apply,
      TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap]
    refine Finset.image_subset_image ?_
    rw [Homeomorph.coe_toContinuousMap, barycentricSubdivisionRealizationHomeomorph_apply]
    exact support_barycentricSubdivisionRealizationMap_subset K (fun t ht ↦ hs.2 ht) subset_rfl
  · -- The barycentric subdivision is by definition the order complex of the poset of faces.
    refine (TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap
      (orderComplexMap f.topVertex) x).subset.trans (Finset.image_subset_iff.2 fun t ht ↦ ?_)
    rw [orderComplexMap_apply]
    exact Finset.image_subset_image (hs.2 ht) (f.isGreatest_topVertex t).1

end PreAbstractSimplicialComplex.SimplicialMap
