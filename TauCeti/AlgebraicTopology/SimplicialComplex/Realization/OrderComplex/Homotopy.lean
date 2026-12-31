/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph
import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Homotopy
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.SimplicialApproximation
import TauCeti.AlgebraicTopology.SimplicialSet.Realization.OrderComplex
import TauCeti.Order.Extension.Refine
import TauCeti.Topology.Homotopy.Homotopic.Rel

/-!
# Homotopies between realizations of monotone maps

A monotone map `f : P →o Q` induces a simplicial map of order complexes, and hence a continuous map
of their realizations. If `f ≤ g` pointwise, the induced maps are homotopic relative to the full
subcomplex on the vertices where `f` and `g` agree. In general the simplicial maps are not
contiguous: for `p < p'` the values `g p` and `f p'` need not be comparable.

The natural transformation `f ⟶ g` induces a homotopy between the maps of classifying spaces
(`CategoryTheory.NatTrans.classifyingSpaceHomotopy`). On a chain where the maps agree, the
transformation restricts to the identity, so this homotopy is constant there. We transport it
along the comparison of the realization of the nerve with that of the order complex. This
comparison is a homeomorphism for partial orders, to which preorders are reduced by breaking ties.

Up to homotopy, every simplicial map `f` from a complex `K` to an order complex comes from a
monotone map: on the barycentric subdivision of `K`, its realization is homotopic to that of the
monotone map `f.topVertex` which sends a face `s` of `K` to a greatest element of `f(s)`.

## Main results

* `TauCeti.AbstractSimplicialComplex.homotopicRel_realizationMap_orderComplexMap_of_le`: comparable
  monotone maps have homotopic realizations relative to every face on which they agree.
* `PreAbstractSimplicialComplex.SimplicialMap.homotopic_realizationMap_topVertex`: on the
  barycentric subdivision, a simplicial map `f` to an order complex is homotopic to `f.topVertex`.

## References

* D. Quillen, *Homotopy properties of the poset of nontrivial p-subgroups of a group*, Adv. Math.
  28 (1978), 101–128, §1.3.
-/

public section

open CategoryTheory PreAbstractSimplicialComplex

namespace TauCeti.AbstractSimplicialComplex

open _root_.AbstractSimplicialComplex

universe u v

/-- The nerve homotopy is constant at each point where `f` and `g` agree on the support. -/
private theorem homotopicRel_classifyingSpaceMap_of_le {P Q : Type u} [PartialOrder P] [Preorder Q]
    {f g : P →o Q} (hfg : f ≤ g) :
    f.toFunctor.classifyingSpaceMap.hom.HomotopicRel g.toFunctor.classifyingSpaceMap.hom
      (orderComplexRealizationHomeomorph P ⁻¹' {x | ∀ p ∈ x.val.support, f p = g p}) := by
  classical
  let η : f.toFunctor ⟶ g.toFunctor := { app p := homOfLE (hfg p) }
  refine ⟨⟨η.classifyingSpaceHomotopy, fun t x hx ↦ ?_⟩⟩
  -- Lift `x` to the nerve of its support via the naturality of the comparison.
  let y := orderComplexRealizationHomeomorph P x
  let i : y.val.support →o P := OrderHom.Subtype.val _
  have hy : y ∈ Set.range (orderComplexMap i).realizationMap := by
    rw [TauCeti.PreAbstractSimplicialComplex.SimplicialMap.mem_range_realizationMap_iff,
      coe_orderComplexMap]
    exact ⟨y.val.support.attach, mem_orderComplex_iff'.2 ⟨(support_nonempty _ y).attach,
      fun p _ q _ ↦ le_or_le_of_mem_orderComplex (support_mem _ y) p.property q.property⟩,
      Finset.attach_image_val⟩
  obtain ⟨z, hz⟩ := hy
  obtain ⟨w, rfl⟩ := (orderComplexRealizationHomeomorph _).surjective z
  have hw : i.toFunctor.classifyingSpaceMap w = x := by
    apply (orderComplexRealizationHomeomorph P).injective
    rw [orderComplexRealizationHomeomorph_apply] at hz ⊢
    exact (orderComplexRealizationMap_naturality_apply i w).trans hz
  have h : i.toFunctor ⋙ f.toFunctor = i.toFunctor ⋙ g.toFunctor :=
    CategoryTheory.Functor.ext (fun p : y.val.support ↦ hx p.val p.property)
      (fun _ _ _ ↦ Subsingleton.elim _ _)
  have hη : Functor.whiskerLeft i.toFunctor η = eqToHom h :=
    NatTrans.ext (funext fun _ ↦ Subsingleton.elim _ _)
  rw [← hw]
  refine (NatTrans.classifyingSpaceHomotopy_whiskerLeft_apply i.toFunctor η t w).symm.trans ?_
  rw [hη, NatTrans.classifyingSpaceHomotopy_eqToHom_apply, Functor.classifyingSpaceMap_comp,
    ConcreteCategory.comp_apply]

variable {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]

/-- **Relative order homotopy.** For monotone maps `f ≤ g` between preorders, there is a homotopy
between the induced maps of realizations of order complexes that is constant at each point
supported on vertices where `f` and `g` agree. -/
theorem homotopicRel_realizationMap_orderComplexMap_of_le [DecidableEq Q] {f g : P →o Q}
    (hfg : f ≤ g) :
    (orderComplexMap f).realizationMap.HomotopicRel (orderComplexMap g).realizationMap
      {x | ∀ p ∈ x.val.support, f p = g p} := by
  classical
  obtain ⟨P', _, e, he, he'⟩ := exists_partialOrder_equiv.{u, v} P
  let ι : SimplicialMap (orderComplex P).toPreAbstractSimplicialComplex
      (orderComplex P').toPreAbstractSimplicialComplex :=
    ⟨e.symm, fun σ hσ ↦ mem_orderComplex_iff'.2 ⟨(mem_orderComplex_iff'.1 hσ).1.image _, by
      simp only [Finset.forall_mem_image]
      intro p hp q hq
      exact (le_or_le_of_mem_orderComplex hσ hp hq).elim (he' p q) fun h ↦ (he' q p h).symm⟩⟩
  let d : ULift.{u} Q →o Q := ⟨ULift.down, fun _ _ h ↦ h⟩
  let lift (h : P →o Q) : P' →o ULift.{u} Q := (h.comp ⟨e, he⟩).uliftRightMap
  have hlift (h : P →o Q) (p : P) : lift h (ι p) = ULift.up (h p) :=
    congrArg (fun q ↦ ULift.up (h q)) (e.apply_symm_apply p)
  have key (h : P →o Q) : (orderComplexMap h).realizationMap =
      (orderComplexMap d).realizationMap.comp
        ((orderComplexMap (lift h)).realizationMap.comp ι.realizationMap) := by
    rw [← SimplicialMap.realizationMap_comp, ← SimplicialMap.realizationMap_comp]
    refine congrArg _ (DFunLike.ext _ _ fun p ↦ ?_)
    have hd (q : ULift.{u} Q) : d q = q.down := rfl
    simp [hlift, hd]
  have naturality (k : P' →o ULift.{u} Q) :
      (orderComplexRealizationMap (ULift.{u} Q)).hom.comp k.toFunctor.classifyingSpaceMap.hom =
        (orderComplexMap k).realizationMap.comp
          (orderComplexRealizationHomeomorph P').toContinuousMap := by
    ext1 x
    rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, Homeomorph.coe_toContinuousMap,
      orderComplexRealizationHomeomorph_apply]
    exact orderComplexRealizationMap_naturality_apply k x
  have hle : lift f ≤ lift g := fun p ↦ hfg (e p)
  have H := (homotopicRel_classifyingSpaceMap_of_le hle).comp_continuousMap
    (orderComplexRealizationMap (ULift.{u} Q)).hom
  rw [naturality (lift f), naturality (lift g), ContinuousMap.homotopicRel_comp_homeomorph_iff] at H
  rw [key f, key g]
  refine (H.comp (.refl ι.realizationMap) ?_).comp_continuousMap _
  intro x hx p hp
  rw [TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap] at hp
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
  rw [hlift, hlift, hx q hq]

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
