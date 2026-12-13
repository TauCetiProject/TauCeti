/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.UnderDiagram
public import TauCeti.AlgebraicTopology.Quasicategory.Slice

/-!
# Invariance of slices and coslices under categorical equivalence

Postcomposition with a categorical equivalence induces a categorical equivalence
on the slices and coslices of any fixed diagram. The proof uses the evaluations
from the quasicategory of equivalences, which are trivial fibrations.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 1.2.9.3 and §2.4.5.
-/

public section

universe u

open CategoryTheory MorphismProperty Simplicial MonoidalCategory MonoidalClosed
  CartesianMonoidalCategory

namespace SSet

open QCat

variable {K : SSet.{u}}

namespace slice

/-- Slices are covariant in the ambient quasicategory under a fixed diagram. -/
@[expose, simps! obj_obj map_hom]
noncomputable def underDiagramFunctor (K : SSet.{u}) : UnderDiagram K ⥤ QCat.{u} where
  obj p := ⟨slice p.hom, by
    have : Quasicategory ((ObjectProperty.ι Quasicategory).obj p.right) := p.right.property
    exact quasicategory _⟩
  map {p q} f := ObjectProperty.homMk
    (map (𝟙 K) f.right.hom (by rw [Category.id_comp]; exact StructuredArrow.w f))
  map_id p := by
    ext1
    exact map_id _
  map_comp f g := by
    ext1
    dsimp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom]
    symm
    rw [map_comp]
    simp

/-- Postcomposition with a trivial fibration induces a trivial fibration of slices,
for arbitrary simplicial sets and any fixed diagram shape. -/
lemma rlp_postcomp {X Y : SSet.{u}} (p : K ⟶ X) (f : X ⟶ Y)
    (hf : (monomorphisms SSet.{u}).rlp f) {q : K ⟶ Y} (h : 𝟙 K ≫ p ≫ f = q) :
    (monomorphisms SSet.{u}).rlp
      (map (𝟙 K) f h : slice p ⟶ slice q) := by
  rw [Category.id_comp] at h
  subst q
  intro A B i hi
  have : Mono i := hi
  exact (forall_hasLiftingProperty_map_id_iff i f).mpr
    (hf _ (monomorphisms.infer_property _)) p

/-- Postcomposition by a categorical equivalence of quasicategories induces
a categorical equivalence on slices over every fixed diagram (HTT Proposition 1.2.9.3). -/
theorem isCategoricalEquivalence_postcomp {X Y : QCat.{u}} (p : K ⟶ X.obj) (f : X ⟶ Y)
    (hf : IsCategoricalEquivalence f) :
    IsCategoricalEquivalence
      (X := ⟨slice p, by have := X.property; infer_instance⟩)
      (Y := ⟨slice (p ≫ f.hom), by have := Y.property; infer_instance⟩)
      (ObjectProperty.homMk (map (𝟙 K) f.hom (Category.id_comp _))) := by
  let a : UnderDiagram K := StructuredArrow.mk (Y := X) p
  refine UnderDiagram.isCategoricalEquivalence_map_of_isCategoricalEquivalence a
    (underDiagramFunctor K) ?_
    (StructuredArrow.homMk' a f) hf
  intro u v g hg
  apply IsCategoricalEquivalence.of_rlp_monomorphisms
  rw [underDiagramFunctor_map_hom]
  exact rlp_postcomp _ _ hg _

end slice

namespace coslice

/-- Coslices are covariant in the ambient quasicategory under a fixed diagram. -/
@[expose, simps! obj_obj map_hom]
noncomputable def underDiagramFunctor (K : SSet.{u}) : UnderDiagram K ⥤ QCat.{u} where
  obj p := ⟨coslice p.hom, by
    have : Quasicategory ((ObjectProperty.ι Quasicategory).obj p.right) := p.right.property
    exact quasicategory _⟩
  map {p q} f := ObjectProperty.homMk
    (map (𝟙 K) f.right.hom (by rw [Category.id_comp]; exact StructuredArrow.w f))
  map_id p := by
    ext1
    exact map_id _
  map_comp f g := by
    ext1
    dsimp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom]
    symm
    rw [map_comp]
    simp

/-- Postcomposition with a trivial fibration induces a trivial fibration of coslices,
for arbitrary simplicial sets and any fixed diagram shape. -/
lemma rlp_postcomp {X Y : SSet.{u}} (p : K ⟶ X) (f : X ⟶ Y)
    (hf : (monomorphisms SSet.{u}).rlp f) {q : K ⟶ Y} (h : 𝟙 K ≫ p ≫ f = q) :
    (monomorphisms SSet.{u}).rlp
      (map (𝟙 K) f h : coslice p ⟶ coslice q) := by
  rw [Category.id_comp] at h
  subst q
  intro A B i hi
  have : Mono i := hi
  exact (forall_hasLiftingProperty_map_id_iff i f).mpr
    (hf _ (monomorphisms.infer_property _)) p

/-- Postcomposition by a categorical equivalence of quasicategories induces
a categorical equivalence on coslices over every fixed diagram (HTT Proposition 1.2.9.3). -/
theorem isCategoricalEquivalence_postcomp {X Y : QCat.{u}} (p : K ⟶ X.obj) (f : X ⟶ Y)
    (hf : IsCategoricalEquivalence f) :
    IsCategoricalEquivalence
      (X := ⟨coslice p, by have := X.property; infer_instance⟩)
      (Y := ⟨coslice (p ≫ f.hom), by have := Y.property; infer_instance⟩)
      (ObjectProperty.homMk (map (𝟙 K) f.hom (Category.id_comp _))) := by
  let a : UnderDiagram K := StructuredArrow.mk (Y := X) p
  refine UnderDiagram.isCategoricalEquivalence_map_of_isCategoricalEquivalence a
    (underDiagramFunctor K) ?_
    (StructuredArrow.homMk' a f) hf
  intro u v g hg
  apply IsCategoricalEquivalence.of_rlp_monomorphisms
  rw [underDiagramFunctor_map_hom]
  exact rlp_postcomp _ _ hg _

end coslice

end SSet
