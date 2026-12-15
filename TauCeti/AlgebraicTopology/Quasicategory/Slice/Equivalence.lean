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

open CategoryTheory MorphismProperty

namespace SSet

open QCat

variable {K : SSet.{u}}

namespace slice

/-- Slices are covariant in the ambient quasicategory under a fixed diagram. -/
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

/-- The underlying simplicial set of the slice of a diagram is its join slice. -/
@[simp]
lemma underDiagramFunctor_obj_obj (K : SSet.{u}) (p : UnderDiagram K) :
    ((underDiagramFunctor K).obj p).obj = slice p.hom := by
  rfl

/-- After identifying the endpoints, a morphism of diagrams acts on slices by
postcomposition with its underlying map. -/
@[simp]
lemma underDiagramFunctor_map_hom (K : SSet.{u}) {p q : UnderDiagram K} (f : p ⟶ q) :
    ((underDiagramFunctor K).map f).hom =
      eqToHom (underDiagramFunctor_obj_obj K p) ≫
        map (𝟙 K) f.right.hom (by rw [Category.id_comp]; exact StructuredArrow.w f) ≫
          eqToHom (underDiagramFunctor_obj_obj K q).symm := by
  -- The endpoint identifications hold by definition, so both transports are identities.
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Postcomposition by a categorical equivalence of quasicategories induces
a categorical equivalence on slices over every fixed diagram (HTT Proposition 1.2.9.3). -/
theorem isCategoricalEquivalence_postcomp {X Y : QCat.{u}} (p : K ⟶ X.obj) (f : X ⟶ Y)
    (hf : IsCategoricalEquivalence f) :
    IsCategoricalEquivalence
      (X := ⟨slice p, by have := X.property; infer_instance⟩)
      (Y := ⟨slice (p ≫ f.hom), by have := Y.property; infer_instance⟩)
      (ObjectProperty.homMk (map (𝟙 K) f.hom (Category.id_comp _))) := by
  let a : UnderDiagram K := StructuredArrow.mk (Y := X) p
  -- StructuredArrow.mk stores p as its arrow and the inclusion sends f to f.hom.
  -- Thus mapping homMk' gives the displayed postcomposition map by definition,
  -- with the two commuting-triangle proofs identified by proof irrelevance.
  refine UnderDiagram.isCategoricalEquivalence_map_of_preserves_trivialFibrations a
    (underDiagramFunctor K) ?_
    (StructuredArrow.homMk' a f) hf
  intro u v g hg
  rw [underDiagramFunctor_map_hom, cancel_left_of_respectsIso (monomorphisms SSet.{u}).rlp,
    cancel_right_of_respectsIso (monomorphisms SSet.{u}).rlp]
  exact rlp_postcomp _ _ hg _

end slice

namespace coslice

/-- Coslices are covariant in the ambient quasicategory under a fixed diagram. -/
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

/-- The underlying simplicial set of the coslice of a diagram is its join coslice. -/
@[simp]
lemma underDiagramFunctor_obj_obj (K : SSet.{u}) (p : UnderDiagram K) :
    ((underDiagramFunctor K).obj p).obj = coslice p.hom := by
  rfl

/-- After identifying the endpoints, a morphism of diagrams acts on coslices by
postcomposition with its underlying map. -/
@[simp]
lemma underDiagramFunctor_map_hom (K : SSet.{u}) {p q : UnderDiagram K} (f : p ⟶ q) :
    ((underDiagramFunctor K).map f).hom =
      eqToHom (underDiagramFunctor_obj_obj K p) ≫
        map (𝟙 K) f.right.hom (by rw [Category.id_comp]; exact StructuredArrow.w f) ≫
          eqToHom (underDiagramFunctor_obj_obj K q).symm := by
  -- The endpoint identifications hold by definition, so both transports are identities.
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Postcomposition by a categorical equivalence of quasicategories induces
a categorical equivalence on coslices over every fixed diagram (HTT Proposition 1.2.9.3). -/
theorem isCategoricalEquivalence_postcomp {X Y : QCat.{u}} (p : K ⟶ X.obj) (f : X ⟶ Y)
    (hf : IsCategoricalEquivalence f) :
    IsCategoricalEquivalence
      (X := ⟨coslice p, by have := X.property; infer_instance⟩)
      (Y := ⟨coslice (p ≫ f.hom), by have := Y.property; infer_instance⟩)
      (ObjectProperty.homMk (map (𝟙 K) f.hom (Category.id_comp _))) := by
  let a : UnderDiagram K := StructuredArrow.mk (Y := X) p
  -- StructuredArrow.mk stores p as its arrow and the inclusion sends f to f.hom.
  -- Thus mapping homMk' gives the displayed postcomposition map by definition,
  -- with the two commuting-triangle proofs identified by proof irrelevance.
  refine UnderDiagram.isCategoricalEquivalence_map_of_preserves_trivialFibrations a
    (underDiagramFunctor K) ?_
    (StructuredArrow.homMk' a f) hf
  intro u v g hg
  rw [underDiagramFunctor_map_hom, cancel_left_of_respectsIso (monomorphisms SSet.{u}).rlp,
    cancel_right_of_respectsIso (monomorphisms SSet.{u}).rlp]
  exact rlp_postcomp _ _ hg _

end coslice

end SSet
