/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.DiagramCore.Sections

/-!
# Postcomposition of diagrams

The map `SSet.diagramCore.mapTarget` postcomposes the diagrams on each simplex.
Theorem `SSet.diagramCore.sectionsEquiv_mapTarget` identifies the resulting diagram on
`K` with the postcomposition of the original diagram. The same conclusion holds for
families of sections when both targets are quasicategories.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Proposition 2.14.
-/

public section

open CategoryTheory Opposite Simplicial MonoidalClosed

universe u

namespace SSet.diagramCore

variable {K A Q U V : SSet.{u}}

/-- Postcompose the diagrams on every simplex with a map of simplicial sets. -/
@[expose]
def mapTarget (q : Q ⟶ U) : diagramCore Q ⟶ diagramCore U :=
  Functor.whiskerLeft stdSimplex.op
    (Functor.whiskerRight (internalHom.flip.map q) SSet.coreFunctor)

lemma mapTarget_app (q : Q ⟶ U) (n : SimplexCategoryᵒᵖ) :
    (mapTarget q).app n = core.map ((ihom (stdSimplex.obj n.unop)).map q) := rfl

@[simp]
lemma mapTarget_id (Q : SSet.{u}) : mapTarget (𝟙 Q) = 𝟙 (diagramCore Q) := by
  simp [mapTarget, diagramCore]

@[reassoc, simp]
lemma mapTarget_comp (q : Q ⟶ U) (r : U ⟶ V) :
    mapTarget (q ≫ r) = mapTarget q ≫ mapTarget r := by
  simp [mapTarget, diagramCore]

/-- Postcomposition of a section gives the postcomposition of its associated diagram. -/
lemma sectionsEquiv_mapTarget (q : Q ⟶ U)
    (s : (Functor.const K.Elements).obj Δ[0] ⟶ Functor.Elements.π K ⋙ diagramCore Q) :
    sectionsEquiv K U (s ≫ Functor.whiskerLeft (Functor.Elements.π K) (mapTarget q)) =
      sectionsEquiv K Q s ≫ q := by
  refine hom_ext_uliftYoneda fun n p ↦ ?_
  change stdSimplex.obj n ⟶ K at p
  obtain ⟨x, rfl⟩ := yonedaEquiv.symm.surjective p
  let y := K.elementsMk (op n) x
  change yonedaEquiv.symm y.val ≫ sectionsEquiv K U _ =
    yonedaEquiv.symm y.val ≫ sectionsEquiv K Q s ≫ q
  rw [yonedaEquiv_symm_comp_sectionsEquiv _ y, ← Category.assoc,
    yonedaEquiv_symm_comp_sectionsEquiv s y]
  let D : SSet.{u} := stdSimplex.obj n
  let a : Δ[0] ⟶ ((ihom D).obj Q).core := s.app y
  change ihomObj₀Equiv D U (yonedaEquiv
    ((a ≫ core.map ((ihom D).map q)) ≫ ((ihom D).obj U).core.ι)) = _
  rw [Category.assoc, core.map_ι, ← Category.assoc, yonedaEquiv_comp,
    ihomObj₀Equiv_ihom_map_app]
  rfl

/-- For a family of sections, postcomposition acts by the induced map of cores. -/
lemma sectionsCoreEquiv_mapTarget [Q.Quasicategory] [U.Quasicategory] (q : Q ⟶ U)
    (s : (Functor.const K.Elements).obj A ⟶ Functor.Elements.π K ⋙ diagramCore Q) :
    sectionsCoreEquiv K U A (s ≫ Functor.whiskerLeft (Functor.Elements.π K) (mapTarget q)) =
      sectionsCoreEquiv K Q A s ≫ core.map ((ihom K).map q) := by
  obtain ⟨v, rfl⟩ := (sectionsCoreEquiv K Q A).symm.surjective s
  rw [Equiv.apply_symm_apply, ← Equiv.eq_symm_apply]
  refine NatTrans.ext (funext fun x ↦ ?_)
  rw [NatTrans.comp_app, Functor.whiskerLeft_app, sectionsCoreEquiv_symm_app,
    sectionsCoreEquiv_symm_app, mapTarget_app]
  change (v ≫ core.map ((pre (yonedaEquiv.symm x.val)).app Q)) ≫
    core.map ((ihom (stdSimplex.obj x.obj.unop)).map q) = _
  rw [Category.assoc, Category.assoc, ← core.map_comp, ← core.map_comp,
    NatTrans.naturality]

end SSet.diagramCore
