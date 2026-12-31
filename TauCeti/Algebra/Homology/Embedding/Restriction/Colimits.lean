/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.Restriction
public import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-!
# Restriction of homological complexes preserves colimits

Colimits of homological complexes are computed degreewise, and the restriction of a complex along
an embedding of complex shapes `e : c.Embedding c'` keeps its terms, the term at `i` being the
term at `e.f i`. So restricting a colimit cocone along `e` gives a colimit cocone of the
restricted diagram, as soon as evaluation at each index in the image of `e` preserves the colimit
(for instance when `C` has colimits of the shape of the diagram).

When `C` has a zero object, the restricted diagram is the composite of the diagram with Mathlib's
`ComplexShape.Embedding.restrictionFunctor`, and this says that this functor preserves the
colimit. The restriction itself does not need a zero object, and neither do the statements here.

## Main definitions

* `HomologicalComplex.restrictionDiagram`: the diagram of the restrictions of the terms of a
  diagram of complexes.
* `HomologicalComplex.restrictionCocone`: the restriction of a cocone.
* `HomologicalComplex.isColimitRestrictionCocone`: the restriction of a colimit cocone is a
  colimit cocone.
-/

public section

open CategoryTheory Limits

namespace HomologicalComplex

variable {C ι ι' J : Type*} [Category* C] [Category* J] [HasZeroMorphisms C] {c : ComplexShape ι}
  {c' : ComplexShape ι'} (e : c.Embedding c') [e.IsRelIff]

/-- The diagram of the restrictions along `e` of the terms of a diagram `F` of complexes. When
`C` has a zero object, it is `F ⋙ e.restrictionFunctor C`. -/
@[expose, simps]
def restrictionDiagram (F : J ⥤ HomologicalComplex C c') : J ⥤ HomologicalComplex C c where
  obj j := (F.obj j).restriction e
  map φ := restrictionMap (F.map φ) e
  map_id j := by rw [F.map_id, restrictionMap_id]
  map_comp φ ψ := by rw [F.map_comp, restrictionMap_comp]

/-- The restriction along `e` of a cocone over a diagram of complexes. -/
@[expose, simps]
def restrictionCocone {F : J ⥤ HomologicalComplex C c'} (s : Cocone F) :
    Cocone (restrictionDiagram e F) where
  pt := s.pt.restriction e
  ι :=
    { app j := restrictionMap (s.ι.app j) e
      naturality _ j' φ :=
        (restrictionMap_comp (φ := F.map φ) (φ' := s.ι.app j') (e := e)).symm.trans
          ((congrArg (restrictionMap · e) (s.w φ)).trans (Category.comp_id _).symm) }

/-- The restriction along `e` of a colimit cocone of complexes is a colimit cocone, provided
evaluation at each index `e.f i` preserves the colimit: in degree `i` both are the colimit cocone
of the terms in degree `e.f i`. -/
noncomputable def isColimitRestrictionCocone {F : J ⥤ HomologicalComplex C c'} {s : Cocone F}
    (hs : IsColimit s) [∀ i, PreservesColimit F (eval C c' (e.f i))] :
    IsColimit (restrictionCocone e s) :=
  -- in degree `i`, the two diagrams and cocones agree up to identity morphisms
  isColimitOfEval _ _ fun i ↦
    (IsColimit.equivOfNatIsoOfIso (G := restrictionDiagram e F ⋙ eval C c i)
      (NatIso.ofComponents fun _ ↦ Iso.refl _) _ ((eval C c i).mapCocone (restrictionCocone e s))
      (Cocone.ext (Iso.refl _) fun _ ↦ (Category.comp_id _).trans (Category.id_comp _)))
      (isColimitOfPreserves (eval C c' (e.f i)) hs)

/-- Restriction preserves colimits of any shape for which evaluation at the retained
degrees preserves colimits. -/
instance [∀ i, PreservesColimitsOfShape J (eval C c' (e.f i))] :
    PreservesColimitsOfShape J (e.restrictionFunctor C) :=
  ⟨fun {_} ↦ ⟨fun hs ↦ ⟨isColimitRestrictionCocone e hs⟩⟩⟩

end HomologicalComplex
