/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.MappingSpace
public import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall
public import TauCeti.AlgebraicTopology.SimplicialSet.SmallModelEquivalence

/-!
# Local smallness descends along essentially surjective left adjoints

Adjunction gives small mapping spaces out of the image of the left adjoint.
Precomposition by an equivalence then gives small mapping spaces out of all objects.
-/

public section

open CategoryTheory SSet Simplicial TauCeti

universe w u

namespace SSet.rightMappingSpace

/-- Precomposition by an equivalence induces a weak homotopy equivalence of
right mapping spaces. -/
theorem isWeakHomotopyEquivalence_precomp {C : SSet.{u}} [C.Quasicategory]
    {x y : C _⦋0⦌} (z : C _⦋0⦌) {e : Edge x y} (he : e.IsEquivalence) :
    IsWeakHomotopyEquivalence (precomp z e) := by
  let i := he.invStruct
  apply (isWeakHomotopyEquivalence_iff_exists_homotopy_inverse _).2
  refine ⟨precomp z i.inv, ?_, ?_⟩
  · obtain ⟨h⟩ := homotopy_precomp_comp z i.invHomId
    exact h.nonempty_trans (homotopy_precomp_id z y).some
  · obtain ⟨h⟩ := homotopy_precomp_comp z i.homInvId
    exact h.nonempty_trans (homotopy_precomp_id z x).some

end SSet.rightMappingSpace

namespace CategoryTheory.Bicategory.Adjunction

variable {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} (adj : Bicategory.Adjunction F G)

include adj

/-- An adjunction transfers the existence of small space models between the two
corresponding right mapping spaces. -/
theorem hasSmallSpaceModel_iff (c : C.obj _⦋0⦌) (d : D.obj _⦋0⦌) :
    HasSmallSpaceModel.{w} (D.obj.rightMappingSpace (F.hom.app _ c) d : SSet.{u}) ↔
      HasSmallSpaceModel.{w} (C.obj.rightMappingSpace c (G.hom.app _ d) : SSet.{u}) := by
  obtain ⟨_, h⟩ := adj.exists_homotopy_unit
  obtain ⟨η, -, hη⟩ := h c
  have := adj.isWeakHomotopyEquivalence_map_comp_precomp c d η hη
  exact hasSmallSpaceModel_iff_of_isWeakHomotopyEquivalence
    (rightMappingSpace.map (F.hom.app _ c) d G.hom ≫ rightMappingSpace.precomp _ η)

/-- The target of an essentially surjective left adjoint out of a locally small
quasicategory is locally small in the same universe. -/
theorem isLocallySmall_of_essSurj [SSet.IsLocallySmall.{w} C.obj]
    [(SSet.mapHomotopyCategory F.hom).EssSurj] : SSet.IsLocallySmall.{w} D.obj where
  hasSmallSpaceModel x y := by
    obtain ⟨c, e, he⟩ := (essSurj_mapHomotopyCategory_iff F.hom).1 inferInstance x
    have := rightMappingSpace.isWeakHomotopyEquivalence_precomp y he
    exact HasSmallSpaceModel.of_isWeakHomotopyEquivalence (rightMappingSpace.precomp y e)
      ((adj.hasSmallSpaceModel_iff c y).2 (IsLocallySmall.hasSmallSpaceModel _ _))

end CategoryTheory.Bicategory.Adjunction
