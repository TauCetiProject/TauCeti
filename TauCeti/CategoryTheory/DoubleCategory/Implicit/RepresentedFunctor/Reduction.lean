/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Implicit.RepresentedFunctor.Bicategory
public import TauCeti.CategoryTheory.DoubleCategory.Representation.Path.Pseudofunctor
public import TauCeti.CategoryTheory.DoubleCategory.Representation.Path.Adjunction
import TauCeti.CategoryTheory.DoubleCategory.Implicit.RepresentedFunctor.Comparison
import TauCeti.CategoryTheory.DoubleCategory.Implicit.RepresentedFunctor.Concatenation
import TauCeti.CategoryTheory.Bicategory.Functor.Pseudofunctor
import TauCeti.CategoryTheory.Bicategory.Functor.Lax
import TauCeti.CategoryTheory.Bicategory.Adjunction.FullyFaithful

/-!
# Naturality of recursive path reduction

For a representation-preserving implicit double functor, recursive path reduction
(`repPseudofunctor`) commutes with the induced strict 2-functors on globular paths and
represented generators as an equality of complete pseudofunctors, including identity and
composition constraints. Neither generator bicategory is assumed strict, and only a
horizontal representation is required.

Consequently, arbitrary-path adjunction transfer (`repAdjunctionEquiv`) commutes with mapping
along the double functor in both directions, preserving full specified units and counits.
Applying the construction to the transposed functor gives the vertical statement.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Definitions 3.1–3.3, Proposition 2.7, and Remark 3.5.
-/

public section

universe s₁ s₂ u₁ u₂ u₃ h₁ h₂ v₁ v₂ v₃ w₃

namespace TauCeti

open CategoryTheory StrictDoubleCategory DoubleCategoryStruct
open scoped Bicategory

namespace ImplicitDoubleFunctor.PreservesHorizontalRepresentation

variable {O₁ : Type u₁} {H₁ : Quiver.{h₁} O₁} {V₁ : Quiver.{v₁} O₁}
  {O₂ : Type u₂} {H₂ : Quiver.{h₂} O₂} {V₂ : Quiver.{v₂} O₂}
  {D₁ : ImplicitDoubleCategory.{s₁} O₁ H₁ V₁}
  {D₂ : ImplicitDoubleCategory.{s₂} O₂ H₂ V₂}
  {F : ImplicitDoubleFunctor D₁ D₂}
  {R₁ : D₁.HorizontalRepresentation} {R₂ : D₂.HorizontalRepresentation}
  (hF : F.PreservesHorizontalRepresentation R₁ R₂)

include hF in
private theorem repPseudofunctor_naturality_pre :
    (R₁.repPseudofunctor.comp hF.generatorPseudofunctor.toPseudofunctor).toPrelaxFunctor =
      (F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.comp
        R₂.repPseudofunctor).toPrelaxFunctor := by
  apply PrelaxFunctor.hext
  · intro a
    rfl
  · intro a b p
    exact heq_of_eq (hF.map_rep p.edge)
  · intro a b p q α
    have h := (hF.repFunctorComparison a.obj b.obj).hom.naturality α
    simp only [Functor.comp_map, repFunctorComparison_hom_app] at h
    exact (comp_eqToHom_heq _ _).symm.trans ((heq_of_eq h).trans (eqToHom_comp_heq _ _))

include hF in
private theorem repPseudofunctor_naturality_mapId_inv (a : D₁.HorizontalBicategory) :
    HEq ((R₁.repPseudofunctor.comp hF.generatorPseudofunctor.toPseudofunctor).toLax.mapId a)
      ((F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.comp
        R₂.repPseudofunctor).toLax.mapId a) := by
  have hL :
      (R₁.repPseudofunctor.comp hF.generatorPseudofunctor.toPseudofunctor).toLax.mapId a =
        eqToHom (hF.generatorPseudofunctor.map_id (R₁.repPseudofunctor.obj a)).symm := by
    rw [Pseudofunctor.toLax_mapId, Pseudofunctor.comp_mapId]
    have hinv :
        (hF.generatorPseudofunctor.toPseudofunctor.map₂Iso (R₁.repPseudofunctor.mapId a) ≪≫
          hF.generatorPseudofunctor.toPseudofunctor.mapId (R₁.repPseudofunctor.obj a)).inv =
        eqToHom (hF.generatorPseudofunctor.map_id (R₁.repPseudofunctor.obj a)).symm := by
      rw [Iso.trans_inv, PrelaxFunctor.map₂Iso_inv,
        StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso, eqToIso.inv]
      exact (congrArg (_ ≫ ·) (hF.generatorPseudofunctor.map₂_id _)).trans (Category.comp_id _)
    exact hinv
  have hR :
      (F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.comp
        R₂.repPseudofunctor).toLax.mapId a =
        eqToHom (congrArg R₂.repPseudofunctor.map
          (F.toStrictDoubleFunctor.mapHorizontalBicategory.map_id a)).symm := by
    rw [Pseudofunctor.toLax_mapId, Pseudofunctor.comp_mapId]
    have hinv :
        (R₂.repPseudofunctor.map₂Iso
            (F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.mapId a) ≪≫
          R₂.repPseudofunctor.mapId
            (F.toStrictDoubleFunctor.mapHorizontalBicategory.obj a)).inv =
        eqToHom (congrArg R₂.repPseudofunctor.map
          (F.toStrictDoubleFunctor.mapHorizontalBicategory.map_id a)).symm := by
      rw [Iso.trans_inv, R₂.repPseudofunctor_mapId, StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso,
        PrelaxFunctor.map₂Iso_eqToIso, eqToIso.inv, Iso.refl_inv]
      exact Category.id_comp _
    exact hinv
  rw [hL, hR]
  exact (eqToHom_heq_id_dom _ _ _).trans (eqToHom_heq_id_dom _ _ _).symm

private theorem horizontalGenerator_hom_heq_of_cell_heq {a b : R₂.GeneratorBicategory}
    {f₁ f₂ g₁ g₂ : a ⟶ b} (hf : f₁ = f₂) (hg : g₁ = g₂)
    {α : f₁ ⟶ g₁} {β : f₂ ⟶ g₂} (hcell : α.hom.cell ≍ β.hom.cell) :
    HEq α β := by
  subst hf hg
  exact heq_of_eq (InducedCategory.hom_ext (HorizontalGlobular.hom_ext (eq_of_heq hcell)))

include hF in
private theorem repPseudofunctor_naturality_mapComp_inv {a b c : D₁.HorizontalBicategory}
    (p : a ⟶ b) (q : b ⟶ c) :
    HEq ((R₁.repPseudofunctor.comp hF.generatorPseudofunctor.toPseudofunctor).toLax.mapComp p q)
      ((F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.comp
        R₂.repPseudofunctor).toLax.mapComp p q) := by
  have hL :
      (R₁.repPseudofunctor.comp hF.generatorPseudofunctor.toPseudofunctor).toLax.mapComp p q =
        eqToHom (hF.generatorPseudofunctor.map_comp
            (R₁.repPseudofunctor.map p) (R₁.repPseudofunctor.map q)).symm ≫
          hF.generatorPseudofunctor.map₂ (R₁.repPseudofunctor.mapComp p q).inv := by
    rw [Pseudofunctor.toLax_mapComp, Pseudofunctor.comp_mapComp]
    have hinv :
        (hF.generatorPseudofunctor.toPseudofunctor.map₂Iso (R₁.repPseudofunctor.mapComp p q) ≪≫
          hF.generatorPseudofunctor.toPseudofunctor.mapComp
            (R₁.repPseudofunctor.map p) (R₁.repPseudofunctor.map q)).inv =
        eqToHom (hF.generatorPseudofunctor.map_comp
            (R₁.repPseudofunctor.map p) (R₁.repPseudofunctor.map q)).symm ≫
          hF.generatorPseudofunctor.map₂ (R₁.repPseudofunctor.mapComp p q).inv := by
      simp only [Iso.trans_inv, PrelaxFunctor.map₂Iso_inv,
        StrictPseudofunctor.mapComp_eq_eqToIso, eqToIso.inv]
    exact hinv
  have hR :
      (F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.comp
        R₂.repPseudofunctor).toLax.mapComp p q =
        (R₂.repPseudofunctor.mapComp
            (F.toStrictDoubleFunctor.mapHorizontalBicategory.map p)
            (F.toStrictDoubleFunctor.mapHorizontalBicategory.map q)).inv ≫
          eqToHom (congrArg R₂.repPseudofunctor.map
            (F.toStrictDoubleFunctor.mapHorizontalBicategory.map_comp p q)).symm := by
    rw [Pseudofunctor.toLax_mapComp, Pseudofunctor.comp_mapComp]
    have hinv :
        (R₂.repPseudofunctor.map₂Iso
            (F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.mapComp p q) ≪≫
          R₂.repPseudofunctor.mapComp
            (F.toStrictDoubleFunctor.mapHorizontalBicategory.map p)
            (F.toStrictDoubleFunctor.mapHorizontalBicategory.map q)).inv =
        (R₂.repPseudofunctor.mapComp
            (F.toStrictDoubleFunctor.mapHorizontalBicategory.map p)
            (F.toStrictDoubleFunctor.mapHorizontalBicategory.map q)).inv ≫
          eqToHom (congrArg R₂.repPseudofunctor.map
            (F.toStrictDoubleFunctor.mapHorizontalBicategory.map_comp p q)).symm := by
      simp only [Iso.trans_inv, StrictPseudofunctor.mapComp_eq_eqToIso,
        PrelaxFunctor.map₂Iso_eqToIso, eqToIso.inv]
    exact hinv
  rw [hL, hR]
  refine (eqToHom_comp_heq _ _).trans (HEq.trans ?_ (comp_eqToHom_heq _ _).symm)
  apply horizontalGenerator_hom_heq_of_cell_heq
    (a := ⟨F.obj a.obj⟩) (b := ⟨F.obj c.obj⟩)
    ((hF.map_mul (R₁.rep p.edge) (R₁.rep q.edge)).trans
      (congrArg₂ R₂.mul (hF.map_rep p.edge) (hF.map_rep q.edge)))
    ((hF.map_rep (p ≫ q).edge).trans (congrArg R₂.rep (F.hMap_comp p.edge q.edge)))
  refine (heq_of_eq
    (hF.generatorPseudofunctor_map₂_cell (R₁.repPseudofunctor.mapComp p q).inv)).trans ?_
  exact (Cell.cast_heq ..).trans (hF.map_repCompIso_inv_heq p.edge q.edge)

include hF in
/-- Recursive path reduction commutes with a representation-preserving implicit double functor
as an equality of complete pseudofunctors, including identity and composition constraints. -/
theorem repPseudofunctor_naturality :
    R₁.repPseudofunctor.comp hF.generatorPseudofunctor.toPseudofunctor =
      F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.comp
        R₂.repPseudofunctor :=
  Pseudofunctor.ext_toLax (LaxFunctor.hext hF.repPseudofunctor_naturality_pre
    hF.repPseudofunctor_naturality_mapId_inv hF.repPseudofunctor_naturality_mapComp_inv)

include hF in
/-- Post-composing recursive path reduction with a pseudofunctor factoring through
`hF.generatorPseudofunctor` commutes with mapping along the double functor, as an equality of
complete pseudofunctors. -/
theorem repPseudofunctor_comp_of_comp_eq
    {C : Type u₃} [Bicategory.{w₃, v₃} C]
    {E₁ : R₁.GeneratorBicategory ⥤ᵖ C} {E₂ : R₂.GeneratorBicategory ⥤ᵖ C}
    (h : hF.generatorPseudofunctor.toPseudofunctor.comp E₂ = E₁) :
    R₁.repPseudofunctor.comp E₁ =
      F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.comp
        (R₂.repPseudofunctor.comp E₂) := by
  rw [← h, ← Pseudofunctor.comp_assoc, hF.repPseudofunctor_naturality, Pseudofunctor.comp_assoc]

include hF in
/-- Reducing an adjunction between arbitrary paths commutes with mapping along a
representation-preserving double functor, including the full specified unit and counit. -/
theorem mapAdjunction_repAdjunctionEquiv_heq
    {a b : D₁.HorizontalBicategory} {p : a ⟶ b} {q : b ⟶ a} (adj : p ⊣ q) :
    HEq (hF.generatorPseudofunctor.mapAdjunction (R₁.repAdjunctionEquiv adj))
      (R₂.repAdjunctionEquiv
        (F.toStrictDoubleFunctor.mapHorizontalBicategory.mapAdjunction adj)) := by
  rw [R₁.repAdjunctionEquiv_apply, R₂.repAdjunctionEquiv_apply]
  dsimp only [StrictPseudofunctor.mapAdjunction]
  rw [← Pseudofunctor.comp_mapAdjunction, ← Pseudofunctor.comp_mapAdjunction]
  exact congr_arg_heq
    (fun K : Pseudofunctor D₁.HorizontalBicategory R₂.GeneratorBicategory ↦ K.mapAdjunction adj)
    hF.repPseudofunctor_naturality

include hF in
/-- Lifting a generator adjunction back to arbitrary paths commutes with mapping along a
representation-preserving double functor, including the full specified unit and counit. -/
theorem mapAdjunction_repAdjunctionEquiv_symm
    {a b : D₁.HorizontalBicategory} {p : a ⟶ b} {q : b ⟶ a}
    (adj₁ : R₁.repPseudofunctor.map p ⊣ R₁.repPseudofunctor.map q)
    (adj₂ : R₂.repPseudofunctor.map
        (F.toStrictDoubleFunctor.mapHorizontalBicategory.map p) ⊣
      R₂.repPseudofunctor.map
        (F.toStrictDoubleFunctor.mapHorizontalBicategory.map q))
    (hadj : HEq (hF.generatorPseudofunctor.mapAdjunction adj₁) adj₂) :
    F.toStrictDoubleFunctor.mapHorizontalBicategory.mapAdjunction
        (R₁.repAdjunctionEquiv.symm adj₁) =
      R₂.repAdjunctionEquiv.symm adj₂ := by
  rw [R₁.repAdjunctionEquiv_symm_apply, R₂.repAdjunctionEquiv_symm_apply]
  exact Pseudofunctor.mapAdjunction_liftAdjunction_of_comp_eq
    R₁.repPseudofunctor R₂.repPseudofunctor
    F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor
    hF.generatorPseudofunctor.toPseudofunctor
    (fun x y ↦ Functor.FullyFaithful.ofFullyFaithful (R₁.repPseudofunctor.mapFunctor x y))
    (fun x y ↦ Functor.FullyFaithful.ofFullyFaithful (R₂.repPseudofunctor.mapFunctor x y))
    hF.repPseudofunctor_naturality adj₁ adj₂ hadj

end ImplicitDoubleFunctor.PreservesHorizontalRepresentation

namespace RepresentedImplicitDoubleFunctor

variable {O₁ : Type u₁} {H₁ : Quiver.{h₁} O₁} {V₁ : Quiver.{v₁} O₁}
  {O₂ : Type u₂} {H₂ : Quiver.{h₂} O₂} {V₂ : Quiver.{v₂} O₂}
  {D₁ : ImplicitDoubleCategory.{s₁} O₁ H₁ V₁}
  {D₂ : ImplicitDoubleCategory.{s₂} O₂ H₂ V₂}
  {R₁ : D₁.Representation} {R₂ : D₂.Representation}

/-- Horizontal recursive path reduction commutes with a represented implicit double functor
as an equality of complete pseudofunctors. -/
theorem horizontal_repPseudofunctor_naturality (F : RepresentedImplicitDoubleFunctor R₁ R₂) :
    R₁.horizontal.repPseudofunctor.comp F.horizontalGeneratorPseudofunctor.toPseudofunctor =
      F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.comp
        R₂.horizontal.repPseudofunctor :=
  F.horizontal.repPseudofunctor_naturality

/-- Vertical recursive path reduction commutes with a represented implicit double functor
as an equality of complete pseudofunctors. -/
theorem vertical_repPseudofunctor_naturality (F : RepresentedImplicitDoubleFunctor R₁ R₂) :
    R₁.vertical.repPseudofunctor.comp F.verticalGeneratorPseudofunctor.toPseudofunctor =
      F.toStrictDoubleFunctor.transpose.mapHorizontalBicategory.toPseudofunctor.comp
        R₂.vertical.repPseudofunctor :=
  F.vertical.repPseudofunctor_naturality

end RepresentedImplicitDoubleFunctor

end TauCeti
