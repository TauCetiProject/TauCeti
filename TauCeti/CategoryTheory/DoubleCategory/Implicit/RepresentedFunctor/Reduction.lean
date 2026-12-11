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
along the double functor in both directions, preserving full specified units and counits; in
the inverse direction, the target generator adjunction is any adjunction heterogeneously equal to
the mapped source adjunction (transported along the equalities identifying the two reduced
arrows). Applying the construction to the transposed functor gives the vertical statement.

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
private theorem repPseudofunctor_naturality_map {a b : D₁.HorizontalBicategory} (p : a ⟶ b) :
    HEq ((R₁.repPseudofunctor.comp hF.generatorPseudofunctor.toPseudofunctor).toPrelaxFunctor.map p)
      ((F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.comp
        R₂.repPseudofunctor).toPrelaxFunctor.map p) := by
  refine (congr_arg_heq
    (fun K : PrelaxFunctor D₁.HorizontalBicategory R₂.GeneratorBicategory ↦ K.map p)
    (Pseudofunctor.comp_toPrelaxFunctor R₁.repPseudofunctor
      hF.generatorPseudofunctor.toPseudofunctor)).trans ?_
  refine HEq.trans ?_ (congr_arg_heq
    (fun K : PrelaxFunctor D₁.HorizontalBicategory R₂.GeneratorBicategory ↦ K.map p)
    (Pseudofunctor.comp_toPrelaxFunctor
      F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor
      R₂.repPseudofunctor)).symm
  refine (congr_arg_heq
    (fun K : PrelaxFunctorStruct D₁.HorizontalBicategory R₂.GeneratorBicategory ↦ K.map p)
    (PrelaxFunctor.comp_toPrelaxFunctorStruct _ _)).trans ?_
  refine HEq.trans ?_ (congr_arg_heq
    (fun K : PrelaxFunctorStruct D₁.HorizontalBicategory R₂.GeneratorBicategory ↦ K.map p)
    (PrelaxFunctor.comp_toPrelaxFunctorStruct _ _)).symm
  refine (congr_arg_heq
    (fun K : Prefunctor D₁.HorizontalBicategory R₂.GeneratorBicategory ↦ K.map p)
    (PrelaxFunctorStruct.comp_toPrefunctor _ _)).trans ?_
  refine HEq.trans ?_ (congr_arg_heq
    (fun K : Prefunctor D₁.HorizontalBicategory R₂.GeneratorBicategory ↦ K.map p)
    (PrelaxFunctorStruct.comp_toPrefunctor _ _)).symm
  rw [Prefunctor.comp_map, Prefunctor.comp_map]
  have hp : F.toStrictDoubleFunctor.mapHorizontalBicategory.map p = ⟨F.hMap p.edge⟩ :=
    HorizontalGlobular.ext (F.toStrictDoubleFunctor.mapHorizontalBicategory_map_edge p)
  rw [← R₁.repPseudofunctor.mapFunctor_obj, R₁.repPseudofunctor_mapFunctor,
    ← hF.generatorPseudofunctor.mapFunctor_obj, hF.generatorPseudofunctor_mapFunctor,
    hp, ← R₂.repPseudofunctor.mapFunctor_obj, R₂.repPseudofunctor_mapFunctor]
  exact heq_of_eq (hF.map_rep p.edge)

include hF in
private theorem repPseudofunctor_naturality_map₂ {a b : D₁.HorizontalBicategory}
    {p q : a ⟶ b} (α : p ⟶ q) :
    HEq ((R₁.repPseudofunctor.comp hF.generatorPseudofunctor.toPseudofunctor).toPrelaxFunctor.map₂
        α)
      ((F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.comp
        R₂.repPseudofunctor).toPrelaxFunctor.map₂ α) := by
  refine (congr_arg_heq
    (fun K : PrelaxFunctor D₁.HorizontalBicategory R₂.GeneratorBicategory ↦ K.map₂ α)
    (Pseudofunctor.comp_toPrelaxFunctor R₁.repPseudofunctor
      hF.generatorPseudofunctor.toPseudofunctor)).trans ?_
  refine HEq.trans ?_ (congr_arg_heq
    (fun K : PrelaxFunctor D₁.HorizontalBicategory R₂.GeneratorBicategory ↦ K.map₂ α)
    (Pseudofunctor.comp_toPrelaxFunctor
      F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor
      R₂.repPseudofunctor)).symm
  refine (congr_arg_heq
    (fun K : PrelaxFunctorStruct D₁.HorizontalBicategory R₂.GeneratorBicategory ↦ K.map₂ α)
    (PrelaxFunctor.comp_toPrelaxFunctorStruct _ _)).trans ?_
  refine HEq.trans ?_ (congr_arg_heq
    (fun K : PrelaxFunctorStruct D₁.HorizontalBicategory R₂.GeneratorBicategory ↦ K.map₂ α)
    (PrelaxFunctor.comp_toPrelaxFunctorStruct _ _)).symm
  rw [PrelaxFunctorStruct.comp_map₂, PrelaxFunctorStruct.comp_map₂]
  have hL₁ : R₁.repPseudofunctor.map₂ α = (R₁.repFunctor a.obj b.obj).map α :=
    InducedCategory.hom_ext
      ((R₁.repPseudofunctor_map₂_hom α).trans
        (StrictDoubleCategory.HorizontalRepresentation.repFunctor_map_hom R₁ α).symm)
  have hL : hF.generatorPseudofunctor.map₂ (R₁.repPseudofunctor.map₂ α) =
      (F.horizontalGeneratorFunctor a.obj b.obj).map ((R₁.repFunctor a.obj b.obj).map α) :=
    (hF.generatorPseudofunctor_map₂ (R₁.repPseudofunctor.map₂ α)).trans
      (congrArg (F.horizontalGeneratorFunctor a.obj b.obj).map hL₁)
  have hR₁ : F.toStrictDoubleFunctor.mapHorizontalBicategory.map₂ α =
      (F.toStrictDoubleFunctor.horizontalGlobularFunctor a.obj b.obj).map α :=
    HorizontalGlobular.hom_ext
      ((F.toStrictDoubleFunctor.mapHorizontalBicategory_map₂_cell α).trans
        (F.toStrictDoubleFunctor.horizontalGlobularFunctor_map_cell α).symm)
  have hR : R₂.repPseudofunctor.map₂
        (F.toStrictDoubleFunctor.mapHorizontalBicategory.map₂ α) =
      (R₂.repFunctor (F.obj a.obj) (F.obj b.obj)).map
        ((F.toStrictDoubleFunctor.horizontalGlobularFunctor a.obj b.obj).map α) :=
    InducedCategory.hom_ext
      ((R₂.repPseudofunctor_map₂_hom _).trans
        ((congrArg (fun β ↦ _ ≫ β ≫ _) hR₁).trans
          (StrictDoubleCategory.HorizontalRepresentation.repFunctor_map_hom R₂ _).symm))
  refine (heq_of_eq hL).trans (HEq.trans ?_ (heq_of_eq hR).symm)
  have h := (hF.repFunctorComparison a.obj b.obj).hom.naturality α
  simp only [Functor.comp_map, repFunctorComparison_hom_app] at h
  exact (comp_eqToHom_heq _ _).symm.trans ((heq_of_eq h).trans (eqToHom_comp_heq _ _))

include hF in
private theorem repPseudofunctor_naturality_pre :
    (R₁.repPseudofunctor.comp hF.generatorPseudofunctor.toPseudofunctor).toPrelaxFunctor =
      (F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.comp
        R₂.repPseudofunctor).toPrelaxFunctor :=
  PrelaxFunctor.hext (fun _ ↦ rfl) hF.repPseudofunctor_naturality_map
    hF.repPseudofunctor_naturality_map₂

include hF in
private theorem repPseudofunctor_naturality_mapId_inv (a : D₁.HorizontalBicategory) :
    HEq ((R₁.repPseudofunctor.comp hF.generatorPseudofunctor.toPseudofunctor).toLax.mapId a)
      ((F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor.comp
        R₂.repPseudofunctor).toLax.mapId a) := by
  refine (congr_arg_heq (fun K : D₁.HorizontalBicategory ⥤ᴸ R₂.GeneratorBicategory ↦ K.mapId a)
    (Pseudofunctor.comp_toLax R₁.repPseudofunctor
      hF.generatorPseudofunctor.toPseudofunctor)).trans ?_
  refine HEq.trans ?_
    (congr_arg_heq (fun K : D₁.HorizontalBicategory ⥤ᴸ R₂.GeneratorBicategory ↦ K.mapId a)
      (Pseudofunctor.comp_toLax F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor
        R₂.repPseudofunctor)).symm
  rw [LaxFunctor.comp_mapId, LaxFunctor.comp_mapId]
  simp only [Pseudofunctor.toLax_mapId, Pseudofunctor.toLax_toPrelaxFunctor,
    StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso, eqToIso.inv,
    R₁.repPseudofunctor_mapId, R₂.repPseudofunctor_mapId, Iso.refl_inv,
    PrelaxFunctor.map₂_eqToHom]
  refine (eqToHom_comp_heq _ _).trans (HEq.trans ?_ (comp_eqToHom_heq _ _).symm)
  refine (heq_of_eq (hF.generatorPseudofunctor.map₂_id
    (𝟙 (⟨a.obj⟩ : R₁.GeneratorBicategory)))).trans ?_
  exact congr_arg_heq (fun f : (⟨F.obj a.obj⟩ : R₂.GeneratorBicategory) ⟶ ⟨F.obj a.obj⟩ ↦ 𝟙 f)
    (hF.generatorPseudofunctor.map_id ⟨a.obj⟩)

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
  refine (congr_arg_heq
    (fun K : D₁.HorizontalBicategory ⥤ᴸ R₂.GeneratorBicategory ↦ K.mapComp p q)
    (Pseudofunctor.comp_toLax R₁.repPseudofunctor
      hF.generatorPseudofunctor.toPseudofunctor)).trans ?_
  refine HEq.trans ?_
    (congr_arg_heq (fun K : D₁.HorizontalBicategory ⥤ᴸ R₂.GeneratorBicategory ↦ K.mapComp p q)
      (Pseudofunctor.comp_toLax F.toStrictDoubleFunctor.mapHorizontalBicategory.toPseudofunctor
        R₂.repPseudofunctor)).symm
  rw [LaxFunctor.comp_mapComp, LaxFunctor.comp_mapComp]
  simp only [Pseudofunctor.toLax_mapComp, Pseudofunctor.toLax_toPrelaxFunctor,
    StrictPseudofunctor.mapComp_eq_eqToIso, eqToIso.inv, PrelaxFunctor.map₂_eqToHom]
  refine (eqToHom_comp_heq _ _).trans (HEq.trans ?_ (comp_eqToHom_heq _ _).symm)
  have hp : F.toStrictDoubleFunctor.mapHorizontalBicategory.map p = ⟨F.hMap p.edge⟩ :=
    HorizontalGlobular.ext (F.toStrictDoubleFunctor.mapHorizontalBicategory_map_edge p)
  have hq : F.toStrictDoubleFunctor.mapHorizontalBicategory.map q = ⟨F.hMap q.edge⟩ :=
    HorizontalGlobular.ext (F.toStrictDoubleFunctor.mapHorizontalBicategory_map_edge q)
  have heq :
      HEq (hF.generatorPseudofunctor.map₂ (R₁.repPseudofunctor.mapComp p q).inv)
        (R₂.repPseudofunctor.mapComp
          (F.toStrictDoubleFunctor.mapHorizontalBicategory.map p)
          (F.toStrictDoubleFunctor.mapHorizontalBicategory.map q)).inv := by
    rw [R₁.repPseudofunctor_mapComp, R₂.repPseudofunctor_mapComp, hp, hq]
    apply horizontalGenerator_hom_heq_of_cell_heq
      (a := ⟨F.obj a.obj⟩) (b := ⟨F.obj c.obj⟩)
      ((hF.map_mul (R₁.rep p.edge) (R₁.rep q.edge)).trans
        (congrArg₂ R₂.mul (hF.map_rep p.edge) (hF.map_rep q.edge)))
      ((hF.map_rep (p ≫ q).edge).trans (congrArg R₂.rep (F.hMap_comp p.edge q.edge)))
    refine (heq_of_eq (hF.generatorPseudofunctor_map₂_cell _)).trans ?_
    exact (Cell.cast_heq ..).trans (hF.map_repCompIso_inv_heq p.edge q.edge)
  exact heq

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
  exact Pseudofunctor.mapAdjunction_mapAdjunction_heq_of_comp_eq
    hF.repPseudofunctor_naturality adj

include hF in
/-- Lifting a generator adjunction back to arbitrary paths commutes with mapping along a
representation-preserving double functor, including the full specified unit and counit; the
target lift uses any generator adjunction heterogeneously equal to the mapped source adjunction
(transported along the equalities identifying the two reduced arrows). -/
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
  dsimp only [StrictPseudofunctor.mapAdjunction] at hadj ⊢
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
