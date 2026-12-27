/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Restrict
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.CatCommSq

/-!
# Restricting adjunctions to coreflective subcategories

Let `iC : C' ⥤ C` and `iD : D' ⥤ D` be functors with right adjoints `rC` and `rD`, and let `iD` be
fully faithful. If a functor `L : C ⥤ D` restricts to `L' : C' ⥤ D'` and has a right adjoint `R`,
then `L'` has the right adjoint `iD ⋙ R ⋙ rC`, although `R` need not preserve the subcategories.

The counit of `iD ⊣ rD` induces an isomorphism `rD ⋙ iD ⋙ R ⋙ rC ≅ R ⋙ rC`, although this counit
need not be invertible. Hence the composite of the restrictions of two right adjoints is the
restriction of their composite, and this comparison is compatible with threefold composition.

This is how pushforward of lisse sheaves is defined: it is the coreflection of the pushforward of
solid sheaves, and it is right adjoint to the restricted pullback.

## Main definitions

* `CategoryTheory.Adjunction.restrictCoreflective`: for `L ⊣ R`, `iC ⊣ rC`, `iD` fully faithful and
  `iC ⋙ L ≅ L' ⋙ iD`, the adjunction `L' ⊣ iD ⋙ R ⋙ rC`.
* `CategoryTheory.Adjunction.restrictCoreflectiveCounitIso`: under the same hypotheses and for
  `iD ⊣ rD`, the isomorphism `rD ⋙ iD ⋙ R ⋙ rC ≅ R ⋙ rC`.
* `CategoryTheory.Adjunction.restrictCoreflectiveCompIso`: its precomposition with a functor
  `G : B ⥤ D`. For `G = iE ⋙ R₂` it compares the composite of the restrictions of two right adjoints
  with the restriction of the composite.

## Main results

* `CategoryTheory.Adjunction.restrictCoreflectiveCounitIso_hom_app`: this isomorphism is induced by
  the counit of `iD ⊣ rD`. `map_counit_comp_restrictCoreflectiveCounitIso_inv_app` and
  `restrictCoreflectiveCounitIso_inv_app_comp_map_counit` characterize its inverse.
* `CategoryTheory.Adjunction.restrictCoreflectiveCompIso_assoc`: the comparisons are compatible with
  the composition of a further restricted right adjoint.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Section VII.6](https://arxiv.org/abs/2102.13459)
-/

public section

namespace CategoryTheory.Adjunction

open CategoryTheory.Functor

variable {B C D E C' D' E' : Type*} [Category* B] [Category* C] [Category* D] [Category* E]
  [Category* C'] [Category* D'] [Category* E']
  {iC : C' ⥤ C} {iD : D' ⥤ D} {iE : E' ⥤ E}
  {rC : C ⥤ C'} {rD : D ⥤ D'} {rE : E ⥤ E'}
  {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : D ⥤ E} {R₂ : E ⥤ D}
  {L₁' : C' ⥤ D'} {L₂' : D' ⥤ E'}

section Restrict

variable (adj : L₁ ⊣ R₁) (adjC : iC ⊣ rC) [iD.Full] [iD.Faithful] (e : iC ⋙ L₁ ≅ L₁' ⋙ iD)

/-- Let `L₁ ⊣ R₁` and `iC ⊣ rC`, let `iD` be fully faithful, and let `L₁` restrict to `L₁'` along
`iC` and `iD`. Then `L₁'` is left adjoint to `iD ⋙ R₁ ⋙ rC`. -/
noncomputable def restrictCoreflective : L₁' ⊣ iD ⋙ R₁ ⋙ rC :=
  (adjC.comp adj).restrictFullyFaithful (.id C') (.ofFullyFaithful iD) (leftUnitor _ ≪≫ e)
    (rightUnitor _).symm

/-- The unit of the restricted adjunction is the unit of `iC ⊣ rC`, followed by the unit of
`L₁ ⊣ R₁` and the comparison `e`. -/
@[simp]
theorem restrictCoreflective_unit_app (X : C') :
    (adj.restrictCoreflective adjC e).unit.app X =
      adjC.unit.app X ≫ rC.map (adj.unit.app (iC.obj X) ≫ R₁.map (e.hom.app X)) := by
  rw [← Functor.id_map ((adj.restrictCoreflective adjC e).unit.app X), restrictCoreflective,
    map_restrictFullyFaithful_unit_app]
  simp

/-- The image under `iD` of the counit of the restricted adjunction is the comparison `e`, followed
by the counits of `iC ⊣ rC` and `L₁ ⊣ R₁`. -/
@[simp]
theorem map_restrictCoreflective_counit_app (Y : D') :
    iD.map ((adj.restrictCoreflective adjC e).counit.app Y) =
      e.inv.app (rC.obj (R₁.obj (iD.obj Y))) ≫
        L₁.map (adjC.counit.app (R₁.obj (iD.obj Y))) ≫ adj.counit.app (iD.obj Y) := by
  simp [restrictCoreflective]

end Restrict

section Comp

variable (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adjC : iC ⊣ rC) (adjD : iD ⊣ rD) (adjE : iE ⊣ rE)
  [iD.Full] [iD.Faithful] (e₁ : iC ⋙ L₁ ≅ L₁' ⋙ iD) (e₂ : iD ⋙ L₂ ≅ L₂' ⋙ iE)

/-- If `L₁` restricts to `L₁'` along `iC` and `iD`, then `R₁ ⋙ rC` does not change when an object of
`D` is replaced by its coreflection: both sides are right adjoint to `iC ⋙ L₁ ≅ L₁' ⋙ iD`. -/
noncomputable def restrictCoreflectiveCounitIso : rD ⋙ iD ⋙ R₁ ⋙ rC ≅ R₁ ⋙ rC :=
  ((adj₁.restrictCoreflective adjC e₁).comp adjD).rightAdjointUniq
    ((adjC.comp adj₁).ofNatIsoLeft e₁)

/-- The comparison `rD ⋙ iD ⋙ R₁ ⋙ rC ≅ R₁ ⋙ rC` is induced by the counit of `iD ⊣ rD`. -/
@[simp]
theorem restrictCoreflectiveCounitIso_hom_app (Y : D) :
    (restrictCoreflectiveCounitIso adj₁ adjC adjD e₁).hom.app Y =
      rC.map (R₁.map (adjD.counit.app Y)) := by
  apply (((adjC.comp adj₁).ofNatIsoLeft e₁).homEquiv _ _).symm.injective
  rw [homEquiv_counit, homEquiv_counit, restrictCoreflectiveCounitIso,
    rightAdjointUniq_hom_app_counit]
  have h := e₁.inv.naturality (rC.map (R₁.map (adjD.counit.app Y)))
  simp only [Functor.comp_map, Functor.comp_obj, Functor.id_obj] at h
  have h' : L₁.map (iC.map (rC.map (R₁.map (adjD.counit.app Y)))) ≫
      L₁.map (adjC.counit.app (R₁.obj Y)) =
        L₁.map (adjC.counit.app (R₁.obj (iD.obj (rD.obj Y)))) ≫
          L₁.map (R₁.map (adjD.counit.app Y)) := by
    simpa only [Functor.map_comp, Functor.comp_map, Functor.id_map, Functor.comp_obj,
      Functor.id_obj] using
      congr(L₁.map $(adjC.counit.naturality (R₁.map (adjD.counit.app Y))))
  simp [reassoc_of% h, reassoc_of% h']

/-- The map induced by the counit of `iD ⊣ rD`, followed by the inverse comparison, is the
identity. -/
@[reassoc (attr := simp)]
theorem map_counit_comp_restrictCoreflectiveCounitIso_inv_app (Y : D) :
    rC.map (R₁.map (adjD.counit.app Y)) ≫
      (restrictCoreflectiveCounitIso adj₁ adjC adjD e₁).inv.app Y = 𝟙 _ := by
  rw [← restrictCoreflectiveCounitIso_hom_app adj₁ adjC adjD e₁]
  exact Iso.hom_inv_id_app _ Y

/-- The inverse comparison, followed by the map induced by the counit of `iD ⊣ rD`, is the
identity. -/
@[reassoc (attr := simp)]
theorem restrictCoreflectiveCounitIso_inv_app_comp_map_counit (Y : D) :
    (restrictCoreflectiveCounitIso adj₁ adjC adjD e₁).inv.app Y ≫
      rC.map (R₁.map (adjD.counit.app Y)) = 𝟙 _ := by
  rw [← restrictCoreflectiveCounitIso_hom_app adj₁ adjC adjD e₁]
  exact Iso.inv_hom_id_app _ Y

/-- For a functor `G : B ⥤ D`, the composite of `G ⋙ rD` with the restriction of `R₁` is
`G ⋙ R₁ ⋙ rC`. For `G = iE ⋙ R₂` this says that the composite of the restrictions of two right
adjoints `R₂` and `R₁` to coreflective subcategories is the restriction of `R₂ ⋙ R₁`. -/
noncomputable def restrictCoreflectiveCompIso (G : B ⥤ D) :
    (G ⋙ rD) ⋙ iD ⋙ R₁ ⋙ rC ≅ G ⋙ R₁ ⋙ rC :=
  associator _ _ _ ≪≫ isoWhiskerLeft G (restrictCoreflectiveCounitIso adj₁ adjC adjD e₁)

/-- The comparison for composites is induced by the counit of `iD ⊣ rD`. -/
@[simp]
theorem restrictCoreflectiveCompIso_hom_app (G : B ⥤ D) (X : B) :
    (restrictCoreflectiveCompIso adj₁ adjC adjD e₁ G).hom.app X =
      rC.map (R₁.map (adjD.counit.app (G.obj X))) := by
  simp [restrictCoreflectiveCompIso]

/-- The inverse comparison for composites is the inverse of `restrictCoreflectiveCounitIso` at the
values of `G`. -/
@[simp]
theorem restrictCoreflectiveCompIso_inv_app (G : B ⥤ D) (X : B) :
    (restrictCoreflectiveCompIso adj₁ adjC adjD e₁ G).inv.app X =
      (restrictCoreflectiveCounitIso adj₁ adjC adjD e₁).inv.app (G.obj X) := by
  simp [restrictCoreflectiveCompIso]

/-- The comparisons for composites are compatible with threefold composition: for `G : B ⥤ E`,
composing `G ⋙ rE` first with the restriction of `R₂` and then with that of `R₁`, or with the
restriction of `R₂ ⋙ R₁`, gives the same map to `G ⋙ R₂ ⋙ R₁ ⋙ rC`. For `G = iF ⋙ R₃` this is the
compatibility for three restricted right adjoints. -/
theorem restrictCoreflectiveCompIso_assoc [iE.Full] [iE.Faithful] (G : B ⥤ E) (X : B) :
    rC.map (R₁.map (iD.map ((restrictCoreflectiveCompIso adj₂ adjD adjE e₂ G).hom.app X))) ≫
        (restrictCoreflectiveCompIso adj₁ adjC adjD e₁ (G ⋙ R₂)).hom.app X =
      (restrictCoreflectiveCompIso adj₁ adjC adjD e₁ ((G ⋙ rE) ⋙ iE ⋙ R₂)).hom.app X ≫
        (restrictCoreflectiveCompIso (adj₁.comp adj₂) adjC adjE
          (CatCommSq.vComp' ⟨e₁⟩ ⟨e₂⟩).iso G).hom.app X := by
  simp [← Functor.map_comp]

end Comp

end CategoryTheory.Adjunction
