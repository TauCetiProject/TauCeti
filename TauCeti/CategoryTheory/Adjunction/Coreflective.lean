/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Restrict
public import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Restricting adjunctions to coreflective subcategories

Let `iC : C' ⥤ C` and `iD : D' ⥤ D` be functors with right adjoints `rC` and `rD`, and let `iD` be
fully faithful. If a functor `L : C ⥤ D` restricts to `L' : C' ⥤ D'` and has a right adjoint `R`,
then `L'` has the right adjoint `iD ⋙ R ⋙ rC`, although `R` need not preserve the subcategories.

For two composable adjunctions the composite of the restricted right adjoints is the restriction of
the composite. The comparison is induced by the counit of `iD ⊣ rD`. It is invertible, although
this counit is not, and it is compatible with threefold composition.

This is how pushforward of lisse sheaves is defined: it is the coreflection of the pushforward of
solid sheaves, and it is right adjoint to the restricted pullback.

## Main definitions

* `CategoryTheory.Adjunction.restrictCoreflective`: for `L ⊣ R`, `iC ⊣ rC`, `iD` fully faithful and
  `iC ⋙ L ≅ L' ⋙ iD`, the adjunction `L' ⊣ iD ⋙ R ⋙ rC`.
* `CategoryTheory.Adjunction.restrictCoreflectiveCompIso`: under the same hypotheses for two
  composable adjunctions, and `iD ⊣ rD`, the isomorphism between the composite of the restricted
  right adjoints and the restriction of the composite right adjoint.

## Main results

* `CategoryTheory.Adjunction.restrictCoreflectiveCompIso_hom_app`: this isomorphism is induced by
  the counit of `iD ⊣ rD`.
* `CategoryTheory.Adjunction.restrictCoreflectiveCompIso_assoc`: under the hypotheses of
  `restrictCoreflectiveCompIso` for three composable adjunctions, the two isomorphisms from the
  threefold composite agree.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Section VII.6](https://arxiv.org/abs/2102.13459)
-/

public section

namespace CategoryTheory.Adjunction

open CategoryTheory.Functor

variable {C D E F C' D' E' F' : Type*} [Category* C] [Category* D] [Category* E] [Category* F]
  [Category* C'] [Category* D'] [Category* E'] [Category* F']
  {iC : C' ⥤ C} {iD : D' ⥤ D} {iE : E' ⥤ E} {iF : F' ⥤ F}
  {rC : C ⥤ C'} {rD : D ⥤ D'} {rE : E ⥤ E'}
  {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : D ⥤ E} {R₂ : E ⥤ D} {L₃ : E ⥤ F} {R₃ : F ⥤ E}
  {L₁' : C' ⥤ D'} {L₂' : D' ⥤ E'} {L₃' : E' ⥤ F'}

section Restrict

variable (adj : L₁ ⊣ R₁) (adjC : iC ⊣ rC) [iD.Full] [iD.Faithful] (e : iC ⋙ L₁ ≅ L₁' ⋙ iD)

/-- Let `L₁ ⊣ R₁` and `iC ⊣ rC`, let `iD` be fully faithful, and let `L₁` restrict to `L₁'` along
`iC` and `iD`. Then `L₁'` is left adjoint to `iD ⋙ R₁ ⋙ rC`. -/
noncomputable def restrictCoreflective : L₁' ⊣ iD ⋙ R₁ ⋙ rC :=
  (adjC.comp adj).restrictFullyFaithful (.id C') (.ofFullyFaithful iD) (leftUnitor _ ≪≫ e)
    (rightUnitor _).symm

/-- The unit of the restricted adjunction is the unit of `iC ⊣ rC`, followed by the unit of
`L₁ ⊣ R₁` and the comparison `e`. -/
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

variable (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adj₃ : L₃ ⊣ R₃)
  (adjC : iC ⊣ rC) (adjD : iD ⊣ rD) (adjE : iE ⊣ rE)
  (e₁ : iC ⋙ L₁ ≅ L₁' ⋙ iD) (e₂ : iD ⋙ L₂ ≅ L₂' ⋙ iE)

/-- If `L₁` and `L₂` restrict to `L₁'` and `L₂'` along `iC`, `iD` and `iE`, then `L₁ ⋙ L₂` restricts
to `L₁' ⋙ L₂'` along `iC` and `iE`. -/
def restrictComp : iC ⋙ L₁ ⋙ L₂ ≅ (L₁' ⋙ L₂') ⋙ iE :=
  (associator _ _ _).symm ≪≫ isoWhiskerRight e₁ L₂ ≪≫ associator _ _ _ ≪≫
    isoWhiskerLeft L₁' e₂ ≪≫ (associator _ _ _).symm

/-- The comparison for `L₁ ⋙ L₂` is the image under `L₂` of the one for `L₁`, followed by the one
for `L₂`. -/
@[simp]
theorem restrictComp_hom_app (X : C') :
    (restrictComp e₁ e₂).hom.app X = L₂.map (e₁.hom.app X) ≫ e₂.hom.app (L₁'.obj X) := by
  simp [restrictComp]

/-- The inverse comparison for `L₁ ⋙ L₂` is the inverse of the one for `L₂`, followed by the image
under `L₂` of the inverse of the one for `L₁`. -/
@[simp]
theorem restrictComp_inv_app (X : C') :
    (restrictComp e₁ e₂).inv.app X = e₂.inv.app (L₁'.obj X) ≫ L₂.map (e₁.inv.app X) := by
  simp [restrictComp]

variable [iD.Full] [iD.Faithful] [iE.Full] [iE.Faithful] [iF.Full] [iF.Faithful]

/-- The composite of the restrictions of two right adjoints `R₂` and `R₁` to coreflective
subcategories is the restriction of the composite `R₂ ⋙ R₁`. -/
noncomputable def restrictCoreflectiveCompIso :
    (iE ⋙ R₂ ⋙ rD) ⋙ iD ⋙ R₁ ⋙ rC ≅ iE ⋙ (R₂ ⋙ R₁) ⋙ rC :=
  ((adj₁.restrictCoreflective adjC e₁).comp (adj₂.restrictCoreflective adjD e₂)).rightAdjointUniq
    ((adj₁.comp adj₂).restrictCoreflective adjC (restrictComp e₁ e₂))

/-- The comparison for composites is induced by the counit of `iD ⊣ rD`. -/
@[simp]
theorem restrictCoreflectiveCompIso_hom_app (Z : E') :
    (restrictCoreflectiveCompIso adj₁ adj₂ adjC adjD e₁ e₂).hom.app Z =
      rC.map (R₁.map (adjD.counit.app (R₂.obj (iE.obj Z)))) := by
  have key : iD.map (L₁'.map (rC.map (R₁.map (adjD.counit.app (R₂.obj (iE.obj Z)))))) ≫
      e₁.inv.app _ ≫ L₁.map (adjC.counit.app _) ≫ adj₁.counit.app (R₂.obj (iE.obj Z)) =
        iD.map ((adj₁.restrictCoreflective adjC e₁).counit.app _) ≫
          adjD.counit.app (R₂.obj (iE.obj Z)) := by
    have h := e₁.inv.naturality (rC.map (R₁.map (adjD.counit.app (R₂.obj (iE.obj Z)))))
    simp only [Functor.comp_map, Functor.comp_obj, Functor.id_obj] at h ⊢
    rw [reassoc_of% h, ← L₁.map_comp_assoc, adjC.counit_naturality]
    simp
  have h₁ := e₂.inv.naturality (L₁'.map (rC.map (R₁.map (adjD.counit.app (R₂.obj (iE.obj Z))))))
  have h₂ := e₂.inv.naturality ((adj₁.restrictCoreflective adjC e₁).counit.app
    (rD.obj (R₂.obj (iE.obj Z))))
  simp only [Functor.comp_map, Functor.comp_obj] at h₁ h₂
  apply (((adj₁.comp adj₂).restrictCoreflective adjC
    (restrictComp e₁ e₂)).homEquiv _ _).symm.injective
  rw [homEquiv_counit, homEquiv_counit, restrictCoreflectiveCompIso,
    rightAdjointUniq_hom_app_counit]
  apply iE.map_injective
  simp only [comp_counit_app, Functor.map_comp, map_restrictCoreflective_counit_app adj₂,
    map_restrictCoreflective_counit_app (adj₁.comp adj₂), restrictComp_inv_app, Functor.comp_map,
    Functor.comp_obj, Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% h₂, cancel_epi]
  simpa only [Functor.map_comp, Category.assoc, Functor.id_obj, Functor.comp_obj] using
    congr(L₂.map $key ≫ adj₂.counit.app (iE.obj Z)).symm

variable (e₃ : iE ⋙ L₃ ≅ L₃' ⋙ iF)

/-- The comparisons for composites are compatible with threefold composition: composing the
restrictions of `R₃` and `R₂` first, or those of `R₂` and `R₁` first, gives the same map to the
restriction of `R₃ ⋙ R₂ ⋙ R₁`. -/
theorem restrictCoreflectiveCompIso_assoc (Z : F') :
    rC.map (R₁.map (iD.map ((restrictCoreflectiveCompIso adj₂ adj₃ adjD adjE e₂ e₃).hom.app Z))) ≫
        (restrictCoreflectiveCompIso adj₁ (adj₂.comp adj₃) adjC adjD e₁
          (restrictComp e₂ e₃)).hom.app Z =
      (restrictCoreflectiveCompIso adj₁ adj₂ adjC adjD e₁ e₂).hom.app
          (rE.obj (R₃.obj (iF.obj Z))) ≫
        (restrictCoreflectiveCompIso (adj₁.comp adj₂) adj₃ adjC adjE
          (restrictComp e₁ e₂) e₃).hom.app Z := by
  simp [← Functor.map_comp]

end Comp

end CategoryTheory.Adjunction
