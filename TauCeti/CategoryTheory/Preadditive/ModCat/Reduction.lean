/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Limits
public import TauCeti.CategoryTheory.Preadditive.AdditiveFunctor.Restriction
public import TauCeti.CategoryTheory.Preadditive.ModCat.IdealAction.Basic

/-!
# Reduction of modules modulo a morphism ideal

Restriction along `C ⥤ C ⧸ I` identifies modules over the quotient with modules on which
the two-sided ideal `I` acts by zero. Its left adjoint reduces each module `F` modulo the
submodule `I · F`. For the Jacobson radical, this is the reduction used in Simson's
*On pure global dimension of locally finitely presented Grothendieck categories*,
Fund. Math. 96 (1977), §1, p. 93 and proof of Theorem 5.4, (7) ⇒ (8), applied to the opposite
category.
-/

public section

open CategoryTheory Category Functor Limits Opposite

universe w v u

namespace TauCeti.MorphismIdeal

variable {C : Type u} [Category.{v} C] [Preadditive C] (I : MorphismIdeal C)

/-- Regard a module over `C ⧸ I` as a module over `C`. -/
noncomputable abbrev restrictModCat : ModCat.{w} I.Quotient ⥤ ModCat.{w} C :=
  I.quotientFunctor.op.additiveWhiskeringLeft AddCommGrpCat.{w}

/-- Restriction of modules along the quotient functor is fully faithful. -/
noncomputable def fullyFaithfulRestrictModCat : I.restrictModCat.{w}.FullyFaithful := by
  let E := AddCommGrpCat.{w}
  have h : ((Functor.whiskeringLeft Cᵒᵖ I.Quotientᵒᵖ E).obj
      I.quotientFunctor.op).FullyFaithful := by
    rw [← I.quotientFunctor_comp_opQuotientFunctor, Functor.whiskeringLeft_obj_comp]
    exact (Functor.FullyFaithful.ofFullyFaithful _).comp
      (Functor.FullyFaithful.ofFullyFaithful
        ((Functor.whiskeringLeft Cᵒᵖ I.op.Quotient E).obj I.op.quotientFunctor))
  exact Functor.FullyFaithful.ofCompFaithful (G := (additiveFunctor Cᵒᵖ E).ι)
    ((additiveFunctor I.Quotientᵒᵖ E).fullyFaithfulι.comp h)

/-- Restriction is full on modules over the quotient. -/
noncomputable instance : I.restrictModCat.{w}.Full :=
  I.fullyFaithfulRestrictModCat.full

instance : I.restrictModCat.{w}.Faithful :=
  I.fullyFaithfulRestrictModCat.faithful

/-- A two-sided ideal acts by zero on every module restricted from the quotient. -/
@[simp]
theorem smul_restrictModCat_obj (G : ModCat.{w} I.Quotient) :
    I.toLeftMorphismIdeal.smul (I.restrictModCat.obj G) = ⊥ := by
  rw [LeftMorphismIdeal.smul_eq_bot_iff]
  intro X Y f hf
  rw [Functor.additiveWhiskeringLeft_obj_obj, Functor.comp_map, Functor.op_map,
    I.quotientFunctor_map_eq_zero_iff.2 (by simpa using hf), op_zero, Functor.map_zero]

private theorem op_le_kerIdeal_of_smul_eq_bot {F : ModCat.{w} C}
    (hF : I.toLeftMorphismIdeal.smul F = ⊥) : I.op ≤ F.obj.kerIdeal := by
  intro Y X f hf
  rw [Functor.mem_kerIdeal_hom]
  exact (I.toLeftMorphismIdeal.smul_eq_bot_iff F).1 hF f (by simpa using hf)

private noncomputable def descendModCat (F : ModCat.{w} C)
    (hF : I.toLeftMorphismIdeal.smul F = ⊥) : ModCat.{w} I.Quotient :=
  let G := I.op.lift F.obj (I.op_le_kerIdeal_of_smul_eq_bot hF)
  ⟨I.opQuotientEquivalence.inverse ⋙ G, (additiveFunctor_iff _).2 inferInstance⟩

private noncomputable def restrictDescendModCatIso (F : ModCat.{w} C)
    (hF : I.toLeftMorphismIdeal.smul F = ⊥) :
    I.restrictModCat.obj (I.descendModCat F hF) ≅ F := by
  let e := I.opQuotientEquivalence
  let G := I.op.lift F.obj (I.op_le_kerIdeal_of_smul_eq_bot hF)
  apply (additiveFunctor Cᵒᵖ AddCommGrpCat.{w}).fullyFaithfulι.preimageIso
  have he : I.op.quotientFunctor ⋙ e.functor = I.quotientFunctor.op := by
    rw [opQuotientEquivalence_functor, quotientFunctor_comp_opQuotientFunctor]
  exact (eqToIso (congrArg (fun K ↦ K ⋙ (e.inverse ⋙ G)) he.symm)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    isoWhiskerLeft I.op.quotientFunctor ((Functor.associator _ _ _).symm ≪≫
      isoWhiskerRight e.unitIso.symm G ≪≫ Functor.leftUnitor G) ≪≫
    Quotient.lift.isLift I.op.rel F.obj _

/-- A module comes from the quotient category exactly when the ideal acts by zero. -/
theorem mem_essImage_restrictModCat_iff (F : ModCat.{w} C) :
    I.restrictModCat.essImage F ↔ I.toLeftMorphismIdeal.smul F = ⊥ := by
  refine ⟨?_, fun hF ↦ ⟨I.descendModCat F hF, ⟨I.restrictDescendModCatIso F hF⟩⟩⟩
  rintro ⟨G, ⟨e⟩⟩
  rw [← I.toLeftMorphismIdeal.range_smul_eq e.hom, I.smul_restrictModCat_obj]
  have h : (⊥ : ModCat.Submodule (I.restrictModCat.obj G)).ι = 0 :=
    (ModCat.Submodule.range_eq_bot_iff _).1 (ModCat.Submodule.range_ι _)
  simp [h]

private theorem smul_cokernel (F : ModCat.{w} C) :
    I.toLeftMorphismIdeal.smul (cokernel (I.toLeftMorphismIdeal.smul F).ι) = ⊥ := by
  rw [← I.toLeftMorphismIdeal.range_smul_eq (cokernel.π _), cokernel.condition]
  simp

private noncomputable def reductionObj (F : ModCat.{w} C) : ModCat.{w} I.Quotient :=
  I.descendModCat (cokernel (I.toLeftMorphismIdeal.smul F).ι) (I.smul_cokernel F)

private noncomputable def restrictReductionObjIso (F : ModCat.{w} C) :
    I.restrictModCat.obj (I.reductionObj F) ≅ cokernel (I.toLeftMorphismIdeal.smul F).ι :=
  I.restrictDescendModCatIso _ (I.smul_cokernel F)

private theorem comp_restrictModCat_eq_zero (F : ModCat.{w} C) {G : ModCat.{w} I.Quotient}
    (f : F ⟶ I.restrictModCat.obj G) : (I.toLeftMorphismIdeal.smul F).ι ≫ f = 0 := by
  have h := I.toLeftMorphismIdeal.range_smul_le f
  rw [I.smul_restrictModCat_obj] at h
  exact (ModCat.Submodule.range_eq_bot_iff _).1 (le_bot_iff.mp h)

private noncomputable def reductionHomEquiv (F : ModCat.{w} C) (G : ModCat.{w} I.Quotient) :
    (I.reductionObj F ⟶ G) ≃ (F ⟶ I.restrictModCat.obj G) where
  toFun f := cokernel.π _ ≫ (I.restrictReductionObjIso F).inv ≫ I.restrictModCat.map f
  invFun f := I.fullyFaithfulRestrictModCat.preimage
    ((I.restrictReductionObjIso F).hom ≫ cokernel.desc _ f (I.comp_restrictModCat_eq_zero F f))
  left_inv f := by
    apply I.restrictModCat.map_injective
    rw [Functor.FullyFaithful.map_preimage, ← cancel_epi (I.restrictReductionObjIso F).inv,
      ← cancel_epi (cokernel.π (I.toLeftMorphismIdeal.smul F).ι)]
    simp
  right_inv f := by simp

private theorem reductionHomEquiv_naturality (F : ModCat.{w} C)
    {G H : ModCat.{w} I.Quotient} (g : G ⟶ H) (f : I.reductionObj F ⟶ G) :
    I.reductionHomEquiv F H (f ≫ g) =
      I.reductionHomEquiv F G f ≫ I.restrictModCat.map g := by
  simp only [reductionHomEquiv, Equiv.coe_fn_mk, Functor.map_comp, Category.assoc]

/-- Reduction modulo `I` sends `F` to `F ⧸ (I · F)`, as a module over the quotient category. -/
noncomputable def reduction : ModCat.{w} C ⥤ ModCat.{w} I.Quotient :=
  Adjunction.leftAdjointOfEquiv I.reductionHomEquiv
    (fun F _ _ g f ↦ I.reductionHomEquiv_naturality F g f)

/-- Reduction modulo a two-sided ideal is left adjoint to restriction. -/
noncomputable def reductionRestrictAdjunction : I.reduction.{w} ⊣ I.restrictModCat.{w} :=
  Adjunction.adjunctionOfEquivLeft I.reductionHomEquiv
    (fun F _ _ g f ↦ I.reductionHomEquiv_naturality F g f)

instance : I.reduction.{w}.IsLeftAdjoint := I.reductionRestrictAdjunction.isLeftAdjoint

/-- After restriction, the reduction of `F` is the cokernel of the inclusion `I · F ⟶ F`. -/
noncomputable def restrictReductionIsoCokernel (F : ModCat.{w} C) :
    I.restrictModCat.obj (I.reduction.obj F) ≅ cokernel (I.toLeftMorphismIdeal.smul F).ι :=
  I.restrictReductionObjIso F

/-- The adjunction unit is the quotient projection after identifying the restricted reduction
with the cokernel of the ideal action. -/
@[reassoc (attr := simp)]
theorem unit_app_comp_restrictReductionIsoCokernel_hom (F : ModCat.{w} C) :
    I.reductionRestrictAdjunction.unit.app F ≫ (I.restrictReductionIsoCokernel F).hom =
      cokernel.π (I.toLeftMorphismIdeal.smul F).ι := by
  rw [← Adjunction.homEquiv_id]
  -- Reduction is packaged with the functor and hom equivalence from the same adjunction.
  change I.reductionHomEquiv F _ (𝟙 _) ≫ (I.restrictReductionObjIso F).hom = _
  simp [reductionHomEquiv]

/-- The reduction unit is an epimorphism. -/
instance (F : ModCat.{w} C) : Epi (I.reductionRestrictAdjunction.unit.app F) := by
  have h : I.reductionRestrictAdjunction.unit.app F =
      cokernel.π _ ≫ (I.restrictReductionIsoCokernel F).inv := by
    rw [← cancel_mono (I.restrictReductionIsoCokernel F).hom]
    simp
  rw [h]
  infer_instance

end TauCeti.MorphismIdeal
