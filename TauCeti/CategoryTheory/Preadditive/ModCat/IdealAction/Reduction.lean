/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.AdditiveFunctor.Restriction
public import TauCeti.CategoryTheory.Preadditive.ModCat.IdealAction.Basic

import Mathlib.CategoryTheory.Adjunction.Additive
import TauCeti.CategoryTheory.Subobject.Limits

/-!
# Reduction of modules modulo a morphism ideal

Restriction along `C ⥤ C ⧸ I` identifies modules over the quotient with modules on which
the two-sided ideal `I` acts by zero, and identifies the submodules of a module over the quotient
with those of its restriction. Its left adjoint reduces each module `F` modulo the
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

/-- Restriction along the quotient functor gives a bijection on module homomorphisms. -/
noncomputable def fullyFaithfulRestrictModCat : I.restrictModCat.{w}.FullyFaithful := by
  -- Mathlib's `Quotient.full_whiskeringLeft_functor` and `Quotient.faithful_whiskeringLeft_functor`
  -- give full faithfulness for the opposite ideal's quotient.
  let E := AddCommGrpCat.{w}
  have h : ((Functor.whiskeringLeft Cᵒᵖ I.Quotientᵒᵖ E).obj
      I.quotientFunctor.op).FullyFaithful := by
    rw [← I.quotientFunctor_comp_opQuotientFunctor, Functor.whiskeringLeft_obj_comp]
    exact (Functor.FullyFaithful.ofFullyFaithful _).comp
      (Functor.FullyFaithful.ofFullyFaithful
        ((Functor.whiskeringLeft Cᵒᵖ I.op.Quotient E).obj I.op.quotientFunctor))
  exact I.quotientFunctor.op.fullyFaithfulAdditiveWhiskeringLeft h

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
  have h : I.quotientFunctor.map f.unop = 0 :=
    I.quotientFunctor_map_eq_zero_iff.2 (by simpa using hf)
  rw [restrictModCat, additiveWhiskeringLeft_obj_obj, Functor.comp_map, Functor.op_map]
  simp [h]

/-- Restriction along `C ⥤ C ⧸ I` identifies the submodules of a module `G` over `C ⧸ I` with
those of its restriction to `C`. The quotient functor is the identity on objects and full, so a
family of subgroups of the values of `G` is stable under the morphisms of `C` exactly when it is
stable under those of `C ⧸ I`. -/
noncomputable def submoduleRestrictModCatOrderIso (G : ModCat.{w} I.Quotient) :
    ModCat.Submodule (I.restrictModCat.obj G) ≃o ModCat.Submodule G where
  -- By definition (`additiveWhiskeringLeft_obj_obj`), `I.restrictModCat.obj G` is
  -- `I.quotientFunctor.op ⋙ G.obj`, so its value at `X` is `G.obj.obj (op ⟨X.unop⟩)` and its map
  -- on `f` is `G.obj.map (I.quotientFunctor.map f.unop).op`. Both `map_mem` fields use this
  -- definitional unfolding, and objects of `I.Quotient` are a one-field structure wrapper
  -- around those of `C`, which makes `left_inv` and `right_inv` hold by `rfl`.
  toFun S :=
    { carrier Y := S.carrier (Opposite.op Y.unop.as)
      map_mem {Y Y'} f x hx := by
        obtain ⟨g, hg⟩ := I.quotientFunctor.map_surjective f.unop
        have hf : f = (I.quotientFunctor.map g).op := by rw [hg, Quiver.Hom.op_unop]
        subst hf
        exact S.map_mem g.op hx }
  invFun T :=
    { carrier X := T.carrier (Opposite.op (I.quotientFunctor.obj X.unop))
      map_mem f _ hx := T.map_mem (I.quotientFunctor.map f.unop).op hx }
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {S T} := ⟨fun h X ↦ h (Opposite.op (I.quotientFunctor.obj X.unop)), fun h Y ↦ h _⟩

@[simp]
theorem carrier_submoduleRestrictModCatOrderIso_apply (G : ModCat.{w} I.Quotient)
    (S : ModCat.Submodule (I.restrictModCat.obj G)) (Y : I.Quotientᵒᵖ) :
    (I.submoduleRestrictModCatOrderIso G S).carrier Y = S.carrier (Opposite.op Y.unop.as) :=
  (rfl)

@[simp]
theorem carrier_submoduleRestrictModCatOrderIso_symm_apply (G : ModCat.{w} I.Quotient)
    (T : ModCat.Submodule G) (X : Cᵒᵖ) :
    ((I.submoduleRestrictModCatOrderIso G).symm T).carrier X =
      T.carrier (Opposite.op (I.quotientFunctor.obj X.unop)) :=
  (rfl)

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
  refine (eqToIso ((additiveWhiskeringLeft_obj_obj _ _).trans
    (congrArg (fun K ↦ K ⋙ (e.inverse ⋙ G)) he.symm))) ≪≫ ?_
  exact Functor.associator I.op.quotientFunctor e.functor (e.inverse ⋙ G) ≪≫
    isoWhiskerLeft I.op.quotientFunctor
      (Iso.inverseCompIso (G := e.symm) (Iso.refl (e.inverse ⋙ G))) ≪≫
    Quotient.lift.isLift I.op.rel F.obj _

/-- A module comes from the quotient category exactly when the ideal acts by zero. -/
theorem mem_essImage_restrictModCat_iff (F : ModCat.{w} C) :
    I.restrictModCat.essImage F ↔ I.toLeftMorphismIdeal.smul F = ⊥ := by
  refine ⟨?_, fun hF ↦ ⟨I.descendModCat F hF, ⟨I.restrictDescendModCatIso F hF⟩⟩⟩
  rintro ⟨G, ⟨e⟩⟩
  rw [← I.toLeftMorphismIdeal.range_smul_ι_comp_eq_of_epi e.hom, I.smul_restrictModCat_obj]
  have h : (⊥ : ModCat.Submodule (I.restrictModCat.obj G)).ι = 0 :=
    (ModCat.Submodule.range_eq_bot_iff _).1 (ModCat.Submodule.range_ι _)
  simp [h]

private theorem smul_cokernel (F : ModCat.{w} C) :
    I.toLeftMorphismIdeal.smul (cokernel (I.toLeftMorphismIdeal.smul F).ι) = ⊥ := by
  rw [← I.toLeftMorphismIdeal.range_smul_ι_comp_eq_of_epi (cokernel.π _), cokernel.condition]
  simp

private noncomputable def reductionObj (F : ModCat.{w} C) : ModCat.{w} I.Quotient :=
  I.descendModCat (cokernel (I.toLeftMorphismIdeal.smul F).ι) (I.smul_cokernel F)

private noncomputable def restrictReductionObjIso (F : ModCat.{w} C) :
    I.restrictModCat.obj (I.reductionObj F) ≅ cokernel (I.toLeftMorphismIdeal.smul F).ι :=
  I.restrictDescendModCatIso _ (I.smul_cokernel F)

private theorem smul_ι_comp_eq_zero (F : ModCat.{w} C) {G : ModCat.{w} I.Quotient}
    (f : F ⟶ I.restrictModCat.obj G) : (I.toLeftMorphismIdeal.smul F).ι ≫ f = 0 := by
  have h := I.toLeftMorphismIdeal.range_smul_ι_comp_le f
  rw [I.smul_restrictModCat_obj] at h
  exact (ModCat.Submodule.range_eq_bot_iff _).1 (le_bot_iff.mp h)

private noncomputable def reductionHomEquiv (F : ModCat.{w} C) (G : ModCat.{w} I.Quotient) :
    (I.reductionObj F ⟶ G) ≃ (F ⟶ I.restrictModCat.obj G) :=
  I.fullyFaithfulRestrictModCat.homEquiv.trans <|
    ((I.restrictReductionObjIso F).homCongr (Iso.refl _)).trans <|
    (Cofork.IsColimit.homIso (cokernelIsCokernel (I.toLeftMorphismIdeal.smul F).ι) _).trans <|
      Equiv.subtypeUnivEquiv fun f ↦
        (I.smul_ι_comp_eq_zero F f).trans (zero_comp (f := f)).symm

private theorem reductionHomEquiv_apply (F : ModCat.{w} C)
    {G : ModCat.{w} I.Quotient} (f : I.reductionObj F ⟶ G) :
    I.reductionHomEquiv F G f =
      cokernel.π _ ≫ (I.restrictReductionObjIso F).inv ≫ I.restrictModCat.map f := by
  simp [reductionHomEquiv, Cofork.IsColimit.homIso]

private theorem reductionHomEquiv_naturality (F : ModCat.{w} C)
    {G H : ModCat.{w} I.Quotient} (g : G ⟶ H) (f : I.reductionObj F ⟶ G) :
    I.reductionHomEquiv F H (f ≫ g) =
      I.reductionHomEquiv F G f ≫ I.restrictModCat.map g := by
  simp only [reductionHomEquiv_apply, Functor.map_comp, Category.assoc]

/-- Reduction modulo `I` sends `F` to `F ⧸ (I · F)`, as a module over the quotient category. -/
noncomputable def reduction : ModCat.{w} C ⥤ ModCat.{w} I.Quotient :=
  Adjunction.leftAdjointOfEquiv I.reductionHomEquiv
    (fun F _ _ g f ↦ I.reductionHomEquiv_naturality F g f)

-- Mathlib's `Adjunction.leftAdjointOfEquiv` and `Adjunction.adjunctionOfEquivLeft`
-- assemble reduction and its adjunction from the cokernel hom equivalence.
/-- Reduction modulo a two-sided ideal is left adjoint to restriction. -/
noncomputable def reductionRestrictAdjunction : I.reduction.{w} ⊣ I.restrictModCat.{w} :=
  Adjunction.adjunctionOfEquivLeft I.reductionHomEquiv
    (fun F _ _ g f ↦ I.reductionHomEquiv_naturality F g f)

instance : I.reduction.{w}.IsLeftAdjoint := I.reductionRestrictAdjunction.isLeftAdjoint

instance : I.restrictModCat.{w}.IsRightAdjoint := I.reductionRestrictAdjunction.isRightAdjoint

instance : I.reduction.{w}.Additive := I.reductionRestrictAdjunction.left_adjoint_additive

/-- After restriction, the reduction of `F` is the cokernel of the inclusion `I · F ⟶ F`. -/
noncomputable def restrictReductionIsoCokernel (F : ModCat.{w} C) :
    I.restrictModCat.obj (I.reduction.obj F) ≅ cokernel (I.toLeftMorphismIdeal.smul F).ι :=
  I.restrictReductionObjIso F

/-- The adjunction unit is the quotient projection after identifying the restricted reduction
with the cokernel of the ideal action. -/
@[reassoc (attr := simp)]
theorem reductionRestrictAdjunction_unit_app_comp_restrictReductionIsoCokernel_hom
    (F : ModCat.{w} C) :
    I.reductionRestrictAdjunction.unit.app F ≫ (I.restrictReductionIsoCokernel F).hom =
      cokernel.π (I.toLeftMorphismIdeal.smul F).ι := by
  rw [reductionRestrictAdjunction, Adjunction.adjunctionOfEquivLeft_unit_app]
  simp only [reductionHomEquiv_apply, restrictReductionIsoCokernel]
  let π := cokernel.π (I.toLeftMorphismIdeal.smul F).ι
  let e := I.restrictReductionObjIso F
  exact (Category.assoc π e.inv e.hom).trans (by rw [e.inv_hom_id, Category.comp_id])

/-- The kernel of the reduction unit is the subobject given by the ideal action. -/
@[simp]
theorem kernelSubobject_reductionRestrictAdjunction_unit_app (F : ModCat.{w} C) :
    kernelSubobject (I.reductionRestrictAdjunction.unit.app F) =
      Subobject.mk (I.toLeftMorphismIdeal.smul F).ι := by
  rw [← kernelSubobject_comp_mono _ (I.restrictReductionIsoCokernel F).hom]
  simp only [I.reductionRestrictAdjunction_unit_app_comp_restrictReductionIsoCokernel_hom,
    kernelSubobject_cokernel_π_of_isNormalMonoCategory]

/-- The reduction unit is an epimorphism. -/
instance (F : ModCat.{w} C) : Epi (I.reductionRestrictAdjunction.unit.app F) := by
  have h : I.reductionRestrictAdjunction.unit.app F =
      cokernel.π _ ≫ (I.restrictReductionIsoCokernel F).inv := by
    rw [← cancel_mono (I.restrictReductionIsoCokernel F).hom]
    simp
  rw [h]
  infer_instance

/-- The comparison with cokernels intertwines reduction of a module map with the induced
map on the cokernels of the ideal-action inclusions. -/
@[reassoc]
theorem restrictReductionIsoCokernel_hom_naturality {F G : ModCat.{w} C} (p : F ⟶ G) :
    I.restrictModCat.map (I.reduction.map p) ≫ (I.restrictReductionIsoCokernel G).hom =
      (I.restrictReductionIsoCokernel F).hom ≫
        cokernel.map _ _
          ((I.toLeftMorphismIdeal.smul G).lift ((I.toLeftMorphismIdeal.smul F).ι ≫ p)
            (I.toLeftMorphismIdeal.range_smul_ι_comp_le p)) p (by simp) := by
  have h := I.reductionRestrictAdjunction.unit.naturality p
  rw [← cancel_epi (I.reductionRestrictAdjunction.unit.app F), ← Category.assoc,
    ← Functor.comp_map, ← h]
  simp

end TauCeti.MorphismIdeal
