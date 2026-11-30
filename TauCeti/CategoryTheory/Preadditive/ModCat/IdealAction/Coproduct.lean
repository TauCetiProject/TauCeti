/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.IdealAction.Basic

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
import Mathlib.CategoryTheory.MorphismProperty.FunctorCategory
import TauCeti.CategoryTheory.Limits.Shapes.Products

/-!
# Ideal action on coproducts

For a left ideal `I`, the ideal action on a coproduct of modules is the coproduct of the
actions of `I` on the summands, viewed as a submodule of the original coproduct.
-/

public section

open CategoryTheory Limits Opposite

universe t w v u

namespace TauCeti.LeftMorphismIdeal

open ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable (I : LeftMorphismIdeal C) {ι : Type t} [Small.{w} ι] (F : ι → ModCat.{w} C)

private noncomputable def sigmaSmulMap : (∐ fun i ↦ (I.smul (F i)).toModCat) ⟶
    (I.smul (∐ F)).toModCat :=
  Sigma.desc fun i ↦ (I.smul (∐ F)).lift ((I.smul (F i)).ι ≫ Sigma.ι F i)
    (I.range_smul_le (Sigma.ι F i))

private theorem sigmaSmulMap_comp_ι :
    I.sigmaSmulMap F ≫ (I.smul (∐ F)).ι = Limits.Sigma.map (fun i ↦ (I.smul (F i)).ι) := by
  apply Sigma.hom_ext
  intro i
  simp [sigmaSmulMap]

/-- The coproduct of the ideal-action inclusions has range equal to the ideal action on the
coproduct. -/
theorem range_sigmaMap_smul :
    Submodule.range (Limits.Sigma.map (fun i ↦ (I.smul (F i)).ι)) = I.smul (∐ F) := by
  let p := Limits.Sigma.map (fun i ↦ (I.smul (F i)).ι)
  refine le_antisymm ?_ ((I.smul_le_iff (∐ F)).2 fun X Y f hf y ↦ ?_)
  · rw [← I.sigmaSmulMap_comp_ι F]
    exact (Submodule.range_comp_le _ _).trans (Submodule.range_ι _).le
  let S := ((Submodule.range p).carrier X).comap ((∐ F).obj.map f).hom
  have h : (⊤ : AddSubgroup ((∐ F).obj.obj Y)) ≤ S := by
    rw [← Submodule.carrier_top, ← Submodule.iSup_range_sigma_ι_eq_top F, Submodule.carrier_iSup]
    refine iSup_le fun i _ hy ↦ ?_
    obtain ⟨z, rfl⟩ := (Submodule.mem_range (Sigma.ι F i)).1 hy
    have hz := I.map_mem_smul (F i) hf z
    let x : (I.smul (F i)).toModCat.obj.obj X := ⟨(F i).obj.map f z, hz⟩
    apply (Submodule.mem_range p).2
    refine ⟨(Sigma.ι (fun j ↦ (I.smul (F j)).toModCat) i).hom.app X x, ?_⟩
    have hι := congrArg (fun g : (I.smul (F i)).toModCat ⟶ ∐ F ↦ g.hom.app X)
      (Limits.Sigma.ι_map (fun i ↦ (I.smul (F i)).ι) i)
    have hh := ConcreteCategory.congr_hom hι x
    simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
      ConcreteCategory.comp_apply] at hh
    exact hh.trans (((I.smul (F i)).ι_comp_hom_app_apply (Sigma.ι F i) X x).trans
      (NatTrans.naturality_apply (Sigma.ι F i).hom f z))
  exact h (AddSubgroup.mem_top y)

private theorem mono_sigmaMap_smul :
    Mono (Limits.Sigma.map (fun i ↦ (I.smul (F i)).ι)) := by
  let K := (additiveFunctor Cᵒᵖ AddCommGrpCat.{w}).ι
  let a (i : ι) := (I.smul (F i)).ι
  have (i : ι) : Mono (K.map (a i)) := K.map_mono _
  let P := MorphismProperty.monomorphisms (Cᵒᵖ ⥤ AddCommGrpCat.{w})
  have : P.IsStableUnderColimitsOfShape (Discrete ι) := by
    rw [MorphismProperty.isStableUnderColimitsOfShape_iff_colimitsOfShape_le,
      P.colimitsOfShape_eq_of_equivalence (Discrete.equivalence (equivShrink.{w} ι))]
    exact P.colimitsOfShape_le
  have h : Mono (sigmaComparison K (fun i ↦ (I.smul (F i)).toModCat) ≫
      K.map (Limits.Sigma.map a)) := by
    rw [sigmaComparison_map_sigmaMap]
    infer_instance
  exact K.mono_of_mono_map ((mono_comp_iff_of_isIso _ _).1 h)

/-- The canonical coproduct comparison for the ideal action, which identifies the
coproduct of the actions on the summands with the action on the coproduct. -/
noncomputable def sigmaSmulIso :
    (∐ fun i ↦ (I.smul (F i)).toModCat) ≅ (I.smul (∐ F)).toModCat := by
  have := I.mono_sigmaMap_smul F
  have : Mono (I.sigmaSmulMap F) := mono_of_mono_fac (I.sigmaSmulMap_comp_ι F)
  have : Epi (I.sigmaSmulMap F) := ((I.smul (∐ F)).range_comp_ι_eq_iff _).1 (by
    rw [I.sigmaSmulMap_comp_ι F, I.range_sigmaMap_smul F])
  letI := isIso_of_mono_of_epi (I.sigmaSmulMap F)
  exact asIso (I.sigmaSmulMap F)

/-- The coproduct comparison is compatible with the inclusions into the ambient coproduct. -/
@[reassoc (attr := simp)]
theorem sigmaSmulIso_hom_comp_ι :
    (I.sigmaSmulIso F).hom ≫ (I.smul (∐ F)).ι = Limits.Sigma.map (fun i ↦ (I.smul (F i)).ι) :=
  I.sigmaSmulMap_comp_ι F

end TauCeti.LeftMorphismIdeal
