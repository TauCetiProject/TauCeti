/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Operations
public import TauCeti.CategoryTheory.Preadditive.ModCat.IdealAction.Basic
public import TauCeti.CategoryTheory.Preadditive.ModCat.SingleObj
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.SingleObj

/-!
# Ideal action over one-object categories

Under the equivalence between modules over a ring and modules over its one-object category,
the action of the corresponding left morphism ideal evaluates to the usual ideal multiple
of the ring module.
-/

public section

open CategoryTheory Opposite

universe w u

namespace TauCeti.LeftMorphismIdeal

variable {A : Type u} [Ring A]

/-- The action of the left morphism ideal corresponding to `I` is `I • ⊤` at the unique object,
under the one-object module equivalence. -/
theorem carrier_smul_singleObjOrderIso (I : Ideal A) (M : ModuleCat.{w} A)
    (X : (SingleObj Aᵐᵒᵖ)ᵒᵖ) :
    ((singleObjOrderIso A I).smul ((moduleCatEquivModCat A).functor.obj M)).carrier X =
      (I • (⊤ : Submodule A M)).toAddSubgroup := by
  let F := (moduleCatEquivModCat A).functor.obj M
  let J := singleObjOrderIso A I
  rw [J.carrier_smul F]
  refine le_antisymm ((ModCat.actionSubgroup_le_iff _ F).2 fun Y f hf y ↦ ?_) ?_
  · let m : M := y
    have he : F.obj.map f y = MulOpposite.unop (α := A) f.unop • m :=
      ConcreteCategory.congr_hom (moduleCatEquivModCat_functor_obj_obj_map A M f) y
    have hm : MulOpposite.unop (α := A) f.unop • m ∈ I • (⊤ : Submodule A M) :=
      Submodule.smul_mem_smul ((mem_singleObjOrderIso_hom A I f.unop).1 hf) Submodule.mem_top
    exact he.symm ▸ hm
  · intro x hx
    refine Submodule.smul_induction_on (N := (⊤ : Submodule A M))
      (p := fun (y : M) ↦ y ∈ ModCat.actionSubgroup
        (fun Y ↦ {f | f.unop ∈ J.hom X.unop Y.unop}) F) hx ?_ ?_
    · intro a ha y _
      let f : X ⟶ X := @Quiver.Hom.op (SingleObj Aᵐᵒᵖ) _ X.unop X.unop (MulOpposite.op a)
      have hf : f.unop ∈ J.hom X.unop X.unop :=
        (mem_singleObjOrderIso_hom A I f.unop).2 (by simpa [f] using ha)
      have h := ModCat.map_mem_actionSubgroup (S := fun Y ↦
        {g | g.unop ∈ J.hom X.unop Y.unop}) F (f := f) hf (y : F.obj.obj X)
      have he : F.obj.map f y = a • y :=
        ConcreteCategory.congr_hom (moduleCatEquivModCat_functor_obj_obj_map A M f) y
      exact he ▸ h
    · exact fun _ _ ↦ AddSubgroup.add_mem _

end TauCeti.LeftMorphismIdeal
