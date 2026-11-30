/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.IdealAction.Basic
public import TauCeti.CategoryTheory.Preadditive.ModCat.SingleObj
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.SingleObj

/-!
# Ideal action over one-object categories

The equivalence `moduleCatEquivModCat A` identifies left `A`-modules with
`TauCeti.ModCat (SingleObj Aᵐᵒᵖ)`. The action of the corresponding left morphism ideal
evaluates to the usual ideal multiple of the ring module.
-/

public section

open CategoryTheory Opposite

universe w u

namespace Ideal

open TauCeti TauCeti.LeftMorphismIdeal

variable {A : Type u} [Ring A]

/-- The action of the left morphism ideal corresponding to `I` is `I • ⊤` at the unique object,
expressed in the evaluation group by pulling back along the one-object module equivalence. -/
@[simp]
theorem carrier_smul_singleObjOrderIso (I : Ideal A) (M : ModuleCat.{w} A)
    (X : (SingleObj Aᵐᵒᵖ)ᵒᵖ) :
    ((singleObjOrderIso A I).smul ((moduleCatEquivModCat A).functor.obj M)).carrier X =
      (I • (⊤ : Submodule A M)).toAddSubgroup.comap
        ((eqToIso (moduleCatEquivModCat_functor_obj_obj_obj A M X)).addCommGroupIsoToAddEquiv
          |>.toAddMonoidHom) := by
  let F := (moduleCatEquivModCat A).functor.obj M
  let J := singleObjOrderIso A I
  let e (Y : (SingleObj Aᵐᵒᵖ)ᵒᵖ) :=
    (eqToIso (moduleCatEquivModCat_functor_obj_obj_obj A M Y)).addCommGroupIsoToAddEquiv
  have hmap {Y : (SingleObj Aᵐᵒᵖ)ᵒᵖ} (f : Y ⟶ X) (y : F.obj.obj Y) :
      e X (F.obj.map f y) = MulOpposite.unop (α := A) f.unop • e Y y := by
    exact ConcreteCategory.congr_hom (moduleCatEquivModCat_functor_obj_obj_map A M f) y
  change (J.smul F).carrier X = (I • (⊤ : Submodule A M)).toAddSubgroup.comap (e X).toAddMonoidHom
  suffices h : ((J.smul F).carrier X).map (e X).toAddMonoidHom =
      (I • (⊤ : Submodule A M)).toAddSubgroup by
    rw [AddSubgroup.comap_equiv_eq_map_symm']
    exact ((AddSubgroup.map_symm_eq_iff_map_eq _ (e := e X)).2 h).symm
  refine le_antisymm (AddSubgroup.map_le_iff_le_comap.2 ?_) ?_
  · rw [J.carrier_smul F]
    refine (F.obj.actionSubgroup_le_iff _).2 fun Y f hf y ↦ ?_
    rw [AddSubgroup.mem_comap, AddEquiv.coe_toAddMonoidHom, hmap]
    exact Submodule.smul_mem_smul ((mem_singleObjOrderIso_hom A I f.unop).1 hf)
      Submodule.mem_top
  · intro x hx
    refine Submodule.smul_induction_on (N := (⊤ : Submodule A M)) (p := fun y ↦
      y ∈ ((J.smul F).carrier X).map (e X).toAddMonoidHom) hx ?_ ?_
    · intro a ha y _
      let f : X ⟶ X := @Quiver.Hom.op (SingleObj Aᵐᵒᵖ) _ X.unop X.unop (MulOpposite.op a)
      have hf : f.unop ∈ J.hom X.unop X.unop :=
        (mem_singleObjOrderIso_hom A I f.unop).2 (by simpa [f] using ha)
      refine ⟨F.obj.map f ((e X).symm y), J.map_mem_smul F hf _, ?_⟩
      change e X (F.obj.map f ((e X).symm y)) = a • y
      rw [hmap, AddEquiv.apply_symm_apply]
      rfl
    · exact fun _ _ ↦ AddSubgroup.add_mem _

end Ideal
