/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.InternalHom.RightModLinear
public import TauCeti.CategoryTheory.Monoidal.Mod.Free.Basic

/-!
# The represented internal-Hom comparison with free right modules

The canonical tensor comparison identifies the free right module on a tensor factor
with the represented internal Hom of its action on the representing object. The
comparison is natural under right rigidity, sends free generators to the action
adjunction unit, and intertwines represented evaluation with the free-module
counit. The unit and counit strength identities themselves require no rigidity.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15],
  §7.9 and Theorem 7.10.1.
-/

public section

open CategoryTheory MonoidalCategory MonoidalOpposite
open scoped MonoidalLeftAction

namespace CategoryTheory.MonoidalCategory.MonoidalLeftAction

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]
  {m : M} {R : M ⥤ C} (adj : actionRight C m ⊣ R)

/-- Canonical tensor strength is a free right-module comparison without a dual assumption. -/
noncomputable def internalHomFreeRightModHom (X : C) :
    letI := internalEndMonObj adj
    (TauCeti.freeMod (mop (R.obj m))).obj (mop X) ⟶
      (internalHomRightModFunctor adj).obj (X ⊙ₗ m) := by
  letI := internalEndMonObj adj
  exact Mod.Hom.mk' (internalHomTensorStrength adj X m).mop (by
    apply Quiver.Hom.unmop_inj
    rw [TauCeti.freeMod_smul, internalHomRightModFunctor_obj_smul]
    simp only [unmop_comp, unmop_mop, selfLeftAction_actionHomRight,
      unmop_whiskerRight, unmop_inv_associator, Category.assoc]
    -- Identify the opposite-module map with its concrete unmopped tensor carrier.
    change (α_ X (R.obj m) (R.obj m)).hom ≫ X ◁ (internalEndMonObj adj).mul ≫
      internalHomTensorStrength adj X m =
        internalHomTensorStrength adj X m ▷ R.obj m ≫ internalHomComp adj adj (X ⊙ₗ m)
    rw [internalEndMonObj_mul]
    exact internalHomTensorStrength_rightAction adj X m)

/-- The dual-free free-module comparison has tensor strength as its carrier map. -/
@[simp] theorem internalHomFreeRightModHom_hom (X : C) :
    letI := internalEndMonObj adj
    (internalHomFreeRightModHom adj X).hom.unmop = internalHomTensorStrength adj X m := by
  let _ := internalEndMonObj adj
  rfl

/-- The dual-free comparison is natural in the free generator. -/
noncomputable def internalHomFreeRightModNatTrans :
    letI := internalEndMonObj adj
    mopFunctor C ⋙ TauCeti.freeMod (mop (R.obj m)) ⟶
      actionRight C m ⋙ internalHomRightModFunctor adj := by
  let _ := internalEndMonObj adj
  exact { app := internalHomFreeRightModHom adj
          naturality := fun X Y f => by
            apply Mod.hom_ext
            apply Quiver.Hom.unmop_inj
            -- These functor carriers are the underlying tensor module objects.
            -- Identify the opposite-module map with its concrete unmopped tensor carrier.
            change f ▷ R.obj m ≫ (internalHomFreeRightModHom adj Y).hom.unmop =
              (internalHomFreeRightModHom adj X).hom.unmop ≫ R.map (f ⊵ₗ m)
            rw [internalHomFreeRightModHom_hom, internalHomFreeRightModHom_hom]
            exact (internalHomTensorStrength_naturality_left adj f m).symm }

/-- The natural dual-free comparison has tensor strength as its component. -/
@[simp] theorem internalHomFreeRightModNatTrans_app_hom (X : C) :
    letI := internalEndMonObj adj
    ((internalHomFreeRightModNatTrans adj).app X).hom.unmop =
      internalHomTensorStrength adj X m := by
  let _ := internalEndMonObj adj
  exact internalHomFreeRightModHom_hom adj X

/-- Tensor comparison identifies the free right module with the represented internal Hom
of an action object, provided the tensor factor has a right dual. -/
noncomputable def internalHomFreeRightModIso (X : C) [HasRightDual X] :
    letI := internalEndMonObj adj
    (TauCeti.freeMod (mop (R.obj m))).obj (mop X) ≅
      (internalHomRightModFunctor adj).obj (X ⊙ₗ m) := by
  letI := internalEndMonObj adj
  -- Reuse the dual-free comparison's equivariance; rigidity supplies only invertibility.
  let N := (TauCeti.freeMod (mop (R.obj m))).obj (mop X)
  let P := (internalHomRightModFunctor adj).obj (X ⊙ₗ m)
  let _ := N.mod
  let _ := P.mod
  let f : N.X ⟶ P.X := (internalHomFreeRightModHom adj X).hom
  let _ : IsModHom (mop (R.obj m)) f := (internalHomFreeRightModHom adj X).isModHom
  have hf : f = (internalHomTensorStrength adj X m).mop := by rfl
  exact Mod.mkIso (asIso (internalHomTensorStrength adj X m).mop) (by
    simpa only [asIso_hom, hf] using IsModHom.smul_hom (A := mop (R.obj m)) (f := f))

/-- The free right-module comparison has the canonical tensor strength as its carrier. -/
theorem internalHomFreeRightModIso_hom (X : C) [HasRightDual X] :
    letI := internalEndMonObj adj
    (internalHomFreeRightModIso adj X).hom.hom.unmop = internalHomTensorStrength adj X m := by
  let _ := internalEndMonObj adj
  simp only [internalHomFreeRightModIso, Mod.mkIso_hom_hom, asIso_hom]
  -- The constructor uses the same typed tensor-strength morphism before taking mop/unmop.
  rfl

/-- Over a right rigid category, the free right-module comparison is natural in its generator. -/
noncomputable def internalHomFreeRightModNatIso [RightRigidCategory C] :
    letI := internalEndMonObj adj
    mopFunctor C ⋙ TauCeti.freeMod (mop (R.obj m)) ≅
      actionRight C m ⋙ internalHomRightModFunctor adj := by
  letI := internalEndMonObj adj
  exact NatIso.ofComponents (fun X => internalHomFreeRightModIso adj X) (by
    intro X Y f
    apply Mod.hom_ext
    apply Quiver.Hom.unmop_inj
    -- Identify the opposite-module map with its concrete unmopped tensor carrier.
    change f ▷ R.obj m ≫ (internalHomFreeRightModIso adj Y).hom.hom.unmop =
      (internalHomFreeRightModIso adj X).hom.hom.unmop ≫ R.map (f ⊵ₗ m)
    rw [internalHomFreeRightModIso_hom, internalHomFreeRightModIso_hom]
    exact (internalHomTensorStrength_naturality_left adj f m).symm)

/-- The natural free right-module comparison has the tensor strength as its carrier. -/
@[simp] theorem internalHomFreeRightModNatIso_hom [RightRigidCategory C] (X : C) :
    letI := internalEndMonObj adj
    ((internalHomFreeRightModNatIso adj).hom.app X).hom.unmop =
      internalHomTensorStrength adj X m := by
  let _ := internalEndMonObj adj
  unfold internalHomFreeRightModNatIso
  exact internalHomFreeRightModIso_hom adj X

/-- Under the free right-module comparison, its generators are the action adjunction unit. -/
theorem internalHomFreeRightModHom_generators (X : C) :
    letI := internalEndMonObj adj
    (TauCeti.freeModι (mop (R.obj m)) (mop X)).unmop ≫
      (internalHomFreeRightModHom adj X).hom.unmop = adj.unit.app X := by
  let _ := internalEndMonObj adj
  rw [TauCeti.freeModι_def, internalHomFreeRightModHom_hom]
  simp only [unmop_comp, Category.assoc]
  -- Identify the opposite-module map with its concrete unmopped tensor carrier.
  change (ρ_ X).inv ≫ X ◁ (internalEndMonObj adj).one ≫
    internalHomTensorStrength adj X m = adj.unit.app X
  rw [internalEndMonObj_one]
  exact internalHomTensorStrength_one adj X

/-- Applying represented evaluation after the free comparison is the free-module counit. -/
theorem internalHomFreeRightModHom_counit (n : M) :
    letI := internalEndMonObj adj
    (internalHomFreeRightModHom adj (R.obj n)) ≫
      (internalHomRightModFunctor adj).map (internalHomEval adj n) =
        (TauCeti.freeModAdjunction (mop (R.obj m))).counit.app
          ((internalHomRightModFunctor adj).obj n) := by
  let _ := internalEndMonObj adj
  refine Eq.trans ?_ (TauCeti.freeModAdjunction_counit_app (mop (R.obj m))
    ((internalHomRightModFunctor adj).obj n)).symm
  apply Mod.hom_ext
  apply Quiver.Hom.unmop_inj
  rw [Mod.comp_hom', unmop_comp, internalHomFreeRightModHom_hom,
    internalHomRightModFunctor_map_hom, TauCeti.freeModDesc_hom]
  simp only [whiskerLeft_id, Category.id_comp, unmop_mop]
  -- Identify the opposite-module map with its concrete unmopped tensor carrier.
  change internalHomTensorStrength adj (R.obj n) m ≫ R.map (internalHomEval adj n) =
    internalHomComp adj adj n
  rw [internalHomEval_eq_counit_app]
  exact (internalHomComp_self_eq_strength_counit adj n).symm

/-- The rigid free-module isomorphism has the dual-free comparison as its forward map. -/
@[simp] theorem internalHomFreeRightModIso_hom_eq (X : C) [HasRightDual X] :
    letI := internalEndMonObj adj
    (internalHomFreeRightModIso adj X).hom = internalHomFreeRightModHom adj X := by
  let _ := internalEndMonObj adj
  apply Mod.hom_ext
  apply Quiver.Hom.unmop_inj
  rw [internalHomFreeRightModIso_hom, internalHomFreeRightModHom_hom]

instance internalHomFreeRightModHom_isIso (X : C) [HasRightDual X] :
    letI := internalEndMonObj adj
    IsIso (internalHomFreeRightModHom adj X) := by
  let _ := internalEndMonObj adj
  rw [← internalHomFreeRightModIso_hom_eq]
  infer_instance

/-- Under the free right-module comparison, its generators are the action adjunction unit. -/
theorem internalHomFreeRightModIso_generators (X : C) [HasRightDual X] :
    letI := internalEndMonObj adj
    (TauCeti.freeModι (mop (R.obj m)) (mop X)).unmop ≫
      (internalHomFreeRightModIso adj X).hom.hom.unmop = adj.unit.app X := by
  let _ := internalEndMonObj adj
  rw [internalHomFreeRightModIso_hom_eq]
  exact internalHomFreeRightModHom_generators adj X

/-- Applying represented evaluation after the free comparison is the free-module counit. -/
theorem internalHomFreeRightModIso_counit (n : M) [HasRightDual (R.obj n)] :
    letI := internalEndMonObj adj
    (internalHomFreeRightModIso adj (R.obj n)).hom ≫
      (internalHomRightModFunctor adj).map (internalHomEval adj n) =
        (TauCeti.freeModAdjunction (mop (R.obj m))).counit.app
          ((internalHomRightModFunctor adj).obj n) := by
  let _ := internalEndMonObj adj
  rw [internalHomFreeRightModIso_hom_eq]
  exact internalHomFreeRightModHom_counit adj n

end CategoryTheory.MonoidalCategory.MonoidalLeftAction
