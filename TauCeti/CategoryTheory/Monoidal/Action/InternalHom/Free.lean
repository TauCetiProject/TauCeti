/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.InternalHom.RightMod
public import TauCeti.CategoryTheory.Monoidal.Action.InternalHom.TensorIso
public import TauCeti.CategoryTheory.Monoidal.Mod.Basic
public import TauCeti.CategoryTheory.Monoidal.Mod.Free.Basic

/-!
# The represented internal-Hom comparison with free right modules

For a represented action adjunction, the free right-module comparison morphism and its
natural transformation require no duals. The morphism is an isomorphism when its tensor factor
has a right dual, and the natural transformation is a natural isomorphism under right rigidity.
The comparison sends free generators to the action adjunction unit and intertwines evaluation
with the free-module counit; these identities require no rigidity.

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
    -- The projection lemmas leave opposite carriers and a left-associated composite.
    change ((α_ X (R.obj m) (R.obj m)).hom ≫ X ◁ (internalEndMonObj adj).mul) ≫
      internalHomTensorStrength adj X m =
        internalHomTensorStrength adj X m ▷ R.obj m ≫ internalHomComp adj adj (X ⊙ₗ m)
    rw [Category.assoc, internalEndMonObj_mul]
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
            simp only [Functor.comp_map]
            -- The remaining free-module carrier is tensoring the generator morphism.
            change f ▷ R.obj m ≫ (internalHomFreeRightModHom adj Y).hom.unmop =
              (internalHomFreeRightModHom adj X).hom.unmop ≫
                ((internalHomRightModFunctor adj).map (f ⊵ₗ m)).hom.unmop
            rw [internalHomFreeRightModHom_hom, internalHomFreeRightModHom_hom,
              internalHomRightModFunctor_map_hom]
            exact (internalHomTensorStrength_naturality_left adj f m).symm }

/-- The natural dual-free comparison has tensor strength as its component. -/
@[simp] theorem internalHomFreeRightModNatTrans_app_hom (X : C) :
    letI := internalEndMonObj adj
    ((internalHomFreeRightModNatTrans adj).app X).hom.unmop =
      internalHomTensorStrength adj X m := by
  let _ := internalEndMonObj adj
  exact internalHomFreeRightModHom_hom adj X

/-- Under the free right-module comparison, its generators are the action adjunction unit. -/
theorem internalHomFreeRightModHom_generators (X : C) :
    letI := internalEndMonObj adj
    (TauCeti.freeModι (mop (R.obj m)) (mop X)).unmop ≫
      (internalHomFreeRightModHom adj X).hom.unmop = adj.unit.app X := by
  let _ := internalEndMonObj adj
  rw [TauCeti.freeModι_def, internalHomFreeRightModHom_hom]
  -- The generator is the opposite unitor followed by the opposite monoid unit.
  change ((ρ_ X).inv ≫ X ◁ (internalEndMonObj adj).one) ≫
    internalHomTensorStrength adj X m = adj.unit.app X
  rw [Category.assoc, internalEndMonObj_one]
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
  simp only [whiskerLeft_id, Category.id_comp]
  -- Identify the opposite-module map with its concrete unmopped tensor carrier.
  change internalHomTensorStrength adj (R.obj n) m ≫ R.map (internalHomEval adj n) =
    internalHomComp adj adj n
  rw [internalHomEval_eq_counit_app]
  exact (internalHomComp_self_eq_strength_counit adj n).symm

instance internalHomFreeRightModHom_isIso (X : C) [HasRightDual X] :
    letI := internalEndMonObj adj
    IsIso (internalHomFreeRightModHom adj X) := by
  let _ := internalEndMonObj adj
  have h : (internalHomFreeRightModHom adj X).hom =
      (internalHomTensorStrength adj X m).mop := by
    apply Quiver.Hom.unmop_inj
    exact internalHomFreeRightModHom_hom adj X
  have : IsIso ((Mod.forget (mop (R.obj m))).map
      (internalHomFreeRightModHom adj X)) := by
    -- Expose the bundled module carrier to compare the underlying tensor morphisms.
    change IsIso (internalHomFreeRightModHom adj X).hom
    rw [h]
    exact inferInstanceAs
      (IsIso ((mopFunctor C).map (internalHomTensorStrength adj X m)))
  exact isIso_of_reflects_iso _ (Mod.forget (mop (R.obj m)))

/-- Under right rigidity, the dual-free natural comparison is a natural isomorphism. -/
noncomputable def internalHomFreeRightModNatIso [RightRigidCategory C] :
    letI := internalEndMonObj adj
    mopFunctor C ⋙ TauCeti.freeMod (mop (R.obj m)) ≅
      actionRight C m ⋙ internalHomRightModFunctor adj := by
  letI := internalEndMonObj adj
  letI (X : C) : IsIso ((internalHomFreeRightModNatTrans adj).app X) :=
    internalHomFreeRightModHom_isIso adj X
  letI := NatIso.isIso_of_isIso_app (internalHomFreeRightModNatTrans adj)
  exact asIso (internalHomFreeRightModNatTrans adj)

/-- The natural free right-module comparison has the tensor strength as its carrier. -/
@[simp] theorem internalHomFreeRightModNatIso_hom_app_hom [RightRigidCategory C] (X : C) :
    letI := internalEndMonObj adj
    ((internalHomFreeRightModNatIso adj).hom.app X).hom.unmop =
      internalHomTensorStrength adj X m := by
  let _ := internalEndMonObj adj
  simpa only [internalHomFreeRightModNatIso, asIso_hom] using
    internalHomFreeRightModNatTrans_app_hom adj X


end CategoryTheory.MonoidalCategory.MonoidalLeftAction
