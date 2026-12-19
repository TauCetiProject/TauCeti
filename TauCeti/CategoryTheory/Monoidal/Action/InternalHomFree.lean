/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.InternalHomRightModLinear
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

/-- The internal endomorphism action is tensor comparison followed by the represented counit. -/
theorem internalHomRightAction_eq_strength_counit (n : M) :
    internalHomRightAction adj n =
      internalHomTensorStrength adj (R.obj n) m ≫ R.map (adj.counit.app n) := by
  rw [← internalHomEval_eq_counit_app]
  apply (adj.homEquiv _ n).symm.injective
  simp only [Adjunction.homEquiv_counit, ← internalHomEval_eq_counit_app]
  change internalHomRightAction adj n ⊵ₗ m ≫ internalHomEval adj n =
    (internalHomTensorStrength adj (R.obj n) m ≫ R.map (internalHomEval adj n)) ⊵ₗ m ≫
      internalHomEval adj n
  simp only [comp_actionHomLeft, Category.assoc, internalHomEval_naturality]
  rw [← Category.assoc, internalHomTensorStrength_eval, internalHomRightAction_eval,
    internalHomEval_self]
  simp only [Category.assoc]

/-- The free generator followed by tensor comparison is the unit of the action adjunction. -/
theorem internalHomTensorStrength_one (X : C) :
    (ρ_ X).inv ≫ X ◁ internalEndOne adj ≫ internalHomTensorStrength adj X m =
      adj.unit.app X := by
  apply (adj.homEquiv X (X ⊙ₗ m)).symm.injective
  refine Eq.trans ?_ (adj.homEquiv_symm_unit X).symm
  simp only [Adjunction.homEquiv_counit, ← internalHomEval_eq_counit_app]
  change ((ρ_ X).inv ≫ X ◁ internalEndOne adj ≫ internalHomTensorStrength adj X m) ⊵ₗ m ≫
    internalHomEval adj (X ⊙ₗ m) = 𝟙 (X ⊙ₗ m)
  simp only [comp_actionHomLeft, Category.assoc, internalHomTensorStrength_eval,
    whiskerLeft_actionHomLeft, Iso.inv_hom_id_assoc]
  rw [internalHomEval_self, ← actionHomRight_comp, internalEndOne_eval,
    ← rightUnitor_actionHom]
  simp only [← comp_actionHomLeft, Iso.inv_hom_id, id_actionHomLeft]

/-- Tensor comparison identifies the free right module with the represented internal Hom
of an action object, provided the tensor factor has a right dual. -/
noncomputable def internalHomFreeRightModIso (X : C) [HasRightDual X] :
    letI := internalEndMonObj adj
    (TauCeti.freeMod (mop (R.obj m))).obj (mop X) ≅
      (internalHomRightModFunctor adj).obj (X ⊙ₗ m) := by
  letI := internalEndMonObj adj
  exact Mod.mkIso (asIso (internalHomTensorStrength adj X m).mop) (by
    apply Quiver.Hom.unmop_inj
    rw [TauCeti.freeMod_smul, internalHomRightModFunctor_obj_smul, asIso_hom]
    simp only [unmop_comp, unmop_mop, selfLeftAction_actionHomRight,
      unmop_whiskerRight, unmop_inv_associator, Category.assoc]
    change (α_ X (R.obj m) (R.obj m)).hom ≫ X ◁ (internalEndMonObj adj).mul ≫
      internalHomTensorStrength adj X m =
        internalHomTensorStrength adj X m ▷ R.obj m ≫ internalHomRightAction adj (X ⊙ₗ m)
    rw [internalEndMonObj_mul, ← internalHomComp_self, internalHomComp_self_left]
    exact internalHomTensorStrength_rightAction adj X m)

/-- The free right-module comparison has the canonical tensor strength as its carrier. -/
@[simp] theorem internalHomFreeRightModIso_hom (X : C) [HasRightDual X] :
    letI := internalEndMonObj adj
    (internalHomFreeRightModIso adj X).hom.hom.unmop = internalHomTensorStrength adj X m := by
  let _ := internalEndMonObj adj
  unfold internalHomFreeRightModIso
  rw [Mod.mkIso_hom_hom]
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
theorem internalHomFreeRightModIso_generators (X : C) [HasRightDual X] :
    letI := internalEndMonObj adj
    (TauCeti.freeModι (mop (R.obj m)) (mop X)).unmop ≫
      (internalHomFreeRightModIso adj X).hom.hom.unmop = adj.unit.app X := by
  let _ := internalEndMonObj adj
  rw [TauCeti.freeModι_def, internalHomFreeRightModIso_hom]
  simp only [unmop_comp, Category.assoc]
  change (ρ_ X).inv ≫ X ◁ (internalEndMonObj adj).one ≫
    internalHomTensorStrength adj X m = adj.unit.app X
  rw [internalEndMonObj_one]
  exact internalHomTensorStrength_one adj X

/-- Applying represented evaluation after the free comparison is the free-module counit. -/
theorem internalHomFreeRightModIso_counit (n : M) [HasRightDual (R.obj n)] :
    letI := internalEndMonObj adj
    (internalHomFreeRightModIso adj (R.obj n)).hom ≫
      (internalHomRightModFunctor adj).map (internalHomEval adj n) =
        (TauCeti.freeModAdjunction (mop (R.obj m))).counit.app
          ((internalHomRightModFunctor adj).obj n) := by
  let _ := internalEndMonObj adj
  refine Eq.trans ?_ (TauCeti.freeModAdjunction_counit_app (mop (R.obj m))
    ((internalHomRightModFunctor adj).obj n)).symm
  apply Mod.hom_ext
  apply Quiver.Hom.unmop_inj
  rw [Mod.comp_hom', unmop_comp, internalHomFreeRightModIso_hom,
    internalHomRightModFunctor_map_hom, TauCeti.freeModDesc_hom]
  simp only [whiskerLeft_id, Category.id_comp, unmop_mop]
  change internalHomTensorStrength adj (R.obj n) m ≫ R.map (internalHomEval adj n) =
    internalHomRightAction adj n
  rw [internalHomEval_eq_counit_app]
  exact (internalHomRightAction_eq_strength_counit adj n).symm

end CategoryTheory.MonoidalCategory.MonoidalLeftAction
