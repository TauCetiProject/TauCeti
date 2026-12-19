/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Mod.Action
public import TauCeti.CategoryTheory.Monoidal.Action.InternalHom.Linear
public import TauCeti.CategoryTheory.Monoidal.Action.InternalHom.RightMod

/-!
# Left-linearity of the right-module-valued internal Hom

The canonical tensor comparison is a right-module morphism. Its naturality and coherence
lift the representing functor's left-linear structure to the canonical right-module category.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §7.9,
  equation (7.31).
-/

public section

open CategoryTheory MonoidalCategory MonoidalOpposite
open scoped MonoidalLeftAction

namespace CategoryTheory.MonoidalCategory.MonoidalLeftAction

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]
  {m : M} {R : M ⥤ C} (adj : actionRight C m ⊣ R)

/-- The canonical tensor comparison lifts to a right-module morphism. -/
noncomputable def internalHomRightModStrength (X : C) (n : M) :
    letI := internalEndMonObj adj
    letI := Mod.rightModLeftAction (C := C) (A := R.obj m)
    X ⊙ₗ (internalHomRightModFunctor adj).obj n ⟶
      (internalHomRightModFunctor adj).obj (X ⊙ₗ n) := by
  letI := internalEndMonObj adj
  letI := Mod.rightModLeftAction (C := C) (A := R.obj m)
  exact Mod.Hom.mk' (internalHomTensorStrength adj X n).mop (by
    apply Quiver.Hom.unmop_inj
    -- Identify the opposite-module map with its concrete unmopped tensor carrier.
    change (X ⊙ₗ (internalHomRightModFunctor adj).obj n).mod.smul.unmop ≫
      internalHomTensorStrength adj X n = internalHomTensorStrength adj X n ▷ R.obj m ≫
        ((internalHomRightModFunctor adj).obj (X ⊙ₗ n)).mod.smul.unmop
    rw [Mod.rightModLeftAction_smul, internalHomRightModFunctor_obj_smul,
      internalHomRightModFunctor_obj_smul]
    simp only [Category.assoc, unmop_mop]
    -- Identify the opposite-module map with its concrete unmopped tensor carrier.
    change (α_ X (R.obj n) (R.obj m)).hom ≫ X ◁ internalHomComp adj adj n ≫
      internalHomTensorStrength adj X n = internalHomTensorStrength adj X n ▷ R.obj m ≫
        internalHomComp adj adj (X ⊙ₗ n)
    exact internalHomTensorStrength_rightAction adj X n)

/-- The lifted right-module comparison has the canonical tensor strength as its carrier. -/
@[simp] theorem internalHomRightModStrength_hom (X : C) (n : M) :
    letI := internalEndMonObj adj
    letI := Mod.rightModLeftAction (C := C) (A := R.obj m)
    (internalHomRightModStrength adj X n).hom.unmop = internalHomTensorStrength adj X n := by
  rfl

/-- The right-module-valued internal Hom is lax left-linear for the canonical module action. -/
@[instance_reducible] noncomputable def internalHomRightModLaxLeftLinear :
    letI := internalEndMonObj adj
    letI := Mod.rightModLeftAction (C := C) (A := R.obj m)
    (internalHomRightModFunctor adj).LaxLeftLinear C := by
  letI := internalEndMonObj adj
  letI := Mod.rightModLeftAction (C := C) (A := R.obj m)
  exact
    { μₗ X n := internalHomRightModStrength adj X n
      μₗ_naturality_left f n := by
        apply Mod.hom_ext
        apply Quiver.Hom.unmop_inj
        -- Identify the opposite-module map with its concrete unmopped tensor carrier.
        change f ▷ R.obj n ≫ (internalHomRightModStrength adj _ n).hom.unmop =
          (internalHomRightModStrength adj _ n).hom.unmop ≫ R.map (f ⊵ₗ n)
        rw [internalHomRightModStrength_hom, internalHomRightModStrength_hom]
        exact (internalHomTensorStrength_naturality_left adj f n).symm
      μₗ_naturality_right X _ _ f := by
        apply Mod.hom_ext
        apply Quiver.Hom.unmop_inj
        -- Identify the opposite-module map with its concrete unmopped tensor carrier.
        change X ◁ R.map f ≫ (internalHomRightModStrength adj X _).hom.unmop =
          (internalHomRightModStrength adj X _).hom.unmop ≫ R.map (X ⊴ₗ f)
        rw [internalHomRightModStrength_hom, internalHomRightModStrength_hom]
        exact (internalHomTensorStrength_naturality adj X f).symm
      μₗ_associativity X Y n := by
        apply Mod.hom_ext
        apply Quiver.Hom.unmop_inj
        simp only [Mod.comp_hom', unmop_comp, Mod.rightModLeftAction_assoc_hom,
          Mod.rightModLeftAction_map_hom, internalHomRightModStrength_hom]
        -- Identify the opposite-module map with its concrete unmopped tensor carrier.
        change internalHomTensorStrength adj (X ⊗ Y) n ≫ R.map (αₗ X Y n).hom =
          (α_ X Y (R.obj n)).hom ≫ X ◁ internalHomTensorStrength adj Y n ≫
            internalHomTensorStrength adj X (Y ⊙ₗ n)
        exact internalHomTensorStrength_tensor adj X Y n
      μₗ_unitality n := by
        apply Mod.hom_ext
        apply Quiver.Hom.unmop_inj
        simp only [Mod.comp_hom', unmop_comp, Mod.rightModLeftAction_unit_hom,
          internalHomRightModStrength_hom]
        -- Identify the opposite-module map with its concrete unmopped tensor carrier.
        change (λ_ (R.obj n)).hom = internalHomTensorStrength adj (𝟙_ C) n ≫ R.map (λₗ n).hom
        exact (internalHomTensorStrength_unit adj n).symm }

/-- The lax right-module lineator is the canonical lifted tensor comparison. -/
theorem internalHomRightModLaxLeftLinear_μₗ (X : C) (n : M) :
    letI := internalEndMonObj adj
    letI := Mod.rightModLeftAction (C := C) (A := R.obj m)
    letI := internalHomRightModLaxLeftLinear adj
    Functor.LaxLeftLinear.μₗ (internalHomRightModFunctor adj) X n =
      internalHomRightModStrength adj X n := by rfl

/-- With a right dual of the tensor factor, the lifted tensor comparison
is an isomorphism of right modules. -/
noncomputable def internalHomRightModStrengthIso (X : C) [HasRightDual X] (n : M) :
    letI := internalEndMonObj adj
    letI := Mod.rightModLeftAction (C := C) (A := R.obj m)
    X ⊙ₗ (internalHomRightModFunctor adj).obj n ≅
      (internalHomRightModFunctor adj).obj (X ⊙ₗ n) := by
  letI := internalEndMonObj adj
  letI := Mod.rightModLeftAction (C := C) (A := R.obj m)
  have h : (internalHomRightModStrength adj X n).hom =
      (internalHomTensorStrength adj X n).mop := by
    apply Quiver.Hom.unmop_inj
    exact internalHomRightModStrength_hom adj X n
  haveI : IsIso (internalHomRightModStrength adj X n).hom := by
    rw [h]
    infer_instance
  exact Mod.mkIso (asIso (internalHomRightModStrength adj X n).hom)
    (internalHomRightModStrength adj X n).isModHom.smul_hom

/-- The lifted strength isomorphism has the lifted tensor comparison as its forward map. -/
@[simp] theorem internalHomRightModStrengthIso_hom (X : C) [HasRightDual X]
    (n : M) :
    letI := internalEndMonObj adj
    letI := Mod.rightModLeftAction (C := C) (A := R.obj m)
    (internalHomRightModStrengthIso adj X n).hom = internalHomRightModStrength adj X n := by
  let _ := internalEndMonObj adj
  let _ := Mod.rightModLeftAction (C := C) (A := R.obj m)
  apply Mod.hom_ext
  simp only [internalHomRightModStrengthIso, Mod.mkIso_hom_hom, asIso_hom]

instance internalHomRightModStrength_isIso (X : C) [HasRightDual X] (n : M) :
    letI := internalEndMonObj adj
    letI := Mod.rightModLeftAction (C := C) (A := R.obj m)
    IsIso (internalHomRightModStrength adj X n) := by
  let _ := internalEndMonObj adj
  let _ := Mod.rightModLeftAction (C := C) (A := R.obj m)
  rw [← internalHomRightModStrengthIso_hom]
  infer_instance

/-- The right-module-valued internal Hom is left-linear under right rigidity. -/
@[instance_reducible] noncomputable def internalHomRightModLeftLinear [RightRigidCategory C] :
    letI := internalEndMonObj adj
    letI := Mod.rightModLeftAction (C := C) (A := R.obj m)
    (internalHomRightModFunctor adj).LeftLinear C := by
  letI := internalEndMonObj adj
  letI := Mod.rightModLeftAction (C := C) (A := R.obj m)
  letI := internalHomRightModLaxLeftLinear adj
  haveI (X : C) (n : M) :
      IsIso (Functor.LaxLeftLinear.μₗ (internalHomRightModFunctor adj) X n) := by
    rw [internalHomRightModLaxLeftLinear_μₗ]
    infer_instance
  exact Functor.LeftLinear.ofLaxLeftLinear (internalHomRightModFunctor adj)

/-- The inverse right-module lineator is the inverse of the lifted tensor comparison. -/
theorem internalHomRightModLeftLinear_δₗ [RightRigidCategory C] (X : C) (n : M) :
    letI := internalEndMonObj adj
    letI := Mod.rightModLeftAction (C := C) (A := R.obj m)
    letI := internalHomRightModLeftLinear adj
    Functor.OplaxLeftLinear.δₗ (internalHomRightModFunctor adj) X n =
      inv (internalHomRightModStrength adj X n) := by
  let _ := internalEndMonObj adj
  let _ := Mod.rightModLeftAction (C := C) (A := R.obj m)
  unfold internalHomRightModLeftLinear
  rw [Functor.LeftLinear.ofLaxLeftLinear_δₗ]
  let _ := internalHomRightModLaxLeftLinear adj
  have : IsIso (Functor.LaxLeftLinear.μₗ (internalHomRightModFunctor adj) X n) := by
    rw [internalHomRightModLaxLeftLinear_μₗ]
    infer_instance
  apply IsIso.inv_eq_of_hom_inv_id
  rw [internalHomRightModLaxLeftLinear_μₗ, IsIso.hom_inv_id]

/-- The forward right-module lineator is the lifted canonical tensor comparison. -/
theorem internalHomRightModLeftLinear_μₗ [RightRigidCategory C] (X : C) (n : M) :
    letI := internalEndMonObj adj
    letI := Mod.rightModLeftAction (C := C) (A := R.obj m)
    letI := internalHomRightModLeftLinear adj
    Functor.LaxLeftLinear.μₗ (internalHomRightModFunctor adj) X n =
      internalHomRightModStrength adj X n := by
  let _ := internalEndMonObj adj
  let _ := Mod.rightModLeftAction (C := C) (A := R.obj m)
  let _ := internalHomRightModLeftLinear adj
  apply (cancel_mono (inv (internalHomRightModStrength adj X n))).mp
  rw [← internalHomRightModLeftLinear_δₗ, Functor.LeftLinear.μₗ_comp_δₗ,
    internalHomRightModLeftLinear_δₗ, IsIso.hom_inv_id]

/-- The underlying forward lineator is the canonical internal-Hom tensor strength. -/
theorem internalHomRightModLeftLinear_μₗ_hom [RightRigidCategory C] (X : C) (n : M) :
    letI := internalEndMonObj adj
    letI := Mod.rightModLeftAction (C := C) (A := R.obj m)
    letI := internalHomRightModLeftLinear adj
    (Functor.LaxLeftLinear.μₗ (internalHomRightModFunctor adj) X n).hom.unmop =
      internalHomTensorStrength adj X n := by
  rw [internalHomRightModLeftLinear_μₗ, internalHomRightModStrength_hom]

end CategoryTheory.MonoidalCategory.MonoidalLeftAction
