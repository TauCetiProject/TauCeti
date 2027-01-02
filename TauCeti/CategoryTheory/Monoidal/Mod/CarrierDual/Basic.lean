/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Mod.Action
public import TauCeti.CategoryTheory.Monoidal.Opposite.Rigid
public import TauCeti.CategoryTheory.Monoidal.Rigid.MixedDualFunctor

/-!
# Dual carriers of internal modules

Right duals turn left internal modules into right internal modules over the same monoid.
The action is characterized by evaluation, with no braiding assumption.

## References

* C. Douglas, C. Schommer-Pries and N. Snyder, *The balanced tensor product of module
  categories*, Definition 1.11 and Remark 3.5.
* The formal models for the module-level mixed-dual unit, counit and equivalence are
  `TauCeti.leftDualEquivalence` and `TauCeti.rightDualEquivalence` in
  `TauCeti/CategoryTheory/Monoidal/Rigid/Autoequivalence.lean`.
-/

public section

open CategoryTheory MonoidalCategory MonoidalOpposite Opposite MonObj MonoidalLeftAction

universe v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- The mixed right-left comparison respects the native left-dual tensor comparison. -/
theorem rightDualLeftDualIso_leftDualTensorIso_hom (X Y : C) :
    let : HasRightDual (ᘁX : C) := RightRigidCategory.rightDual (ᘁX : C)
    let : HasRightDual (ᘁY : C) := RightRigidCategory.rightDual (ᘁY : C)
    let : HasRightDual (ᘁ(X ⊗ Y) : C) := RightRigidCategory.rightDual (ᘁ(X ⊗ Y) : C)
    let : HasRightDual ((ᘁY : C) ⊗ (ᘁX : C)) := RightRigidCategory.rightDual _
    (leftDualTensorIso X Y).homᘁ ≫ (rightDualLeftDualIso C).hom.app (X ⊗ Y) =
      (rightDualTensorIso (ᘁY : C) (ᘁX : C)).hom ≫
        ((rightDualLeftDualIso C).hom.app X ⊗ₘ (rightDualLeftDualIso C).hom.app Y) := by
  let : HasRightDual (ᘁX : C) := RightRigidCategory.rightDual (ᘁX : C)
  let : HasRightDual (ᘁY : C) := RightRigidCategory.rightDual (ᘁY : C)
  let : HasRightDual (ᘁ(X ⊗ Y) : C) := RightRigidCategory.rightDual (ᘁ(X ⊗ Y) : C)
  let : HasRightDual ((ᘁY : C) ⊗ (ᘁX : C)) := RightRigidCategory.rightDual _
  have hμ : Functor.LaxMonoidal.μ (rightDualLeftDualFunctor C) X Y =
      (rightDualTensorIso (ᘁY : C) (ᘁX : C)).inv ≫ (leftDualTensorIso X Y).homᘁ := by
    rw [rightDualLeftDualFunctor_μ]
    simp only [rightDualTensorIso, ExactPairing.rightDualIso_inv,
      rightAdjointMate_eq_rightMate, ← ExactPairing.comp_rightMate, Category.comp_id]
    rfl
  have hm := NatTrans.IsMonoidal.tensor (τ := (rightDualLeftDualIso C).hom) X Y
  rw [hμ, Functor.LaxMonoidal.id_μ, Category.comp_id] at hm
  simp only [rightDualLeftDualIso_hom_app] at hm
  -- Normalize the composite functor objects to the same chosen duals before reassociation.
  change ((rightDualTensorIso (ᘁY : C) (ᘁX : C)).inv ≫
    (leftDualTensorIso X Y).homᘁ) ≫
      (rightDualIso (RightRigidCategory.rightDual (ᘁ(X ⊗ Y) : C)).exact
        (LeftRigidCategory.leftDual (X ⊗ Y)).exact).hom =
    (rightDualIso (RightRigidCategory.rightDual (ᘁX : C)).exact
        (LeftRigidCategory.leftDual X).exact).hom ⊗ₘ
      (rightDualIso (RightRigidCategory.rightDual (ᘁY : C)).exact
        (LeftRigidCategory.leftDual Y).exact).hom at hm
  rw [Category.assoc] at hm
  simpa only [rightDualLeftDualIso_hom_app] using
    (Iso.inv_comp_eq (rightDualTensorIso (ᘁY : C) (ᘁX : C))).mp hm

/-- The mixed right-left comparison respects the native left-dual unit comparison. -/
theorem rightDualLeftDualIso_leftDualUnitIso_hom :
    let : HasLeftDual (𝟙_ C) := LeftRigidCategory.leftDual (𝟙_ C)
    let : HasRightDual (ᘁ(𝟙_ C) : C) := RightRigidCategory.rightDual (ᘁ(𝟙_ C) : C)
    let : HasRightDual (𝟙_ C) := RightRigidCategory.rightDual (𝟙_ C)
    (leftDualUnitIso C).homᘁ ≫ (rightDualLeftDualIso C).hom.app (𝟙_ C) =
      (rightDualUnitIso C).hom := by
  let : HasLeftDual (𝟙_ C) := LeftRigidCategory.leftDual (𝟙_ C)
  let : HasRightDual (ᘁ(𝟙_ C) : C) := RightRigidCategory.rightDual (ᘁ(𝟙_ C) : C)
  let : HasRightDual (𝟙_ C) := RightRigidCategory.rightDual (𝟙_ C)
  have hε : Functor.LaxMonoidal.ε (rightDualLeftDualFunctor C) =
      (rightDualUnitIso C).inv ≫ (leftDualUnitIso C).homᘁ := by
    rw [rightDualLeftDualFunctor_ε, rightDualUnitIso_inv, leftDualUnitIso_hom,
      rightAdjointMate_eq_rightMate, ExactPairing.rightDualIso_inv,
      ← ExactPairing.comp_rightMate, Category.comp_id]
  have hu := NatTrans.IsMonoidal.unit (τ := (rightDualLeftDualIso C).hom)
  rw [hε, Functor.LaxMonoidal.id_ε] at hu
  simp only [rightDualLeftDualIso_hom_app] at hu
  -- Normalize the composite functor unit to the chosen dual used by the unit comparison.
  change ((rightDualUnitIso C).inv ≫ (leftDualUnitIso C).homᘁ) ≫
    (rightDualIso (RightRigidCategory.rightDual (ᘁ(𝟙_ C) : C)).exact
      (LeftRigidCategory.leftDual (𝟙_ C)).exact).hom = 𝟙 (𝟙_ C) at hu
  rw [Category.assoc] at hu
  simpa only [rightDualLeftDualIso_hom_app] using (Iso.inv_comp_eq_id (rightDualUnitIso C)).mp hu

end TauCeti

namespace CategoryTheory.Mod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C} [MonObj A]

/-- Transpose the left action through the evaluation of the right dual of the carrier. -/
def rightDualSmul (M : Mod C A) [HasRightDual M.X] : M.Xᘁ ⊗ A ⟶ M.Xᘁ :=
  tensorRightHomEquiv (M.Xᘁ ⊗ A) M.X M.Xᘁ (𝟙_ C)
    ((α_ M.Xᘁ A M.X).hom ≫ M.Xᘁ ◁ M.mod.smul ≫ ε_ M.X M.Xᘁ) ≫ (λ_ M.Xᘁ).hom

/-- Evaluation characterizes the transposed action. -/
@[reassoc]
theorem rightDualSmul_evaluation (M : Mod C A) [HasRightDual M.X] :
    rightDualSmul M ▷ M.X ≫ ε_ M.X M.Xᘁ =
      (α_ M.Xᘁ A M.X).hom ≫ M.Xᘁ ◁ M.mod.smul ≫ ε_ M.X M.Xᘁ := by
  apply (tensorRightHomEquiv (M.Xᘁ ⊗ A) M.X M.Xᘁ (𝟙_ C)).injective
  rw [tensorRightHomEquiv_whiskerRight_comp_evaluation]
  simp [rightDualSmul, Category.assoc]

/-- The right unit law for the transposed action follows from the original left unit law. -/
@[reassoc (attr := simp)]
theorem rightDualSmul_one (M : Mod C A) [HasRightDual M.X] :
    M.Xᘁ ◁ η[A] ≫ rightDualSmul M = (ρ_ M.Xᘁ).hom := by
  apply ExactPairing.rightHom_ext (X := M.X)
  rw [comp_whiskerRight, Category.assoc, rightDualSmul_evaluation]
  calc
    _ = (α_ M.Xᘁ (𝟙_ C) M.X).hom ≫
        M.Xᘁ ◁ (η[A] ▷ M.X ≫ M.mod.smul) ≫ ε_ M.X M.Xᘁ := by
      simp only [whiskerLeft_comp, associator_naturality_middle_assoc, Category.assoc]
    _ = (α_ M.Xᘁ (𝟙_ C) M.X).hom ≫
        M.Xᘁ ◁ (λ_ M.X).hom ≫ ε_ M.X M.Xᘁ := by
      rw [ModObj.one_smul_self]
    _ = _ := by monoidal

/-- The right multiplication law for the transposed action follows from left associativity. -/
@[reassoc (attr := simp)]
theorem rightDualSmul_mul (M : Mod C A) [HasRightDual M.X] :
    M.Xᘁ ◁ μ[A] ≫ rightDualSmul M =
      (α_ M.Xᘁ A A).inv ≫ rightDualSmul M ▷ A ≫ rightDualSmul M := by
  apply ExactPairing.rightHom_ext (X := M.X)
  simp only [comp_whiskerRight, Category.assoc]
  rw [rightDualSmul_evaluation]
  calc
    _ = (α_ M.Xᘁ (A ⊗ A) M.X).hom ≫
        M.Xᘁ ◁ (μ[A] ▷ M.X ≫ M.mod.smul) ≫ ε_ M.X M.Xᘁ := by
      simp only [whiskerLeft_comp, associator_naturality_middle_assoc, Category.assoc]
    _ = (α_ M.Xᘁ (A ⊗ A) M.X).hom ≫
        M.Xᘁ ◁ ((α_ A A M.X).hom ≫ A ◁ M.mod.smul ≫ M.mod.smul) ≫
          ε_ M.X M.Xᘁ := by rw [ModObj.mul_smul_self]
    _ = (α_ M.Xᘁ A A).inv ▷ M.X ≫
        (α_ (M.Xᘁ ⊗ A) A M.X).hom ≫
        (M.Xᘁ ⊗ A) ◁ M.mod.smul ≫ rightDualSmul M ▷ M.X ≫ ε_ M.X M.Xᘁ := by
      rw [rightDualSmul_evaluation]
      simp only [whiskerLeft_comp, Category.assoc]
      monoidal
    _ = _ := by rw [whisker_exchange_assoc, ← associator_naturality_left_assoc]

/-- The right dual carrier, with the transposed action, is a right module over the same monoid. -/
abbrev rightDual (M : Mod C A) [HasRightDual M.X] : Mod Cᴹᵒᵖ (mop A) where
  X := mop M.Xᘁ
  mod :=
    { smul := (rightDualSmul M).mop
      one_smul := by
        apply Quiver.Hom.unmop_inj
        exact rightDualSmul_one M
      mul_smul := by
        apply Quiver.Hom.unmop_inj
        exact rightDualSmul_mul M }

/-- The underlying action of the right-dual module is the transposed action. -/
@[simp]
theorem rightDual_smul (M : Mod C A) [HasRightDual M.X] :
    (rightDual M).mod.smul.unmop = rightDualSmul M := rfl

/-- Right adjoint mates of left-linear maps are right-linear. -/
theorem rightDualSmul_hom {M N : Mod C A} [HasRightDual M.X] [HasRightDual N.X]
    (f : M ⟶ N) :
    rightDualSmul N ≫ f.homᘁ = f.homᘁ ▷ A ≫ rightDualSmul M := by
  have hf : M.mod.smul ≫ f.hom = A ◁ f.hom ≫ N.mod.smul := f.isModHom.smul_hom
  apply ExactPairing.rightHom_ext (X := M.X)
  simp only [comp_whiskerRight, Category.assoc]
  rw [rightAdjointMate_comp_evaluation, rightDualSmul_evaluation]
  calc
    _ = (α_ N.Xᘁ A M.X).hom ≫
        N.Xᘁ ◁ (A ◁ f.hom ≫ N.mod.smul) ≫ ε_ N.X N.Xᘁ := by
      rw [← whisker_exchange_assoc]
      rw [rightDualSmul_evaluation]
      simp only [associator_naturality_right_assoc, whiskerLeft_comp, Category.assoc]
    _ = (α_ N.Xᘁ A M.X).hom ≫
        N.Xᘁ ◁ (M.mod.smul ≫ f.hom) ≫ ε_ N.X N.Xᘁ := by
      rw [← hf]
    _ = _ := by
      simp only [whiskerLeft_comp, Category.assoc]
      rw [← rightAdjointMate_comp_evaluation, whisker_exchange_assoc,
        ← associator_naturality_left_assoc]

section RightRigid

variable [RightRigidCategory C]

/-- The contravariant right-dual functor on internal modules. -/
noncomputable abbrev carrierRightDual : (Mod C A)ᵒᵖ ⥤ Mod Cᴹᵒᵖ (mop A) where
  obj M := rightDual M.unop
  map {M N} f := Hom.mk' (f.unop.homᘁ).mop (by
    apply Quiver.Hom.unmop_inj
    exact rightDualSmul_hom f.unop)
  map_id M := by
    apply hom_ext
    apply Quiver.Hom.unmop_inj
    exact rightAdjointMate_id
  map_comp f g := by
    apply hom_ext
    apply Quiver.Hom.unmop_inj
    exact comp_rightAdjointMate

/-- The carrier of the contravariant functor is the chosen right dual. -/
@[simp]
theorem carrierRightDual_obj_X (M : (Mod C A)ᵒᵖ) :
    (carrierRightDual.obj M).X = mop M.unop.Xᘁ := rfl

/-- The contravariant functor takes right adjoint mates on underlying morphisms. -/
@[simp]
theorem carrierRightDual_map_hom {M N : (Mod C A)ᵒᵖ} (f : M ⟶ N) :
    (carrierRightDual.map f).hom = (f.unop.homᘁ).mop := rfl

end RightRigid

/-- Transpose a right action using the left dual of its carrier. -/
def leftDualSmul (N : Mod Cᴹᵒᵖ (mop A)) [HasLeftDual N.X.unmop] :
    A ⊗ (ᘁN.X.unmop : C) ⟶ ᘁN.X.unmop :=
  (rightDualSmul N).unmop

/-- The reflected action is characterized by the left-dual evaluation. -/
@[reassoc]
theorem leftDualSmul_evaluation (N : Mod Cᴹᵒᵖ (mop A)) [HasLeftDual N.X.unmop] :
    N.X.unmop ◁ leftDualSmul N ≫ ε_ (ᘁN.X.unmop) N.X.unmop =
      (α_ N.X.unmop A (ᘁN.X.unmop)).inv ≫ N.mod.smul.unmop ▷ (ᘁN.X.unmop) ≫
        ε_ (ᘁN.X.unmop) N.X.unmop := by
  have h := congrArg Quiver.Hom.unmop (rightDualSmul_evaluation N)
  -- Unwrap the monoidal-opposite carrier and tensor operations to the chosen left dual.
  change N.X.unmop ◁ leftDualSmul N ≫ ε_ (ᘁN.X.unmop) N.X.unmop =
      (α_ N.X.unmop A (ᘁN.X.unmop)).inv ≫ N.mod.smul.unmop ▷ (ᘁN.X.unmop) ≫
        ε_ (ᘁN.X.unmop) N.X.unmop at h
  exact h

/-- The reflected action satisfies the left unit law. -/
@[reassoc (attr := simp)]
theorem leftDualSmul_one (N : Mod Cᴹᵒᵖ (mop A)) [HasLeftDual N.X.unmop] :
    η[A] ▷ (ᘁN.X.unmop) ≫ leftDualSmul N = (λ_ (ᘁN.X.unmop : C)).hom := by
  have h := congrArg Quiver.Hom.unmop (rightDualSmul_one N)
  -- Unwrap the monoidal-opposite carrier and tensor operations to the chosen left dual.
  change η[A] ▷ (ᘁN.X.unmop) ≫ leftDualSmul N = (λ_ (ᘁN.X.unmop : C)).hom at h
  exact h

/-- The reflected action satisfies the left multiplication law. -/
@[reassoc (attr := simp)]
theorem leftDualSmul_mul (N : Mod Cᴹᵒᵖ (mop A)) [HasLeftDual N.X.unmop] :
    μ[A] ▷ (ᘁN.X.unmop) ≫ leftDualSmul N =
      (α_ A A (ᘁN.X.unmop)).hom ≫ A ◁ leftDualSmul N ≫ leftDualSmul N := by
  have h := congrArg Quiver.Hom.unmop (rightDualSmul_mul N)
  -- Unwrap the monoidal-opposite carrier and tensor operations to the chosen left dual.
  change μ[A] ▷ (ᘁN.X.unmop) ≫ leftDualSmul N =
      (α_ A A (ᘁN.X.unmop)).hom ≫ A ◁ leftDualSmul N ≫ leftDualSmul N at h
  exact h

/-- The left dual of a right internal module, with the reflected action. -/
abbrev leftDual (N : Mod Cᴹᵒᵖ (mop A)) [HasLeftDual N.X.unmop] : Mod C A where
  X := ᘁN.X.unmop
  mod :=
    { smul := leftDualSmul N
      one_smul := leftDualSmul_one N
      mul_smul := leftDualSmul_mul N }

/-- The action of the reflected module is the reflected transposed action. -/
@[simp]
theorem leftDual_smul (N : Mod Cᴹᵒᵖ (mop A)) [HasLeftDual N.X.unmop] :
    (leftDual N).mod.smul = leftDualSmul N := rfl

/-- Left adjoint mates of right-linear maps are left-linear for the reflected action. -/
theorem leftDualSmul_hom {M N : Mod Cᴹᵒᵖ (mop A)}
    [HasLeftDual M.X.unmop] [HasLeftDual N.X.unmop] (f : M ⟶ N) :
    leftDualSmul N ≫ (ᘁf.hom.unmop) = A ◁ (ᘁf.hom.unmop) ≫ leftDualSmul M := by
  simpa [leftDualSmul] using congrArg Quiver.Hom.unmop (rightDualSmul_hom f)

section LeftRigid

variable [LeftRigidCategory C]

/-- The reflected contravariant left-dual functor on right internal modules. -/
noncomputable abbrev carrierLeftDual : (Mod Cᴹᵒᵖ (mop A))ᵒᵖ ⥤ Mod C A where
  obj N := leftDual N.unop
  map f := Hom.mk' (ᘁf.unop.hom.unmop) (leftDualSmul_hom f.unop)
  map_id N := by
    apply hom_ext
    exact leftAdjointMate_id
  map_comp f g := by
    apply hom_ext
    exact comp_leftAdjointMate

/-- The reflected functor has the chosen left dual as its carrier. -/
@[simp]
theorem carrierLeftDual_obj_X (N : (Mod Cᴹᵒᵖ (mop A))ᵒᵖ) :
    (carrierLeftDual.obj N).X = ᘁN.unop.X.unmop := rfl

/-- The reflected functor takes left adjoint mates on underlying morphisms. -/
@[simp]
theorem carrierLeftDual_map_hom {M N : (Mod Cᴹᵒᵖ (mop A))ᵒᵖ} (f : M ⟶ N) :
    (carrierLeftDual.map f).hom = ᘁf.unop.hom.unmop := rfl

end LeftRigid

/-- The mixed-dual comparison is equivariant for the reconstructed left action. -/
theorem leftDual_rightDual_smul (M : Mod C A) [HasRightDual M.X]
    [HasLeftDual M.Xᘁ] :
    (leftDual (rightDual M)).mod.smul ≫
        (leftDualIso (HasLeftDual.exact (Y := M.Xᘁ)) (HasRightDual.exact (X := M.X))).hom =
      A ◁ (leftDualIso (HasLeftDual.exact (Y := M.Xᘁ))
        (HasRightDual.exact (X := M.X))).hom ≫ M.mod.smul := by
  let e := leftDualIso (HasLeftDual.exact (Y := M.Xᘁ)) (HasRightDual.exact (X := M.X))
  have he : M.Xᘁ ◁ e.hom ≫ ε_ M.X M.Xᘁ = ε_ (ᘁM.Xᘁ) M.Xᘁ :=
    ExactPairing.whiskerLeft_leftDualIso_hom_evaluation _ _
  apply ExactPairing.leftDualHom_ext (Y := M.Xᘁ)
  -- Normalize the chosen dual carrier and the module action before evaluation.
  change M.Xᘁ ◁ (leftDualSmul (rightDual M) ≫ e.hom) ≫ ε_ M.X M.Xᘁ =
    M.Xᘁ ◁ (A ◁ e.hom ≫ M.mod.smul) ≫ ε_ M.X M.Xᘁ
  rw [whiskerLeft_comp, Category.assoc, he, leftDualSmul_evaluation (rightDual M)]
  -- The right-dual module action is `rightDualSmul M` by `rightDual_smul`.
  change (α_ M.Xᘁ A (ᘁM.Xᘁ)).inv ≫ rightDualSmul M ▷ (ᘁM.Xᘁ) ≫
    ε_ (ᘁM.Xᘁ) M.Xᘁ = _
  rw [← he, ← whisker_exchange_assoc, ← associator_inv_naturality_right_assoc,
    rightDualSmul_evaluation]
  simp only [whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc]

/-- The canonical mixed-dual comparison lifts to an isomorphism of left internal modules. -/
def leftDualRightDualModuleIso (M : Mod C A) [HasRightDual M.X] [HasLeftDual M.Xᘁ] :
    leftDual (rightDual M) ≅ M :=
  mkIso (leftDualIso (HasLeftDual.exact (Y := M.Xᘁ)) (HasRightDual.exact (X := M.X)))
    (leftDual_rightDual_smul M)

/-- The left-module comparison has the native mixed-dual carrier map. -/
@[simp]
theorem leftDualRightDualModuleIso_hom_hom (M : Mod C A) [HasRightDual M.X]
    [HasLeftDual M.Xᘁ] :
    (leftDualRightDualModuleIso M).hom.hom =
      (leftDualIso (HasLeftDual.exact (Y := M.Xᘁ))
        (HasRightDual.exact (X := M.X))).hom := by
  simp only [leftDualRightDualModuleIso, mkIso_hom_hom]

/-- The inverse left-module comparison has the native inverse carrier map. -/
@[simp]
theorem leftDualRightDualModuleIso_inv_hom (M : Mod C A) [HasRightDual M.X]
    [HasLeftDual M.Xᘁ] :
    (leftDualRightDualModuleIso M).inv.hom =
      (leftDualIso (HasLeftDual.exact (Y := M.Xᘁ))
        (HasRightDual.exact (X := M.X))).inv := by
  simp only [leftDualRightDualModuleIso, mkIso_inv_hom]

/-- The mixed-dual comparison is equivariant for the reconstructed right action. -/
theorem rightDual_leftDual_smul (N : Mod Cᴹᵒᵖ (mop A)) [HasLeftDual N.X.unmop]
    [HasRightDual (ᘁN.X.unmop : C)] :
    (rightDual (leftDual N)).mod.smul.unmop ≫
        (rightDualIso (HasRightDual.exact (X := (ᘁN.X.unmop : C)))
          (HasLeftDual.exact (Y := N.X.unmop))).hom =
      (rightDualIso (HasRightDual.exact (X := (ᘁN.X.unmop : C)))
        (HasLeftDual.exact (Y := N.X.unmop))).hom ▷ A ≫ N.mod.smul.unmop := by
  have h := congrArg Quiver.Hom.unmop (leftDual_rightDual_smul N)
  -- Unwrap both opposite dual carriers and their canonical comparison to the right module.
  change (rightDual (leftDual N)).mod.smul.unmop ≫
        (rightDualIso (HasRightDual.exact (X := (ᘁN.X.unmop : C)))
          (HasLeftDual.exact (Y := N.X.unmop))).hom =
      (rightDualIso (HasRightDual.exact (X := (ᘁN.X.unmop : C)))
        (HasLeftDual.exact (Y := N.X.unmop))).hom ▷ A ≫ N.mod.smul.unmop at h
  exact h

/-- The canonical mixed-dual comparison lifts to an isomorphism of right internal modules. -/
def rightDualLeftDualModuleIso (N : Mod Cᴹᵒᵖ (mop A)) [HasLeftDual N.X.unmop]
    [HasRightDual (ᘁN.X.unmop : C)] : rightDual (leftDual N) ≅ N :=
  mkIso (Iso.mop (rightDualIso (HasRightDual.exact (X := (ᘁN.X.unmop : C)))
    (HasLeftDual.exact (Y := N.X.unmop))))
    (Quiver.Hom.unmop_inj (rightDual_leftDual_smul N))

/-- The right-module comparison has the native mixed-dual carrier map. -/
@[simp]
theorem rightDualLeftDualModuleIso_hom_hom_unmop (N : Mod Cᴹᵒᵖ (mop A))
    [HasLeftDual N.X.unmop] [HasRightDual (ᘁN.X.unmop : C)] :
    (rightDualLeftDualModuleIso N).hom.hom.unmop =
      (rightDualIso (HasRightDual.exact (X := (ᘁN.X.unmop : C)))
        (HasLeftDual.exact (Y := N.X.unmop))).hom := by
  simp only [rightDualLeftDualModuleIso, mkIso_hom_hom]
  rfl

/-- The inverse right-module comparison has the native inverse carrier map. -/
@[simp]
theorem rightDualLeftDualModuleIso_inv_hom_unmop (N : Mod Cᴹᵒᵖ (mop A))
    [HasLeftDual N.X.unmop] [HasRightDual (ᘁN.X.unmop : C)] :
    (rightDualLeftDualModuleIso N).inv.hom.unmop =
      (rightDualIso (HasRightDual.exact (X := (ᘁN.X.unmop : C)))
        (HasLeftDual.exact (Y := N.X.unmop))).inv := by
  simp only [rightDualLeftDualModuleIso, mkIso_inv_hom]
  rfl

section Rigid

variable [RigidCategory C]

/-- The equivariant mixed-dual unit of the carrier-dual equivalence. -/
noncomputable def carrierDualUnit : 𝟭 (Mod C A)ᵒᵖ ≅
    carrierRightDual ⋙ carrierLeftDual.rightOp :=
  NatIso.ofComponents
    (fun M => (@leftDualRightDualModuleIso C _ _ A _ M.unop
      (RightRigidCategory.rightDual M.unop.X)
      (LeftRigidCategory.leftDual M.unop.Xᘁ)).op)
    (fun {M N} f => by
      apply Quiver.Hom.unop_inj
      apply hom_ext
      have h := (TauCeti.leftDualRightDualIso C).hom.naturality f.unop.hom
      rw [TauCeti.leftDualRightDualFunctor_map, TauCeti.leftDualRightDualIso_hom_app,
        TauCeti.leftDualRightDualIso_hom_app,
        ← @TauCeti.leftAdjointMate_eq_leftMate C _ _ _ _
          (LeftRigidCategory.leftDual _) (LeftRigidCategory.leftDual _)] at h
      dsimp [carrierRightDual, carrierLeftDual, Functor.rightOp, leftDualRightDualModuleIso]
      simp only [Iso.op_hom, Quiver.Hom.unop_op, mkIso_hom_hom]
      exact h.symm)

/-- The equivariant mixed-dual counit of the carrier-dual equivalence. -/
noncomputable def carrierDualCounit :
    carrierLeftDual.rightOp ⋙ carrierRightDual ≅ 𝟭 (Mod Cᴹᵒᵖ (mop A)) :=
  NatIso.ofComponents
    (fun N => @rightDualLeftDualModuleIso C _ _ A _ N
      (LeftRigidCategory.leftDual N.X.unmop)
      (RightRigidCategory.rightDual (ᘁN.X.unmop : C)))
    (fun {M N} f => by
      apply hom_ext
      apply Quiver.Hom.unmop_inj
      have h := (TauCeti.rightDualLeftDualIso C).hom.naturality f.hom.unmop
      rw [TauCeti.rightDualLeftDualFunctor_map, TauCeti.rightDualLeftDualIso_hom_app,
        TauCeti.rightDualLeftDualIso_hom_app,
        ← @TauCeti.rightAdjointMate_eq_rightMate C _ _ _ _
          (RightRigidCategory.rightDual _) (RightRigidCategory.rightDual _)] at h
      dsimp [carrierRightDual, carrierLeftDual, Functor.rightOp, rightDualLeftDualModuleIso]
      simp only [mkIso_hom_hom]
      exact h)

/-- The unit's carrier map is the native mixed left-right dual comparison. -/
@[simp]
theorem carrierDualUnit_hom_app_unop_hom (M : (Mod C A)ᵒᵖ) :
    ((carrierDualUnit (C := C) (A := A)).hom.app M).unop.hom =
      (leftDualIso (LeftRigidCategory.leftDual M.unop.Xᘁ).exact
        (RightRigidCategory.rightDual M.unop.X).exact).hom := by
  dsimp [carrierDualUnit, NatIso.ofComponents]
  simp only [leftDualRightDualModuleIso, Iso.op_hom, Quiver.Hom.unop_op, mkIso_hom_hom]

/-- The counit's carrier map is the native mixed right-left dual comparison. -/
@[simp]
theorem carrierDualCounit_hom_app_hom_unmop (N : Mod Cᴹᵒᵖ (mop A)) :
    ((carrierDualCounit (C := C) (A := A)).hom.app N).hom.unmop =
      (rightDualIso (RightRigidCategory.rightDual (ᘁN.X.unmop : C)).exact
        (LeftRigidCategory.leftDual N.X.unmop).exact).hom := by
  dsimp [carrierDualCounit, NatIso.ofComponents]
  simp only [rightDualLeftDualModuleIso, mkIso_hom_hom]
  rfl

/-- The inverse unit's carrier is the native inverse mixed left-right comparison. -/
@[simp]
theorem carrierDualUnit_inv_app_unop_hom (M : (Mod C A)ᵒᵖ) :
    ((carrierDualUnit (C := C) (A := A)).inv.app M).unop.hom =
      (leftDualIso (LeftRigidCategory.leftDual M.unop.Xᘁ).exact
        (RightRigidCategory.rightDual M.unop.X).exact).inv := by
  dsimp [carrierDualUnit, NatIso.ofComponents]
  simp only [leftDualRightDualModuleIso, Iso.op_inv, Quiver.Hom.unop_op, mkIso_inv_hom]

/-- The inverse counit's carrier is the native inverse mixed right-left comparison. -/
@[simp]
theorem carrierDualCounit_inv_app_hom_unmop (N : Mod Cᴹᵒᵖ (mop A)) :
    ((carrierDualCounit (C := C) (A := A)).inv.app N).hom.unmop =
      (rightDualIso (RightRigidCategory.rightDual (ᘁN.X.unmop : C)).exact
        (LeftRigidCategory.leftDual N.X.unmop).exact).inv := by
  dsimp [carrierDualCounit, NatIso.ofComponents]
  simp only [rightDualLeftDualModuleIso, mkIso_inv_hom]
  rfl

/-- Opposite left internal modules are equivalent to right internal modules over the same
monoid, using right duals and the reflected left-dual inverse. -/
-- Exposed so the dependent types of its unit and counit projections reduce.
@[expose]
noncomputable def carrierDualEquivalence : (Mod C A)ᵒᵖ ≌ Mod Cᴹᵒᵖ (mop A) where
  functor := carrierRightDual
  inverse := carrierLeftDual.rightOp
  unitIso := carrierDualUnit
  counitIso := carrierDualCounit
  functor_unitIso_comp M := by
    apply hom_ext
    apply Quiver.Hom.unmop_inj
    simp only [Mod.comp_hom', Hom.mk'_hom, unmop_comp,
      Quiver.Hom.unmop_mop, carrierDualUnit_hom_app_unop_hom,
      carrierDualCounit_hom_app_hom_unmop, Mod.id_hom', unmop_id]
    rw [TauCeti.rightAdjointMate_eq_rightMate]
    have h := ExactPairing.rightMate_leftDualIso_inv
      (LeftRigidCategory.leftDual M.unop.Xᘁ).exact
      (RightRigidCategory.rightDual M.unop.X).exact
      (RightRigidCategory.rightDual ((LeftRigidCategory.leftDual M.unop.Xᘁ).leftDual)).exact
    rw [← h, ← ExactPairing.comp_rightMate, Iso.inv_hom_id, ExactPairing.rightMate_id]

/-- The carrier-dual equivalence uses the named right-dual functor. -/
@[simp]
theorem carrierDualEquivalence_functor :
    (carrierDualEquivalence (C := C) (A := A)).functor = carrierRightDual := rfl

/-- Its inverse uses the reflected left-dual functor. -/
@[simp]
theorem carrierDualEquivalence_inverse :
    (carrierDualEquivalence (C := C) (A := A)).inverse = carrierLeftDual.rightOp := rfl

/-- Its unit is the equivariant mixed-dual unit. -/
@[simp]
theorem carrierDualEquivalence_unitIso :
    (carrierDualEquivalence (C := C) (A := A)).unitIso = carrierDualUnit := rfl

/-- Its counit is the equivariant mixed-dual counit. -/
@[simp]
theorem carrierDualEquivalence_counitIso :
    (carrierDualEquivalence (C := C) (A := A)).counitIso = carrierDualCounit := rfl

end Rigid

section RightTensor

/-- The inverse tensor-dual comparison is equivariant when the monoid acts on the module
factor and the other tensor factor is arbitrary. -/
theorem rightDualTensor_smul (M : Mod C A) (K : C)
    [HasRightDual M.X] [HasRightDual K] [HasRightDual (M.X ⊗ K)] :
    ((α_ Kᘁ (M.Xᘁ : C) A).hom ≫ (Kᘁ : C) ◁ rightDualSmul M) ≫
        (rightDualTensorIso M.X K).inv =
      (rightDualTensorIso M.X K).inv ▷ A ≫ rightDualSmul ((tensorLeft M).obj K) := by
  apply ExactPairing.rightHom_ext (X := M.X ⊗ K)
  simp only [comp_whiskerRight, Category.assoc]
  rw [TauCeti.rightDualTensorIso_inv_whiskerRight_evaluation,
    rightDualSmul_evaluation ((tensorLeft M).obj K)]
  -- The tensor-left module carrier is `M.X ⊗ K`; normalize its evaluation type.
  change _ = (rightDualTensorIso M.X K).inv ▷ A ▷ (M.X ⊗ K) ≫
    (α_ (M.X ⊗ K)ᘁ A (M.X ⊗ K)).hom ≫
    (M.X ⊗ K)ᘁ ◁ ((tensorLeft M).obj K).mod.smul ≫ ε_ (M.X ⊗ K) (M.X ⊗ K)ᘁ
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    TauCeti.rightDualTensorIso_inv_whiskerRight_evaluation]
  simp only [tensorLeft_smul, whiskerLeft_comp, Category.assoc]
  calc
    _ = (α_ Kᘁ (M.Xᘁ : C) A).hom ▷ (M.X ⊗ K) ≫
        (α_ Kᘁ ((M.Xᘁ : C) ⊗ A) (M.X ⊗ K)).hom ≫
        (Kᘁ : C) ◁ (α_ ((M.Xᘁ : C) ⊗ A) M.X K).inv ≫
        (Kᘁ : C) ◁ ((rightDualSmul M ▷ M.X ≫ ε_ M.X M.Xᘁ) ▷ K) ≫
        (Kᘁ : C) ◁ (λ_ K).hom ≫ ε_ K Kᘁ := by
      rw [ExactPairing.tensor_evaluation_eq_comp]
      simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
      rw [associator_naturality_middle_assoc]
      slice_lhs 3 4 => rw [← whiskerLeft_comp, associator_inv_naturality_left]
      monoidal
    _ = _ := by
      rw [rightDualSmul_evaluation, ExactPairing.tensor_evaluation_eq_comp]
      simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
      monoidal

/-- The reversed tensor-dual comparison lifts to right internal modules using the native
left tensor action on right modules. -/
noncomputable def rightDualTensorModuleIso (M : Mod C A) (K : C)
    [HasRightDual M.X] [HasRightDual K] [HasRightDual (M.X ⊗ K)] :
    letI := rightModLeftAction (C := C) (A := A)
    rightDual ((tensorLeft M).obj K) ≅ Kᘁ ⊙ₗ rightDual M := by
  letI := rightModLeftAction (C := C) (A := A)
  exact (mkIso (M := Kᘁ ⊙ₗ rightDual M) (N := rightDual ((tensorLeft M).obj K))
    (rightDualTensorIso M.X K).symm.mop
    (by
      apply Quiver.Hom.unmop_inj
      simp only [unmop_comp, rightModLeftAction_actionObj_smul, rightDual_smul,
        selfLeftAction_actionHomRight, unmop_whiskerLeft]
      exact rightDualTensor_smul M K)).symm

/-- The lifted tensor comparison retains the native carrier map. -/
@[simp]
theorem rightDualTensorModuleIso_hom_hom_unmop (M : Mod C A) (K : C)
    [HasRightDual M.X] [HasRightDual K] [HasRightDual (M.X ⊗ K)] :
    letI := rightModLeftAction (C := C) (A := A)
    (rightDualTensorModuleIso M K).hom.hom.unmop = (rightDualTensorIso M.X K).hom := by
  simp only [rightDualTensorModuleIso, Iso.symm_hom, mkIso_inv_hom]
  rfl

/-- The lifted inverse tensor comparison retains the native inverse carrier map. -/
@[simp]
theorem rightDualTensorModuleIso_inv_hom_unmop (M : Mod C A) (K : C)
    [HasRightDual M.X] [HasRightDual K] [HasRightDual (M.X ⊗ K)] :
    letI := rightModLeftAction (C := C) (A := A)
    (rightDualTensorModuleIso M K).inv.hom.unmop = (rightDualTensorIso M.X K).inv := by
  simp only [rightDualTensorModuleIso, Iso.symm_inv, mkIso_hom_hom]
  rfl

end RightTensor

section Rigid

variable [RigidCategory C]

/-- The native mixed-dual comparison induces an equivariant comparison on a tensor factor. -/
noncomputable def rightDualLeftDualTensorModuleIso (M : Mod C A) (X : C) :
    letI := rightModLeftAction (C := C) (A := A)
    (RightRigidCategory.rightDual (ᘁX : C)).rightDual ⊙ₗ rightDual M ≅ X ⊙ₗ rightDual M := by
  letI := rightModLeftAction (C := C) (A := A)
  exact (actionRight C (rightDual M)).mapIso ((TauCeti.rightDualLeftDualIso C).app X)

/-- The mixed-dual tensor comparison acts by the native comparison on the first factor. -/
@[simp]
theorem rightDualLeftDualTensorModuleIso_hom_hom_unmop (M : Mod C A) (X : C) :
    letI := rightModLeftAction (C := C) (A := A)
    (rightDualLeftDualTensorModuleIso M X).hom.hom.unmop =
      ((TauCeti.rightDualLeftDualIso C).hom.app X) ▷ M.Xᘁ := by
  let := rightModLeftAction (C := C) (A := A)
  dsimp only [rightDualLeftDualTensorModuleIso, Functor.mapIso]
  exact rightModLeftAction_actionHomLeft_hom _ _

/-- The inverse mixed-dual tensor comparison uses the inverse native comparison. -/
@[simp]
theorem rightDualLeftDualTensorModuleIso_inv_hom_unmop (M : Mod C A) (X : C) :
    letI := rightModLeftAction (C := C) (A := A)
    (rightDualLeftDualTensorModuleIso M X).inv.hom.unmop =
      ((TauCeti.rightDualLeftDualIso C).inv.app X) ▷ M.Xᘁ := by
  let := rightModLeftAction (C := C) (A := A)
  dsimp only [rightDualLeftDualTensorModuleIso, Functor.mapIso]
  exact rightModLeftAction_actionHomLeft_hom _ _

/-- The oplax-direction comparison from the left-dual twisted action to ordinary left
 tensoring on right modules. Its inverse is the lax-direction comparison. -/
noncomputable def carrierDualLineator (M : Mod C A) (X : C) :
    letI := rightModLeftAction (C := C) (A := A)
    rightDual ((tensorLeft M).obj (ᘁX : C)) ≅ X ⊙ₗ rightDual M := by
  letI := rightModLeftAction (C := C) (A := A)
  let : HasRightDual (ᘁX : C) := RightRigidCategory.rightDual (ᘁX : C)
  exact rightDualTensorModuleIso M (ᘁX : C) ≪≫ rightDualLeftDualTensorModuleIso M X

/-- The oplax comparison has the right-dual tensor map followed by the mixed-dual comparison
as its carrier map. -/
@[simp]
theorem carrierDualLineator_hom_hom_unmop (M : Mod C A) (X : C) :
    letI := rightModLeftAction (C := C) (A := A)
    let : HasRightDual (ᘁX : C) := RightRigidCategory.rightDual (ᘁX : C)
    (carrierDualLineator M X).hom.hom.unmop =
      (rightDualTensorIso M.X (ᘁX : C)).hom ≫
        (rightDualIso (RightRigidCategory.rightDual (ᘁX : C)).exact
          (LeftRigidCategory.leftDual X).exact).hom ▷ M.Xᘁ := by
  simp only [carrierDualLineator, Iso.trans_hom, Mod.comp_hom', unmop_comp,
    rightDualTensorModuleIso_hom_hom_unmop, rightDualLeftDualTensorModuleIso_hom_hom_unmop,
    TauCeti.rightDualLeftDualIso_hom_app]
  rfl

/-- The lax-direction comparison uses the inverse mixed-dual and tensor carrier maps. -/
@[simp]
theorem carrierDualLineator_inv_hom_unmop (M : Mod C A) (X : C) :
    letI := rightModLeftAction (C := C) (A := A)
    let : HasRightDual (ᘁX : C) := RightRigidCategory.rightDual (ᘁX : C)
    (carrierDualLineator M X).inv.hom.unmop =
      (rightDualIso (RightRigidCategory.rightDual (ᘁX : C)).exact
        (LeftRigidCategory.leftDual X).exact).inv ▷ M.Xᘁ ≫
          (rightDualTensorIso M.X (ᘁX : C)).inv := by
  simp only [carrierDualLineator, Iso.trans_inv, Mod.comp_hom', unmop_comp,
    rightDualTensorModuleIso_inv_hom_unmop, rightDualLeftDualTensorModuleIso_inv_hom_unmop,
    TauCeti.rightDualLeftDualIso_inv_app]
  rfl

/-- The oplax comparison is natural in both the internal module and the twisting object. -/
@[reassoc]
theorem carrierDualLineator_naturality {M N : Mod C A} (f : N ⟶ M)
    {X Y : C} (g : X ⟶ Y) :
    letI := rightModLeftAction (C := C) (A := A)
    (f.hom ⊗ₘ (ᘁg))ᘁ ≫ (carrierDualLineator N Y).hom.hom.unmop =
      (carrierDualLineator M X).hom.hom.unmop ≫ (g ⊗ₘ f.homᘁ) := by
  let : HasRightDual (ᘁX : C) := RightRigidCategory.rightDual (ᘁX : C)
  let : HasRightDual (ᘁY : C) := RightRigidCategory.rightDual (ᘁY : C)
  have ht := @TauCeti.rightDualTensorIso_hom_naturality C _ _ N.X M.X
    (ᘁY : C) (ᘁX : C) (RightRigidCategory.rightDual N.X) (RightRigidCategory.rightDual M.X)
    (RightRigidCategory.rightDual (ᘁY : C)) (RightRigidCategory.rightDual (ᘁX : C))
    (RightRigidCategory.rightDual (N.X ⊗ (ᘁY : C)))
    (RightRigidCategory.rightDual (M.X ⊗ (ᘁX : C))) f.hom (ᘁg)
  have hg := (TauCeti.rightDualLeftDualIso C).hom.naturality g
  rw [TauCeti.rightDualLeftDualFunctor_map,
    ← @TauCeti.rightAdjointMate_eq_rightMate C _ _ _ _
      (RightRigidCategory.rightDual _) (RightRigidCategory.rightDual _)] at hg
  simp only [Functor.id_map, TauCeti.rightDualLeftDualIso_hom_app] at hg
  simp only [carrierDualLineator_hom_hom_unmop, Category.assoc]
  rw [reassoc_of% ht]
  congr 1
  simp only [tensorHom_def, Category.assoc]
  rw [whisker_exchange, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
  exact congrArg (fun k => k ▷ M.Xᘁ ≫ Y ◁ f.homᘁ) hg

/-- Tensor coherence of the oplax comparison, with the native left-dual tensor map and the
native right tensor-action associator on internal modules. -/
theorem carrierDualLineator_tensor (M : Mod C A) (X Y : C) :
    letI := rightModLeftAction (C := C) (A := A)
    ((tensorLeftAssocIso M (ᘁY : C) (ᘁX : C)).hom.hom)ᘁ ≫
        ((tensorLeft M).map (leftDualTensorIso X Y).hom).homᘁ ≫
          (carrierDualLineator M (X ⊗ Y)).hom.hom.unmop =
      (carrierDualLineator ((tensorLeft M).obj (ᘁY : C)) X).hom.hom.unmop ≫
        X ◁ (carrierDualLineator M Y).hom.hom.unmop ≫ (α_ X Y M.Xᘁ).inv := by
  let : HasRightDual (ᘁX : C) := RightRigidCategory.rightDual (ᘁX : C)
  let : HasRightDual (ᘁY : C) := RightRigidCategory.rightDual (ᘁY : C)
  let : HasRightDual (ᘁ(X ⊗ Y) : C) := RightRigidCategory.rightDual (ᘁ(X ⊗ Y) : C)
  have hn := TauCeti.rightDualTensorIso_hom_naturality (𝟙 M.X) (leftDualTensorIso X Y).hom
  simp only [carrierDualLineator_hom_hom_unmop, tensorLeftAssocIso_hom_hom,
    Category.assoc]
  -- Normalize the tensor-action associator and map to their carrier morphisms.
  change ((α_ M.X (ᘁY : C) (ᘁX : C)).inv)ᘁ ≫
    (M.X ◁ (leftDualTensorIso X Y).hom)ᘁ ≫ _ = _
  simp only [id_whiskerRight, rightAdjointMate_id, tensorHom_def,
    Category.id_comp, whiskerLeft_id, Category.comp_id] at hn
  rw [reassoc_of% hn]
  have hm' := TauCeti.rightDualLeftDualIso_leftDualTensorIso_hom X Y
  simp only [TauCeti.rightDualLeftDualIso_hom_app] at hm'
  rw [← comp_whiskerRight, hm', comp_whiskerRight]
  have ha' := congrArg (fun h => ((α_ M.X (ᘁY : C) (ᘁX : C)).inv)ᘁ ≫ h ≫
    (α_ ((ᘁX : C)ᘁ) ((ᘁY : C)ᘁ) M.Xᘁ).inv)
    (TauCeti.rightDualTensorIso_associativity M.X (ᘁY : C) (ᘁX : C))
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at ha'
  rw [← comp_rightAdjointMate_assoc, Iso.hom_inv_id, rightAdjointMate_id,
    Category.id_comp] at ha'
  rw [← reassoc_of% ha']
  simp only [Category.assoc, whiskerLeft_comp]
  rw [← whisker_exchange_assoc]
  simpa only [rightModLeftAction_actionObj_X, rightDual, Functor.id_obj,
    tensorHom_def, id_whiskerRight, whiskerLeft_id, Category.id_comp,
    Category.comp_id, comp_whiskerRight, whiskerLeft_comp, Category.assoc] using
    congrArg (fun k => (rightDualTensorIso (M.X ⊗ (ᘁY : C)) (ᘁX : C)).hom ≫
      ((ᘁX : C)ᘁ) ◁ (rightDualTensorIso M.X (ᘁY : C)).hom ≫ k)
      (associator_inv_naturality (rightDualIso (RightRigidCategory.rightDual (ᘁX : C)).exact
          (LeftRigidCategory.leftDual X).exact).hom
        (rightDualIso (RightRigidCategory.rightDual (ᘁY : C)).exact
          (LeftRigidCategory.leftDual Y).exact).hom (𝟙 M.Xᘁ)).symm

/-- Unit coherence uses the native unit maps for left duality and the right tensor action. -/
theorem carrierDualLineator_unit (M : Mod C A) :
    letI := rightModLeftAction (C := C) (A := A)
    (carrierDualLineator M (𝟙_ C)).hom.hom.unmop ≫ (λ_ M.Xᘁ).hom =
      ((tensorLeftUnitIso M).inv ≫
        (tensorLeft M).map (TauCeti.leftDualUnitIso C).inv).homᘁ := by
  let : HasLeftDual (𝟙_ C) := LeftRigidCategory.leftDual (𝟙_ C)
  let : HasRightDual (ᘁ(𝟙_ C) : C) := RightRigidCategory.rightDual (ᘁ(𝟙_ C) : C)
  let : HasRightDual (𝟙_ C) := RightRigidCategory.rightDual (𝟙_ C)
  have hn := TauCeti.rightDualTensorIso_hom_naturality (𝟙 M.X) (TauCeti.leftDualUnitIso C).hom
  have hu' := TauCeti.rightDualLeftDualIso_leftDualUnitIso_hom (C := C)
  simp only [TauCeti.rightDualLeftDualIso_hom_app] at hu'
  simp only [id_whiskerRight, rightAdjointMate_id, tensorHom_def, Category.id_comp,
    whiskerLeft_id, Category.comp_id] at hn
  let : Epi (((ρ_ M.X).hom)ᘁ) := TauCeti.epi_rightAdjointMate (ρ_ M.X).hom
  let : Epi ((M.X ◁ (TauCeti.leftDualUnitIso C).hom)ᘁ) :=
    TauCeti.epi_rightAdjointMate (whiskerLeftIso M.X (TauCeti.leftDualUnitIso C)).hom
  apply (cancel_epi (((ρ_ M.X).hom)ᘁ ≫ (M.X ◁ (TauCeti.leftDualUnitIso C).hom)ᘁ)).mp
  simp only [carrierDualLineator_hom_hom_unmop, Mod.comp_hom', tensorLeftUnitIso_inv_hom,
    Category.assoc]
  rw [reassoc_of% hn, ← comp_whiskerRight_assoc, hu', TauCeti.rightDualUnitIso_hom]
  rw [← reassoc_of% (TauCeti.rightDualTensorIso_rightUnitality M.X)]
  simp only [Iso.inv_hom_id, Hom.mk'_hom, comp_rightAdjointMate]
  rw [← comp_rightAdjointMate_assoc, ← comp_rightAdjointMate]
  rw [← comp_rightAdjointMate]
  simp only [Category.assoc, ← whiskerLeft_comp_assoc, Iso.inv_hom_id,
    whiskerLeft_id, Category.id_comp, rightAdjointMate_id]

end Rigid

end CategoryTheory.Mod
