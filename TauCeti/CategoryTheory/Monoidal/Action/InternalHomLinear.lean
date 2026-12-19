/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.LinearFunctor
public import TauCeti.CategoryTheory.Monoidal.Action.InternalHomTensorIso

/-!
# Left-linearity of represented internal Homs

The fixed-source action functor is oplax left-linear, with the action associator as lineator.
The existing right-adjoint construction then equips a represented internal-Hom functor with
its canonical lax left-linear structure. Under right rigidity its lineators are invertible,
and the existing `LeftLinear.ofLaxLeftLinear` construction supplies left-linearity.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15],
  §7.9, Lemma 7.9.4 and Exercise 7.9.9.
-/

public section

open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction

namespace CategoryTheory.MonoidalCategory.MonoidalLeftAction

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]

/-- The fixed-source action functor is oplax left-linear with action associator lineators. -/
@[instance_reducible] def actionRightOplaxLeftLinear (m : M) :
    (actionRight C m).OplaxLeftLinear C where
  δₗ X Y := (αₗ X Y m).hom
  δₗ_naturality_left f Y := by
    change (f ▷ Y) ⊵ₗ m ≫ (αₗ _ Y m).hom = (αₗ _ Y m).hom ≫ f ⊵ₗ (Y ⊙ₗ m)
    rw [whiskerRight_actionHomLeft]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  δₗ_naturality_right X _ _ f := by
    change (X ◁ f) ⊵ₗ m ≫ (αₗ X _ m).hom = (αₗ X _ m).hom ≫ X ⊴ₗ f ⊵ₗ m
    rw [whiskerLeft_actionHomLeft]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  δₗ_associativity X Y Z := (associator_actionHom X Y Z m).symm
  δₗ_unitality_inv Y := by
    change (λₗ (Y ⊙ₗ m)).inv = (λ_ Y).inv ⊵ₗ m ≫ (αₗ (𝟙_ C) Y m).hom
    rw [← cancel_mono (λₗ (Y ⊙ₗ m)).hom]
    simp only [Category.assoc, Iso.inv_hom_id]
    rw [← leftUnitor_actionHom, ← comp_actionHomLeft, Iso.inv_hom_id, id_actionHomLeft]

/-- The oplax lineator of the fixed-source action functor is its action associator. -/
theorem actionRightOplaxLeftLinear_δₗ (m : M) (X Y : C) :
    letI := actionRightOplaxLeftLinear (C := C) m
    Functor.OplaxLeftLinear.δₗ (actionRight C m) X Y = (αₗ X Y m).hom := by
  rfl

variable {m : M} {R : M ⥤ C} (adj : actionRight C m ⊣ R)

/-- The represented internal-Hom functor has the right-adjoint lax left-linear structure. -/
@[instance_reducible] noncomputable def internalHomLaxLeftLinear : R.LaxLeftLinear C :=
  letI := actionRightOplaxLeftLinear (C := C) m
  adj.rightAdjointLaxLeftLinear C

/-- The lax internal-Hom lineator is the canonical transposed tensor comparison. -/
theorem internalHomLaxLeftLinear_μₗ (X : C) (n : M) :
    letI := internalHomLaxLeftLinear adj
    Functor.LaxLeftLinear.μₗ R X n = internalHomTensorStrength adj X n := by
  unfold internalHomLaxLeftLinear
  rw [Adjunction.rightAdjointLaxLeftLinear_μₗ]
  rw [actionRightOplaxLeftLinear_δₗ]
  let e : ((X ⊗ R.obj n) ⊙ₗ m ⟶ X ⊙ₗ n) ≃
      (X ⊗ R.obj n ⟶ R.obj (X ⊙ₗ n)) := adj.homEquiv _ _
  change e ((αₗ X (R.obj n) m).hom ≫ X ⊴ₗ adj.counit.app n) =
    internalHomTensorStrength adj X n
  apply e.symm.injective
  rw [e.symm_apply_apply]
  change (αₗ X (R.obj n) m).hom ≫ X ⊴ₗ adj.counit.app n =
    internalHomTensorStrength adj X n ⊵ₗ m ≫ adj.counit.app (X ⊙ₗ n)
  simpa only [internalHomEval_eq_counit_app] using
    (internalHomTensorStrength_eval adj X n).symm

/-- Under right rigidity, the represented internal-Hom functor is left-linear. -/
@[instance_reducible] noncomputable def internalHomLeftLinear [RightRigidCategory C] :
    R.LeftLinear C := by
  letI := internalHomLaxLeftLinear adj
  haveI (X : C) (n : M) : IsIso (Functor.LaxLeftLinear.μₗ R X n) := by
    rw [internalHomLaxLeftLinear_μₗ]
    infer_instance
  exact Functor.LeftLinear.ofLaxLeftLinear R

/-- The oplax internal-Hom lineator is the inverse of the canonical tensor strength. -/
theorem internalHomLeftLinear_δₗ [RightRigidCategory C] (X : C) (n : M) :
    letI := internalHomLeftLinear adj
    Functor.OplaxLeftLinear.δₗ R X n = inv (internalHomTensorStrength adj X n) := by
  unfold internalHomLeftLinear
  rw [Functor.LeftLinear.ofLaxLeftLinear_δₗ]
  let _ := internalHomLaxLeftLinear adj
  have : IsIso (Functor.LaxLeftLinear.μₗ R X n) := by
    rw [internalHomLaxLeftLinear_μₗ]
    infer_instance
  apply IsIso.inv_eq_of_hom_inv_id
  rw [internalHomLaxLeftLinear_μₗ, IsIso.hom_inv_id]

/-- The strong internal-Hom lineator is the canonical tensor strength. -/
theorem internalHomLeftLinear_μₗ [RightRigidCategory C] (X : C) (n : M) :
    letI := internalHomLeftLinear adj
    Functor.LaxLeftLinear.μₗ R X n = internalHomTensorStrength adj X n := by
  let _ := internalHomLeftLinear adj
  apply (cancel_mono (inv (internalHomTensorStrength adj X n))).mp
  rw [← internalHomLeftLinear_δₗ, Functor.LeftLinear.μₗ_comp_δₗ,
    internalHomLeftLinear_δₗ, IsIso.hom_inv_id]

end CategoryTheory.MonoidalCategory.MonoidalLeftAction
