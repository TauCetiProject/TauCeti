/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.InternalHom.End
public import TauCeti.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# The action tensor comparison for represented internal Homs

The right adjoint of a fixed-object action functor has a canonical tensor comparison
with the action. It transposes evaluation after the action associator. The comparison
is natural in both variables, respects the action unit and associator, and intertwines
the internal endomorphism right actions.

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

/-- The canonical comparison between tensoring an internal Hom and acting on its target. -/
noncomputable def internalHomTensorStrength (X : C) (n : M) :
    X ⊗ R.obj n ⟶ R.obj (X ⊙ₗ n) :=
  adj.homEquiv _ _ ((αₗ X (R.obj n) m).hom ≫ X ⊴ₗ internalHomEval adj n)

/-- Evaluation of the tensor comparison is evaluation after the action associator. -/
@[simp] theorem internalHomTensorStrength_eval (X : C) (n : M) :
    internalHomTensorStrength adj X n ⊵ₗ m ≫ internalHomEval adj (X ⊙ₗ n) =
      (αₗ X (R.obj n) m).hom ≫ X ⊴ₗ internalHomEval adj n := by
  rw [internalHomEval_eq_counit_app]
  exact (adj.homEquiv _ _).symm_apply_apply _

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

/-- The tensor comparison is natural in the target of the internal Hom. -/
@[reassoc] theorem internalHomTensorStrength_naturality (X : C) {n n' : M} (f : n ⟶ n') :
    internalHomTensorStrength adj X n ≫ R.map (X ⊴ₗ f) =
      X ◁ R.map f ≫ internalHomTensorStrength adj X n' := by
  let _ := internalHomLaxLeftLinear adj
  simpa only [internalHomLaxLeftLinear_μₗ, selfLeftAction_actionHomRight,
    selfLeftAction_actionHomLeft, selfLeftAction] using
    (Functor.LaxLeftLinear.μₗ_naturality_right R X f).symm

/-- The tensor comparison is natural in the acting object. -/
@[reassoc] theorem internalHomTensorStrength_naturality_left {X Y : C} (f : X ⟶ Y) (n : M) :
    internalHomTensorStrength adj X n ≫ R.map (f ⊵ₗ n) =
      f ▷ R.obj n ≫ internalHomTensorStrength adj Y n := by
  let _ := internalHomLaxLeftLinear adj
  simpa only [internalHomLaxLeftLinear_μₗ, selfLeftAction_actionHomRight,
    selfLeftAction_actionHomLeft, selfLeftAction] using
    (Functor.LaxLeftLinear.μₗ_naturality_left R f n).symm

/-- The tensor comparison respects the action unit. -/
@[reassoc] theorem internalHomTensorStrength_unit (n : M) :
    internalHomTensorStrength adj (𝟙_ C) n ≫ R.map (λₗ n).hom = (λ_ (R.obj n)).hom := by
  let _ := internalHomLaxLeftLinear adj
  have h := Functor.LaxLeftLinear.μₗ_unitality (C := C) R n
  rw [internalHomLaxLeftLinear_μₗ] at h
  -- The action of C on itself has the tensor left unitor as its action unitor.
  change (λ_ (R.obj n)).hom =
    internalHomTensorStrength adj (𝟙_ C) n ≫ R.map (λₗ n).hom at h
  exact h.symm

/-- The tensor comparison respects the action associator. -/
@[reassoc] theorem internalHomTensorStrength_tensor (X Y : C) (n : M) :
    internalHomTensorStrength adj (X ⊗ Y) n ≫ R.map (αₗ X Y n).hom =
      (α_ X Y (R.obj n)).hom ≫ X ◁ internalHomTensorStrength adj Y n ≫
        internalHomTensorStrength adj X (Y ⊙ₗ n) := by
  let _ := internalHomLaxLeftLinear adj
  have h := Functor.LaxLeftLinear.μₗ_associativity R X Y n
  rw [internalHomLaxLeftLinear_μₗ, internalHomLaxLeftLinear_μₗ,
    internalHomLaxLeftLinear_μₗ] at h
  -- The self-action associator and right action on morphisms are tensor operations.
  change internalHomTensorStrength adj (X ⊗ Y) n ≫ R.map (αₗ X Y n).hom =
    (α_ X Y (R.obj n)).hom ≫ X ◁ internalHomTensorStrength adj Y n ≫
      internalHomTensorStrength adj X (Y ⊙ₗ n) at h
  exact h

/-- The tensor comparison intertwines composition of arbitrary represented internal Homs. -/
@[reassoc] theorem internalHomTensorStrength_comp {n : M} {S : M ⥤ C}
    (adjS : actionRight C n ⊣ S) (X : C) (p : M) :
    (α_ X (S.obj p) (R.obj n)).hom ≫ X ◁ internalHomComp adj adjS p ≫
        internalHomTensorStrength adj X p =
      internalHomTensorStrength adjS X p ▷ R.obj n ≫
        internalHomComp adj adjS (X ⊙ₗ p) := by
  apply internalHom_hom_ext adj

  simp only [comp_actionHomLeft, Category.assoc, internalHomTensorStrength_eval,
    internalHomComp_eval, whiskerLeft_actionHomLeft, whiskerRight_actionHomLeft,
    Iso.inv_hom_id_assoc]
  rw [← actionHomRight_comp, internalHomComp_eval,
    ← action_exchange_assoc, internalHomTensorStrength_eval]
  simp only [actionHomRight_comp]
  rw [associator_actionHom_assoc]
  rw [actionAssocIso_hom_actionHomRight_assoc]

/-- The tensor comparison intertwines the internal endomorphism right actions. -/
@[reassoc] theorem internalHomTensorStrength_rightAction (X : C) (n : M) :
    (α_ X (R.obj n) (R.obj m)).hom ≫ X ◁ internalHomComp adj adj n ≫
        internalHomTensorStrength adj X n =
      internalHomTensorStrength adj X n ▷ R.obj m ≫
        internalHomComp adj adj (X ⊙ₗ n) := by
  exact internalHomTensorStrength_comp adj adj X n

/-- The internal endomorphism action is tensor comparison followed by the represented counit. -/
theorem internalHomComp_self_eq_strength_counit (n : M) :
    internalHomComp adj adj n =
      internalHomTensorStrength adj (R.obj n) m ≫ R.map (adj.counit.app n) := by
  rw [← internalHomEval_eq_counit_app]
  apply internalHom_hom_ext adj

  simp only [comp_actionHomLeft, Category.assoc, internalHomEval_naturality]
  rw [← Category.assoc, internalHomTensorStrength_eval, internalHomComp_eval]
  simp only [Category.assoc]

/-- The free generator followed by tensor comparison is the unit of the action adjunction. -/
theorem internalHomTensorStrength_one (X : C) :
    (ρ_ X).inv ≫ X ◁ internalEndOne adj ≫ internalHomTensorStrength adj X m =
      adj.unit.app X := by
  -- Give the adjunction unit its represented tensor-action endpoints before evaluation.
  let u : X ⟶ R.obj (X ⊙ₗ m) := adj.unit.app X
  change (ρ_ X).inv ≫ X ◁ internalEndOne adj ≫ internalHomTensorStrength adj X m = u
  apply internalHom_hom_ext adj
  have hu := internalHom_unit_eval adj X
  change u ⊵ₗ m ≫ internalHomEval adj (X ⊙ₗ m) = 𝟙 (X ⊙ₗ m) at hu
  rw [hu]
  simp only [comp_actionHomLeft, Category.assoc, internalHomTensorStrength_eval,
    whiskerLeft_actionHomLeft, Iso.inv_hom_id_assoc]
  rw [← actionHomRight_comp, internalEndOne_eval,
    ← rightUnitor_actionHom]
  simp only [← comp_actionHomLeft, Iso.inv_hom_id, id_actionHomLeft]

end CategoryTheory.MonoidalCategory.MonoidalLeftAction
