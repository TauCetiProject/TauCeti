/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.InternalHom.End
public import TauCeti.CategoryTheory.Monoidal.Action.LinearFunctor
public import TauCeti.CategoryTheory.Monoidal.Action.RigidAdjunction

/-!
# The action tensor comparison for represented internal Homs

The right adjoint of a fixed-object action functor has a canonical tensor comparison
with the action. It transposes evaluation after the action associator. The comparison
is natural in both variables, respects the action unit and associator, and intertwines
the internal endomorphism right actions. It is invertible at an acting object with a right dual,
because it is a lineator of a lax left-linear functor.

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
  letI := actionRightLeftLinear (C := C) m
  adj.rightAdjointLaxLeftLinear C

/-- The lax internal-Hom lineator is the canonical transposed tensor comparison. -/
theorem internalHomLaxLeftLinear_μₗ (X : C) (n : M) :
    letI := internalHomLaxLeftLinear adj
    Functor.LaxLeftLinear.μₗ R X n = internalHomTensorStrength adj X n := by
  unfold internalHomLaxLeftLinear
  rw [Adjunction.rightAdjointLaxLeftLinear_μₗ]
  rw [actionRightLeftLinear_δₗ]
  let e : ((X ⊗ R.obj n) ⊙ₗ m ⟶ X ⊙ₗ n) ≃
      (X ⊗ R.obj n ⟶ R.obj (X ⊙ₗ n)) := adj.homEquiv _ _
  -- Unfold the Hom equivalence of the represented action adjunction.
  change e ((αₗ X (R.obj n) m).hom ≫ X ⊴ₗ adj.counit.app n) =
    internalHomTensorStrength adj X n
  apply e.symm.injective
  rw [e.symm_apply_apply]
  -- Write the inverse Hom equivalence as action followed by the counit.
  change (αₗ X (R.obj n) m).hom ≫ X ⊴ₗ adj.counit.app n =
    internalHomTensorStrength adj X n ⊵ₗ m ≫ adj.counit.app (X ⊙ₗ n)
  simpa only [internalHomEval_eq_counit_app] using
    (internalHomTensorStrength_eval adj X n).symm

/-- The canonical comparison is invertible whenever its acting object has a paired dual. -/
theorem internalHomTensorStrength_isIso_of_exactPairing (X Y : C) [ExactPairing X Y] (n : M) :
    IsIso (internalHomTensorStrength adj X n) := by
  let := internalHomLaxLeftLinear adj
  rw [← internalHomLaxLeftLinear_μₗ]
  exact Functor.LaxLeftLinear.isIso_μₗ_of_exactPairing R X Y n

/-- A right dual makes the canonical internal-Hom tensor comparison invertible. -/
instance internalHomTensorStrength_isIso (X : C) [HasRightDual X] (n : M) :
    IsIso (internalHomTensorStrength adj X n) :=
  internalHomTensorStrength_isIso_of_exactPairing adj X Xᘁ n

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
  simp only [tensor_actionHomRight, Category.assoc, Iso.inv_hom_id_assoc]

/-- The tensor comparison intertwines the internal endomorphism right actions. -/
@[reassoc] theorem internalHomTensorStrength_rightAction (X : C) (n : M) :
    (α_ X (R.obj n) (R.obj m)).hom ≫ X ◁ internalHomComp adj adj n ≫
        internalHomTensorStrength adj X n =
      internalHomTensorStrength adj X n ▷ R.obj m ≫
        internalHomComp adj adj (X ⊙ₗ n) := by
  exact internalHomTensorStrength_comp adj adj X n

/-- Composition of internal Homs, starting from `f : X ⟶ S.obj p`, is tensor comparison followed by
the transpose of `f`. -/
@[reassoc] theorem whiskerRight_comp_internalHomComp {n : M} {S : M ⥤ C}
    (adjS : actionRight C n ⊣ S) {X : C} {p : M} (f : X ⟶ S.obj p) :
    f ▷ R.obj n ≫ internalHomComp adj adjS p =
      internalHomTensorStrength adj X n ≫ R.map (f ⊵ₗ n ≫ internalHomEval adjS p) := by
  apply internalHom_hom_ext adj
  simp only [comp_actionHomLeft, Category.assoc, internalHomEval_naturality, internalHomComp_eval,
    whiskerRight_actionHomLeft, Iso.inv_hom_id_assoc]
  rw [← action_exchange_assoc, ← Category.assoc (internalHomTensorStrength adj X n ⊵ₗ m),
    internalHomTensorStrength_eval, Category.assoc]

/-- Composition of internal Homs is tensor comparison followed by evaluation. -/
theorem internalHomComp_eq_strength_eval {n : M} {S : M ⥤ C} (adjS : actionRight C n ⊣ S) (p : M) :
    internalHomComp adj adjS p =
      internalHomTensorStrength adj (S.obj p) n ≫ R.map (internalHomEval adjS p) := by
  simpa using whiskerRight_comp_internalHomComp adj adjS (𝟙 (S.obj p))

/-- The free generator followed by tensor comparison is the unit of the action adjunction. -/
theorem internalHomTensorStrength_one (X : C) :
    (ρ_ X).inv ≫ X ◁ internalEndOne adj ≫ internalHomTensorStrength adj X m =
      adj.unit.app X := by
  -- Give the adjunction unit its represented tensor-action endpoints before evaluation.
  let u : X ⟶ R.obj (X ⊙ₗ m) := adj.unit.app X
  -- Replace the adjunction unit by its typed local name.
  change (ρ_ X).inv ≫ X ◁ internalEndOne adj ≫ internalHomTensorStrength adj X m = u
  apply internalHom_hom_ext adj
  have hu := internalHom_unit_eval adj X
  -- Write the adjunction unit evaluation identity using that local name.
  change u ⊵ₗ m ≫ internalHomEval adj (X ⊙ₗ m) = 𝟙 (X ⊙ₗ m) at hu
  rw [hu]
  simp only [comp_actionHomLeft, Category.assoc, internalHomTensorStrength_eval,
    whiskerLeft_actionHomLeft, Iso.inv_hom_id_assoc]
  rw [← actionHomRight_comp, internalEndOne_eval,
    ← rightUnitor_actionHom]
  simp only [← comp_actionHomLeft, Iso.inv_hom_id, id_actionHomLeft]

end CategoryTheory.MonoidalCategory.MonoidalLeftAction
