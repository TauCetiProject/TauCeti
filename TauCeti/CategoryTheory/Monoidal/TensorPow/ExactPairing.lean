/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Rigid.Basic
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic

/-!
# Exact pairings of tensor powers

An exact pairing of `X` and `Y` induces an exact pairing of the tensor powers `X^⊗n` and `Y^⊗n`, by
nesting `n` copies of the pairing. Since the dual of a tensor product is the tensor product of the
duals in the opposite order, the last factor of `Y^⊗n` is paired with the first factor of `X^⊗n`.

## Main declarations

* `CategoryTheory.ExactPairing.tensorPow`: the exact pairing of `X^⊗n` and `Y^⊗n`;
* `CategoryTheory.ExactPairing.tensorPow_succ_evaluation` and
  `CategoryTheory.ExactPairing.tensorPow_succ_coevaluation`: the recursive formulas;
* `CategoryTheory.ExactPairing.tensorPowSuccIso_hom_evaluation`: the evaluation, computed from the
  other end.
-/

public section

open CategoryTheory MonoidalCategory TauCeti

universe v u

namespace CategoryTheory.ExactPairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The exact pairing of the tensor powers `X^⊗n` and `Y^⊗n` induced by an exact pairing of `X`
and `Y`. In the recursive step, `Y^⊗(n+1)` is split as `Y^⊗n ⊗ Y`, which is paired with
`X^⊗(n+1) = X ⊗ X^⊗n`. -/
@[instance_reducible]
protected def tensorPow {X Y : C} (p : ExactPairing X Y) :
    (n : ℕ) → ExactPairing (tensorPow X n) (tensorPow Y n)
  | 0 => exactPairingUnit
  | n + 1 =>
    @exactPairingCongrRight C _ _ _ _ _
      (@ExactPairing.tensor C _ _ _ _ _ _ p (p.tensorPow n)) (tensorPowSuccIso Y n).symm

/-- The pairing of the zeroth tensor powers is the pairing of the unit with itself. -/
@[simp]
protected theorem tensorPow_zero {X Y : C} (p : ExactPairing X Y) :
    p.tensorPow 0 = exactPairingUnit := (rfl)

/-- The recursive formula for the evaluation of the pairing of tensor powers. -/
@[reassoc]
protected theorem tensorPow_succ_evaluation {X Y : C} (p : ExactPairing X Y) (n : ℕ) :
    @evaluation C _ _ _ _ (p.tensorPow (n + 1)) =
      (tensorPowSuccIso Y n).inv ▷ tensorPow X (n + 1) ≫
        @evaluation C _ _ _ _
          (@ExactPairing.tensor C _ _ _ _ _ _ p (p.tensorPow n)) :=
  @exactPairingCongrRight_evaluation C _ _ _ _ _
    (@ExactPairing.tensor C _ _ _ _ _ _ p (p.tensorPow n)) _

/-- The recursive formula for the coevaluation of the pairing of tensor powers. -/
@[reassoc]
protected theorem tensorPow_succ_coevaluation {X Y : C} (p : ExactPairing X Y) (n : ℕ) :
    @coevaluation C _ _ _ _ (p.tensorPow (n + 1)) =
      @coevaluation C _ _ _ _
          (@ExactPairing.tensor C _ _ _ _ _ _ p (p.tensorPow n)) ≫
        tensorPow X (n + 1) ◁ (tensorPowSuccIso Y n).hom :=
  @exactPairingCongrRight_coevaluation C _ _ _ _ _
    (@ExactPairing.tensor C _ _ _ _ _ _ p (p.tensorPow n)) _

/-- **The pairing of tensor powers may be computed from either end.** By definition the pairing of
`Y^⊗(n+1)` and `X^⊗(n+1)` contracts the last factor of `Y^⊗(n+1)` with the first factor of
`X^⊗(n+1)` innermost. Equivalently, it contracts the first factor of `Y^⊗(n+1)` with the last factor
of `X^⊗(n+1)` outermost. -/
theorem tensorPowSuccIso_hom_evaluation {X Y : C} (p : ExactPairing X Y) (n : ℕ) :
    tensorPow Y (n + 1) ◁ (tensorPowSuccIso X n).hom ≫
        @evaluation C _ _ _ _ (p.tensorPow (n + 1)) =
      𝟙 _ ⊗≫ Y ◁ @evaluation C _ _ _ _ (p.tensorPow n) ▷ X ⊗≫
        @evaluation C _ _ X Y p := by
  induction n with
  | zero =>
    have h : @evaluation C _ _ _ _ (p.tensorPow 0) = (ρ_ (𝟙_ C)).hom := by
      rw [ExactPairing.tensorPow_zero]; rfl
    rw [ExactPairing.tensorPow_succ_evaluation, h]
    simp only [ExactPairing.tensor_evaluation, tensorPowSuccIso_zero_hom, tensorPowSuccIso_zero_inv,
      h]
    monoidal
  | succ n ih =>
    let e := @evaluation C _ _ X Y p
    let E := @evaluation C _ _ _ _ (p.tensorPow n)
    have hY : (tensorPowSuccIso Y (n + 1)).inv =
        Y ◁ (tensorPowSuccIso Y n).inv ≫ (α_ _ _ _).inv :=
      Iso.inv_ext (by simp [tensorPowSuccIso_succ_hom])
    let := p.tensorPow n
    let := p.tensorPow (n + 1)
    have hE : @evaluation C _ _ _ _ (p.tensorPow (n + 1)) =
        (tensorPowSuccIso Y n).inv ▷ (X ⊗ tensorPow X n) ⊗≫ tensorPow Y n ◁ e ▷ tensorPow X n ⊗≫
          E := by
      rw [ExactPairing.tensorPow_succ_evaluation, ExactPairing.tensor_evaluation]
      simp only [e, E]; monoidal
    calc _ = ((Y ⊗ tensorPow Y (n + 1)) ◁ (tensorPowSuccIso X (n + 1)).hom ≫
          (tensorPowSuccIso Y (n + 1)).inv ▷ (X ⊗ tensorPow X (n + 1))) ⊗≫
            tensorPow Y (n + 1) ◁ e ▷ tensorPow X (n + 1) ⊗≫
            @evaluation C _ _ _ _ (p.tensorPow (n + 1)) := by
          rw [ExactPairing.tensorPow_succ_evaluation p (n + 1), ExactPairing.tensor_evaluation]
          simp only [e]; monoidal
      _ = 𝟙 _ ⊗≫ Y ◁ (tensorPowSuccIso Y n).inv ▷ (X ⊗ tensorPow X n ⊗ X) ⊗≫
          (((Y ⊗ tensorPow Y n) ⊗ Y ⊗ X) ◁ (tensorPowSuccIso X n).hom ≫
            (tensorPow Y (n + 1) ◁ e) ▷ tensorPow X (n + 1)) ⊗≫
              @evaluation C _ _ _ _ (p.tensorPow (n + 1)) := by
          rw [whisker_exchange, hY, tensorPowSuccIso_succ_hom]; monoidal
      _ = 𝟙 _ ⊗≫ Y ◁ (tensorPowSuccIso Y n).inv ▷ (X ⊗ tensorPow X n ⊗ X) ⊗≫
          tensorPow Y (n + 1) ◁ e ▷ (tensorPow X n ⊗ X) ⊗≫
            (tensorPow Y (n + 1) ◁ (tensorPowSuccIso X n).hom ≫
              @evaluation C _ _ _ _ (p.tensorPow (n + 1))) := by
          rw [whisker_exchange]; monoidal
      _ = _ := by
          rw [ih, hE]; simp only [e, E]; monoidal

end CategoryTheory.ExactPairing
