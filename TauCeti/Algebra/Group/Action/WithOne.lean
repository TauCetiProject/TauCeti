/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.WithOne.Defs

/-!
# Adjoining an identity to a semigroup action

An action of a semigroup `S` on `X` extends to a monoid action of `WithOne S`, the adjoined
identity acting trivially (`TauCeti.instMulActionWithOne`). A condition on the parameter maps that
holds for the identity map then holds for every element of `WithOne S` exactly when it holds for
every element of `S` (`TauCeti.forall_withOne_smul_iff`).
-/

public section

namespace TauCeti

variable {S X : Type*} [Semigroup S] [SemigroupAction S X]

/-- The monoid action of `WithOne S` extending a semigroup action of `S`, the adjoined identity
acting trivially. -/
instance instMulActionWithOne : MulAction (WithOne S) X where
  smul g x := WithOne.recOneCoe x (fun s ↦ s • x) g
  one_smul _ := rfl
  mul_smul g h x := by
    induction g using WithOne.cases_on with
    | one => rw [one_mul]; rfl
    | coe s =>
      induction h using WithOne.cases_on with
      | one => rw [mul_one]; rfl
      | coe t => rw [← WithOne.coe_mul]; exact SemigroupAction.mul_smul s t x

/-- A semigroup element acts through `WithOne S` as it acts on `X`. -/
@[simp]
theorem withOne_coe_smul (s : S) (x : X) : (s : WithOne S) • x = s • x :=
  (rfl)

/-- A condition on the parameter maps holds for every element of `WithOne S` exactly when it
holds for every element of `S`, provided it holds for the identity map. -/
theorem forall_withOne_smul_iff {P : (X → X) → Prop} (h₁ : P id) :
    (∀ g : WithOne S, P (g • ·)) ↔ ∀ s : S, P (s • ·) := by
  refine ⟨fun h s ↦ h s, fun h g ↦ ?_⟩
  induction g using WithOne.cases_on with
  | one =>
    have h : (fun x : X ↦ (1 : WithOne S) • x) = id := funext fun x ↦ one_smul (WithOne S) x
    exact h ▸ h₁
  | coe s => exact h s

end TauCeti
