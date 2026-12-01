/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Counting surjective additive homomorphisms

`TauCeti.surjCard` uses `Nat.card` to count surjective `AddMonoidHom`s.
`TauCeti.surjCard_congr` gives invariance under additive equivalences. The count is bounded
by the number of homomorphisms when this number is finite, is one for a trivial target,
and is zero for a finite source smaller than the target.
-/

public section

namespace TauCeti

/-- The natural cardinality of the subtype of surjective additive homomorphisms from
`X` to `A`. As with `Nat.card`, an infinite subtype has count zero. -/
noncomputable def surjCard (X A : Type*) [AddZeroClass X] [AddZeroClass A] : ℕ :=
  Nat.card {f : X →+ A // Function.Surjective f}

/-- The surjection count is invariant under additive equivalences of source and target. -/
theorem surjCard_congr {X Y A B : Type*}
    [AddZeroClass X] [AddZeroClass Y] [AddZeroClass A] [AddZeroClass B]
    (eX : X ≃+ Y) (eA : A ≃+ B) : surjCard X A = surjCard Y B := by
  let e : (X →+ A) ≃ (Y →+ B) :=
    { toFun := fun f ↦ eA.toAddMonoidHom.comp (f.comp eX.symm.toAddMonoidHom)
      invFun := fun g ↦ eA.symm.toAddMonoidHom.comp (g.comp eX.toAddMonoidHom)
      left_inv := fun f ↦ by
        ext x
        simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
          AddEquiv.symm_apply_apply]
      right_inv := fun g ↦ by
        ext y
        simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
          AddEquiv.apply_symm_apply] }
  have hsurj (f : X →+ A) : Function.Surjective f ↔ Function.Surjective (e f) :=
    ((Function.Surjective.of_comp_iff' eA.bijective (f ∘ eX.symm)).trans
      (Function.Surjective.of_comp_iff f eX.symm.surjective)).symm
  exact Nat.card_congr (e.subtypeEquiv hsurj)

/-- If there are finitely many additive homomorphisms, the surjection count is at most
the number of additive homomorphisms. In particular, when `X` and `A` are finite,
the homomorphism type is finite by injectivity of coercion to functions. -/
theorem surjCard_le_homCard (X A : Type*) [AddZeroClass X] [AddZeroClass A]
    [Finite (X →+ A)] : surjCard X A ≤ Nat.card (X →+ A) :=
  Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

/-- The zero homomorphism to a trivial target is the unique surjective homomorphism. -/
@[simp] theorem surjCard_zero (X A : Type*) [AddZeroClass X] [AddZeroClass A]
    [Subsingleton A] : surjCard X A = 1 := by
  have h : Function.Surjective (0 : X →+ A) :=
    fun a ↦ ⟨0, Subsingleton.elim _ a⟩
  have : Subsingleton (X →+ A) :=
    ⟨fun f g ↦ AddMonoidHom.ext fun x ↦ Subsingleton.elim (f x) (g x)⟩
  exact Nat.card_of_subsingleton (⟨0, h⟩ : {f : X →+ A // Function.Surjective f})

/-- A finite source with smaller cardinality than the target admits no surjective
additive homomorphisms. -/
theorem surjCard_eq_zero_of_card_lt {X A : Type*} [AddZeroClass X] [AddZeroClass A]
    [Finite X] (h : Nat.card X < Nat.card A) : surjCard X A = 0 := by
  have : IsEmpty {f : X →+ A // Function.Surjective f} :=
    ⟨fun f ↦ h.not_ge (Nat.card_le_card_of_surjective f.val f.property)⟩
  exact Nat.card_of_isEmpty

end TauCeti
