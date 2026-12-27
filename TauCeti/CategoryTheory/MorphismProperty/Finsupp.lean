/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import Mathlib.Data.Finsupp.Order
import TauCeti.Data.Finsupp.Multiset

/-!
# Multiplicative morphism properties on the poset `σ →₀ ℤ`

Every relation `a ≤ b` in `σ →₀ ℤ` is a composite of unit steps `d ≤ d + single i 1`. Hence a
multiplicative property of morphisms which holds for the unit steps holds for every morphism
(`CategoryTheory.MorphismProperty.of_forall_single`).
-/

public section

namespace CategoryTheory.MorphismProperty

universe w

/-- A multiplicative property of morphisms of the poset `σ →₀ ℤ` which holds for all unit steps
`d ⟶ d + single i 1` holds for every morphism. -/
theorem of_forall_single {σ : Type w} (W : MorphismProperty (σ →₀ ℤ)) [W.IsMultiplicative]
    (h : ∀ (i : σ) {d d' : σ →₀ ℤ} (f : d ⟶ d'), d' = d + Finsupp.single i 1 → W f)
    {a b : σ →₀ ℤ} (f : a ⟶ b) : W f := by
  obtain ⟨m, rfl⟩ : ∃ m : σ →₀ ℕ, b = a + m.mapRange Nat.cast Nat.cast_zero := by
    refine ⟨(b - a).mapRange Int.toNat Int.toNat_zero, ?_⟩
    ext i
    have : a i ≤ b i := leOfHom f i
    simp only [add_apply, Finsupp.mapRange_apply, sub_apply]
    lia
  induction m using Finsupp.induction_add_single_one with
  | zero => exact W.of_eq (W.id_mem a) rfl (by simp) (Subsingleton.elim _ _)
  | add_single_one i m ih =>
    have e : a + (m + Finsupp.single i 1).mapRange Nat.cast Nat.cast_zero =
        a + m.mapRange Nat.cast Nat.cast_zero + Finsupp.single i (1 : ℤ) := by
      rw [Finsupp.mapRange_add Nat.cast_add, Finsupp.mapRange_single, Nat.cast_one, add_assoc]
    have h₁ : a ≤ a + m.mapRange Nat.cast Nat.cast_zero :=
      le_add_of_nonneg_right fun i ↦ by simp
    have h₂ : a + m.mapRange Nat.cast Nat.cast_zero ≤
        a + (m + Finsupp.single i 1).mapRange Nat.cast Nat.cast_zero :=
      e ▸ le_add_of_nonneg_right (by simp)
    rw [Subsingleton.elim f (homOfLE h₁ ≫ homOfLE h₂)]
    exact W.comp_mem _ _ (ih _) (h i _ e)

end CategoryTheory.MorphismProperty
