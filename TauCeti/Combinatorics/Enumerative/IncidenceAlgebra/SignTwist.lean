/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import TauCeti.Algebra.Ring.Parity

/-!
# Sign twisting in an incidence algebra

For a natural-valued function `ρ`, multiplication of the entry at `(a,b)` by
`(-1)^(ρ a + ρ b)` defines an involutive ring automorphism. When `ρ` is monotone,
this sign is `(-1)^(ρ b - ρ a)` on comparable pairs. This automorphism transports
both convolution inverse identities, for example in signed incidence inversion.
-/

public section

open IncidenceAlgebra

namespace TauCeti

variable {R α : Type*} [Ring R] [Preorder α] [LocallyFiniteOrder α]

/-- The involutive automorphism multiplying each entry by the signs of its endpoints.
No monotonicity of the labelling function is required. -/
noncomputable def incidenceSignTwist (ρ : α → ℕ) :
    IncidenceAlgebra R α ≃+* IncidenceAlgebra R α := by
  let t : IncidenceAlgebra R α → IncidenceAlgebra R α := fun f =>
    ⟨fun a b => (-1) ^ (ρ a + ρ b) * f a b,
      fun a b hab => by rw [apply_eq_zero_of_not_le hab, mul_zero]⟩
  have ht (f : IncidenceAlgebra R α) : t (t f) = f := by
    ext a b
    exact TauCeti.neg_one_pow_mul_neg_one_pow_mul _ _
  refine
    { toEquiv := Function.Involutive.toPerm t ht
      map_add' := by
        intro f g
        ext a b
        exact mul_add _ _ _
      map_mul' := by
        intro f g
        ext a b
        dsimp only [Function.Involutive.toPerm]
        simp only [t, coe_mk, IncidenceAlgebra.mul_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        have he : Even ((ρ a + ρ b) + (ρ a + ρ x) + (ρ x + ρ b)) :=
          ⟨ρ a + ρ b + ρ x, by omega⟩
        simpa only [he.neg_one_pow, one_mul] using
          (TauCeti.neg_one_pow_mul_mul_eq (a := ρ a + ρ b)
            (b := ρ a + ρ x) (c := ρ x + ρ b) (f a x) (g x b)) }

/-- The entry formula for sign twisting. -/
@[simp]
theorem incidenceSignTwist_apply (ρ : α → ℕ) (f : IncidenceAlgebra R α) (a b : α) :
    incidenceSignTwist ρ f a b = (-1) ^ (ρ a + ρ b) * f a b := (rfl)

/-- Sign twisting twice is the identity. -/
@[simp]
theorem incidenceSignTwist_incidenceSignTwist (ρ : α → ℕ) (f : IncidenceAlgebra R α) :
    incidenceSignTwist ρ (incidenceSignTwist ρ f) = f := by
  ext a b
  rw [incidenceSignTwist_apply, incidenceSignTwist_apply]
  exact neg_one_pow_mul_neg_one_pow_mul _ _

/-- Sign twisting is its own inverse automorphism. -/
@[simp]
theorem incidenceSignTwist_symm (ρ : α → ℕ) :
    (incidenceSignTwist (R := R) ρ).symm = incidenceSignTwist ρ := by
  apply RingEquiv.ext
  intro f
  apply (incidenceSignTwist ρ).injective
  simp

/-- Ordered endpoint labels give the usual rank-difference sign. -/
theorem incidenceSignTwist_apply_of_le (ρ : α → ℕ) (f : IncidenceAlgebra R α)
    {a b : α} (hab : ρ a ≤ ρ b) :
    incidenceSignTwist ρ f a b = (-1) ^ (ρ b - ρ a) * f a b := by
  rw [incidenceSignTwist_apply, TauCeti.neg_one_pow_add_eq_sub hab]

end TauCeti
