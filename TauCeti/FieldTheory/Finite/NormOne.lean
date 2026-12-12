/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.Involution
public import TauCeti.LinearAlgebra.Dimension.IsQuadraticExtension
import Mathlib.FieldTheory.Finite.GaloisField
import TauCeti.RingTheory.Norm.Quadratic

/-!
# The norm-one units of a quadratic extension of finite fields

For a quadratic extension `E/F` with its nontrivial automorphism `σ`, the norm-one units
`TauCeti.normOneSubgroup σ = {c ∈ Eˣ | σ c * c = 1}` are the kernel of the norm `Eˣ → Fˣ`
(`TauCeti.normOneSubgroup_eq_ker`, in `TauCeti.RingTheory.Norm.Quadratic`). For finite fields the
norm is surjective, so with `|F| = q` and `|E| = q²` there are `(q² - 1) / (q - 1) = q + 1` of them
(`TauCeti.FiniteField.card_normOneSubgroup`).
-/

public section

namespace TauCeti

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
  {σ : E ≃ₐ[F] E}

namespace FiniteField

/-- **`|E¹| = q + 1`.** For a quadratic extension `E/F` of finite fields, with `|F| = q` and its
nontrivial automorphism `σ`, there are `q + 1` units of norm one. -/
theorem card_normOneSubgroup [Finite E] (hσ : σ ≠ 1) :
    Nat.card (normOneSubgroup (σ : E →+* E)) = Nat.card F + 1 := by
  have : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have hcard := Subgroup.card_ker_mul_card_of_surjective (f := Algebra.normUnits F (S := E))
    fun y ↦ (FiniteField.unitsMap_norm_surjective F E y).imp fun _ hx ↦ by ext; simp [← hx]
  rw [Nat.card_units, Nat.card_units, Module.natCard_eq_pow_finrank (K := F) (V := E),
    Algebra.IsQuadraticExtension.finrank_eq_two] at hcard
  rw [normOneSubgroup_eq_ker hσ]
  refine Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt Finite.one_lt_card) (hcard.trans ?_)
  simpa using Nat.sq_sub_sq (Nat.card F) 1

end FiniteField

end TauCeti
