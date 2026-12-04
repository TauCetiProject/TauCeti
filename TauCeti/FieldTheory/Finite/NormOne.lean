/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Norm.Defs
public import TauCeti.Algebra.Ring.Involution
public import TauCeti.LinearAlgebra.Dimension.IsQuadraticExtension
import Mathlib.FieldTheory.Finite.GaloisField
import TauCeti.RingTheory.Norm.Quadratic

/-!
# The norm-one units of a quadratic extension of finite fields

For a quadratic extension `E/F` with its nontrivial automorphism `σ`, the norm-one units
`TauCeti.normOneSubgroup σ = {c ∈ Eˣ | σ c * c = 1}` are the kernel of the norm `Eˣ → Fˣ`
(`TauCeti.normOneSubgroup_eq_ker`). For finite fields the norm is surjective, so with `|F| = q`
and `|E| = q²` there are `(q² - 1) / (q - 1) = q + 1` of them
(`TauCeti.FiniteField.card_normOneSubgroup`).
-/

public section

namespace TauCeti

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
  {σ : E ≃ₐ[F] E}

/-- For a quadratic extension `E/F` with nontrivial automorphism `σ`, the norm-one units are the
kernel of the norm `Eˣ → Fˣ`. -/
theorem normOneSubgroup_eq_ker (hσ : σ ≠ 1) :
    normOneSubgroup (σ : E →+* E) = (Units.map (Algebra.norm F : E →* F)).ker := by
  ext c
  rw [mem_normOneSubgroup, MonoidHom.mem_ker, Units.ext_iff, Units.coe_map, Units.val_one,
    ← (algebraMap F E).injective.eq_iff, Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul F E hσ,
    map_one, mul_comm, RingHom.coe_coe]

namespace FiniteField

/-- **`|E¹| = q + 1`.** For a quadratic extension `E/F` of finite fields, with `|F| = q` and its
nontrivial automorphism `σ`, there are `q + 1` units of norm one. -/
theorem card_normOneSubgroup [Finite E] (hσ : σ ≠ 1) :
    Nat.card (normOneSubgroup (σ : E →+* E)) = Nat.card F + 1 := by
  have : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have := Fintype.ofFinite F
  have := Fintype.ofFinite E
  have hcard := Subgroup.card_ker_mul_card_of_surjective
    (FiniteField.unitsMap_norm_surjective F E)
  rw [Nat.card_units, Nat.card_units, Nat.card_eq_fintype_card (α := E),
    Module.card_eq_pow_finrank (K := F) (V := E), Algebra.IsQuadraticExtension.finrank_eq_two,
    Nat.card_eq_fintype_card (α := F)] at hcard
  rw [normOneSubgroup_eq_ker hσ, Nat.card_eq_fintype_card (α := F)]
  obtain ⟨r, hr⟩ : ∃ r, Fintype.card F = r + 2 :=
    ⟨Fintype.card F - 2, by have := Fintype.one_lt_card (α := F); lia⟩
  rw [hr] at hcard ⊢
  have h : (r + 2) ^ 2 - 1 = (r + 2 + 1) * (r + 2 - 1) := by
    rw [show (r + 2) ^ 2 = (r + 1) * (r + 3) + 1 by ring]
    simp [mul_comm]
  exact Nat.eq_of_mul_eq_mul_right (by lia : 0 < r + 2 - 1) (hcard.trans h)

end FiniteField

end TauCeti
