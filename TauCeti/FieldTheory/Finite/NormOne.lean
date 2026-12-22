/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.Involution
public import TauCeti.LinearAlgebra.Dimension.IsQuadraticExtension
public import TauCeti.RingTheory.Norm.Units
import Mathlib.FieldTheory.Finite.GaloisField
import TauCeti.RingTheory.Norm.Quadratic

/-!
# The norm-one units of a quadratic extension of finite fields

For a quadratic extension `E/F` with its nontrivial automorphism `σ`, the norm-one units
`TauCeti.normOneSubgroup σ = {c ∈ Eˣ | σ c * c = 1}` are the kernel of the norm `Eˣ → Fˣ`
(`TauCeti.normOneSubgroup_eq_ker`, in `TauCeti.RingTheory.Norm.Quadratic`). For finite fields the
norm is surjective (`TauCeti.FiniteField.normUnits_surjective`), so with `|F| = q` and `|E| = q²`
there are `(q² - 1) / (q - 1) = q + 1` of them (`TauCeti.FiniteField.card_normOneSubgroup`). More
generally every nonzero `c ∈ F` is the norm of exactly `q + 1` elements of `E`
(`TauCeti.FiniteField.natCard_norm_eq`), since the elements of norm `c` form a coset of the kernel
of the norm.
-/

public section

namespace TauCeti

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
  {σ : E ≃ₐ[F] E}

namespace FiniteField

omit [Algebra.IsQuadraticExtension F E] in
variable (F E) in
/-- For an extension `E/F` of finite fields, the norm `Eˣ → Fˣ` on units is surjective. This is
Mathlib's `FiniteField.unitsMap_norm_surjective`, stated for `TauCeti.Algebra.normUnits`. -/
theorem normUnits_surjective [Finite E] : Function.Surjective (Algebra.normUnits F (S := E)) :=
  fun y ↦ (FiniteField.unitsMap_norm_surjective F E y).imp fun _ hx ↦ by ext; simp [← hx]

variable (F E) in
/-- For a quadratic extension `E/F` of finite fields, with `|F| = q`, the kernel of the norm
`Eˣ → Fˣ` has `q + 1` elements. -/
theorem natCard_ker_normUnits [Finite E] :
    Nat.card (Algebra.normUnits F (S := E)).ker = Nat.card F + 1 := by
  have : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have hcard := Subgroup.card_ker_mul_card_of_surjective (f := Algebra.normUnits F (S := E))
    (normUnits_surjective F E)
  rw [Nat.card_units, Nat.card_units, Module.natCard_eq_pow_finrank (K := F) (V := E),
    Algebra.IsQuadraticExtension.finrank_eq_two] at hcard
  refine Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt Finite.one_lt_card) (hcard.trans ?_)
  simpa using Nat.sq_sub_sq (Nat.card F) 1

/-- **`|E¹| = q + 1`.** For a quadratic extension `E/F` of finite fields, with `|F| = q` and its
nontrivial automorphism `σ`, there are `q + 1` units of norm one. -/
theorem card_normOneSubgroup [Finite E] (hσ : σ ≠ 1) :
    Nat.card (normOneSubgroup (σ : E →+* E)) = Nat.card F + 1 := by
  rw [normOneSubgroup_eq_ker hσ, natCard_ker_normUnits]

/-- For a quadratic extension `E/F` of finite fields, with `|F| = q`, every nonzero `c ∈ F` is the
norm of exactly `q + 1` elements of `E`. -/
theorem natCard_norm_eq [Finite E] {c : F} (hc : c ≠ 0) :
    Nat.card {x : E // Algebra.norm F x = c} = Nat.card F + 1 := by
  -- The elements of norm `c` are units, forming a fibre of the surjective norm on units.
  have e : {x : E // Algebra.norm F x = c} ≃ Algebra.normUnits F (S := E) ⁻¹' {Units.mk0 c hc} :=
    { toFun x := ⟨Units.mk0 x.val fun h ↦ hc (by rw [← x.property, h, Algebra.norm_zero]),
        Units.ext (by simp [x.property])⟩
      invFun u := ⟨u.val, by simpa using congrArg Units.val u.property⟩
      left_inv _ := rfl
      right_inv _ := Subtype.ext (Units.ext rfl) }
  rw [Nat.card_congr
    (e.trans (MonoidHom.fiberEquivKerOfSurjective (normUnits_surjective F E) _)),
    natCard_ker_normUnits]

end FiniteField

end TauCeti
