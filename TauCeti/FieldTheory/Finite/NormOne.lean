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
import TauCeti.Algebra.GroupWithZero.Units.CardPowEq
import TauCeti.RingTheory.Norm.Quadratic
import TauCeti.SetTheory.Cardinal.Finite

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

The same count holds for a single field `K` with `q²` elements and the norm written as
`x ↦ x ^ (q + 1)`, with no subfield chosen and no characteristic assumed
(`TauCeti.FiniteField.natCard_pow_succ_eq`): every nonzero `a` with `a ^ q = a` is `x ^ (q + 1)`
for exactly `q + 1` elements `x`. This is the form in which the count enters hermitian forms over
`K` whose involution is `x ↦ x ^ q`, where `star x * x = x ^ (q + 1)`
(`TauCeti.FiniteField.natCard_star_mul_self_eq`). It is the multiplicative
companion of `TauCeti.FiniteField.natCard_pow_add_self_eq` for the trace `b ↦ b ^ q + b`, and it
is the case `d = q + 1` of the count `TauCeti.natCard_pow_eq_of_ne_zero` of the solutions of
`x ^ d = a`: here `gcd(q² - 1, q + 1) = q + 1`, and `a ^ (q - 1) = 1`.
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

/-- In a field `K` with `Nat.card K = q ^ 2`, every nonzero `a` with `a ^ q = a` is
`x ^ (q + 1)` for exactly `q + 1` elements `x`. For a finite field this is the count
`TauCeti.FiniteField.natCard_norm_eq` with the norm to the subfield with `q` elements written as
`x ↦ x ^ (q + 1)`; here no subfield is chosen and no characteristic is assumed. At `q = 0` the field
is infinite and `x ^ 1 = a` has the single solution `a`. -/
theorem natCard_pow_succ_eq {K : Type*} [Field K] {q : ℕ} (hK : Nat.card K = q ^ 2) {a : K}
    (ha : a ^ q = a) (ha₀ : a ≠ 0) : Nat.card {x : K // x ^ (q + 1) = a} = q + 1 := by
  classical
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  have := finite_of_natCard_eq_pow hq0 hK
  have hq := one_lt_of_natCard_eq_pow hq0 hK
  have hcard : Nat.card K - 1 = (q - 1) * (q + 1) := by
    rw [hK, mul_comm, ← Nat.sq_sub_sq, one_pow]
  have ha1 : a ^ (q - 1) = 1 := mul_right_cancel₀ ha₀ <| by
    rw [← pow_succ, Nat.sub_add_cancel hq.le, one_mul, ha]
  rw [natCard_pow_eq_of_ne_zero (Nat.succ_ne_zero q) ha₀, hcard, Nat.succ_eq_add_one,
    Nat.gcd_mul_left_left, Nat.mul_div_cancel _ (Nat.succ_pos q), ite_eq_left ha1]

/-- **The norm fibres of a finite hermitian involution.** Let `K` be a field with `q²` elements
and involution `star x = x ^ q`. Then a self-adjoint `c` is the norm `star x * x` of one element
if `c = 0`, and of exactly `q + 1` elements otherwise. -/
theorem natCard_star_mul_self_eq {K : Type*} [Field K] [StarRing K] [DecidableEq K] {q : ℕ}
    (hK : Nat.card K = q ^ 2) (hstar : ∀ x : K, star x = x ^ q) {c : K} (hc : star c = c) :
    Nat.card {x : K // star x * x = c} = if c = 0 then 1 else q + 1 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ by rw [hstar, ← pow_succ] :
    {x : K // star x * x = c} ≃ {x : K // x ^ (q + 1) = c})]
  split_ifs with h
  · subst h
    have : Unique {x : K // x ^ (q + 1) = 0} :=
      ⟨⟨⟨0, by simp⟩⟩, fun x ↦ Subtype.ext (pow_eq_zero_iff (Nat.succ_ne_zero q) |>.1 x.property)⟩
    exact Nat.card_unique
  · exact natCard_pow_succ_eq hK (by rw [← hstar, hc]) h

end FiniteField

end TauCeti
