/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.Group.Int.Even

/-!
# Squares, powers and finite products

For integer powers of a common element `r` of a group, one of `r ^ m`, `r ^ n` and `r ^ m * r ^ n`
is a square (`TauCeti.isSquare_zpow_or_isSquare_zpow_or_isSquare_zpow_mul_zpow`), since one of
`m`, `n` and `m + n` is even.

Multiplying by a unit square does not change whether an element of a commutative monoid is a square
(`IsUnit.isSquare_mul_iff_left`, `IsUnit.isSquare_mul_iff_right`, with `@[simp]` specializations
`IsUnit.isSquare_sq_mul_iff`, `IsUnit.isSquare_mul_sq_iff`).

A function on a commutative semigroup that is unchanged by multiplying by squares is constant on
square classes (`IsSquare.apply_eq_of_mul_mul_self`).

Consequently, if every factor of a finite product except one is a unit square, the product is a
square if and only if the remaining factor is (`TauCeti.isSquare_prod_iff_of_isUnit_of_isSquare`).
Likewise a finite product of powers of units is a square if and only if the product of the bases
with odd exponent is (`TauCeti.isSquare_prod_pow_iff`).
-/

public section

section CommMonoid

variable {M : Type*} [CommMonoid M] {u x : M}

/-- Multiplying on the left by a unit square does not change whether an element is a square. -/
theorem IsUnit.isSquare_mul_iff_left (hu : IsUnit u) (hsq : IsSquare u) :
    IsSquare (u * x) ↔ IsSquare x := by
  obtain ⟨r, rfl⟩ := hsq
  have hr := isUnit_of_mul_isUnit_left hu
  refine ⟨fun h ↦ ?_, (IsSquare.mul_self r).mul⟩
  simpa [← sq, ← mul_assoc, ← mul_pow, hr.val_inv_mul] using
    (IsSquare.sq (↑hr.unit⁻¹ : M)).mul h

/-- Multiplying on the right by a unit square does not change whether an element is a square. -/
theorem IsUnit.isSquare_mul_iff_right (hu : IsUnit u) (hsq : IsSquare u) :
    IsSquare (x * u) ↔ IsSquare x :=
  mul_comm x u ▸ hu.isSquare_mul_iff_left hsq

/-- Multiplying on the left by the square of a unit does not change whether an element is a
square. -/
@[simp]
theorem IsUnit.isSquare_sq_mul_iff (hu : IsUnit u) :
    IsSquare (u ^ 2 * x) ↔ IsSquare x :=
  (hu.pow 2).isSquare_mul_iff_left (.sq u)

/-- Multiplying on the right by the square of a unit does not change whether an element is a
square. -/
@[simp]
theorem IsUnit.isSquare_mul_sq_iff (hu : IsUnit u) :
    IsSquare (x * u ^ 2) ↔ IsSquare x :=
  (hu.pow 2).isSquare_mul_iff_right (.sq u)

end CommMonoid

/-- A function on a commutative semigroup that is unchanged by multiplying by squares is constant
on square classes: if `ab = c²`, then `f a = f (a b²) = f (b c²) = f b`. -/
theorem IsSquare.apply_eq_of_mul_mul_self {S M : Type*} [CommSemigroup S] {f : S → M} {a b : S}
    (h : IsSquare (a * b)) (hf : ∀ a s, f (a * (s * s)) = f a) : f a = f b := by
  obtain ⟨c, hc⟩ := h
  rw [← hf a b, ← hf b c, ← hc, mul_left_comm]

namespace TauCeti

/-- For integer powers of a common element `r` of a group, one of `r ^ m`, `r ^ n` and
`r ^ m * r ^ n` is a square: one of `m`, `n` and `m + n` is even. -/
theorem isSquare_zpow_or_isSquare_zpow_or_isSquare_zpow_mul_zpow {G : Type*} [Group G] (r : G)
    (m n : ℤ) : IsSquare (r ^ m) ∨ IsSquare (r ^ n) ∨ IsSquare (r ^ m * r ^ n) := by
  have h : Even m ∨ Even n ∨ Even (m + n) := by grind
  rcases h with h | h | h
  · exact .inl (h.isSquare_zpow r)
  · exact .inr (.inl (h.isSquare_zpow r))
  · exact .inr (.inr (zpow_add r m n ▸ h.isSquare_zpow r))

/-- If every factor of a finite product except the one at `j ∈ s` is a unit square, then the
product is a square if and only if the factor at `j` is a square. -/
theorem isSquare_prod_iff_of_isUnit_of_isSquare {M ι : Type*} [CommMonoid M] {s : Finset ι}
    {f : ι → M} {j : ι} (hj : j ∈ s) (hu : ∀ i ∈ s, i ≠ j → IsUnit (f i))
    (h : ∀ i ∈ s, i ≠ j → IsSquare (f i)) :
    IsSquare (∏ i ∈ s, f i) ↔ IsSquare (f j) := by
  classical
  rw [← s.mul_prod_erase f hj]
  exact (IsUnit.prod_iff.mpr fun i hi ↦
    hu i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)).isSquare_mul_iff_right
    (Finset.isSquare_prod _ fun i hi ↦
      h i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi))

/-- A finite product of powers of units is a square if and only if the product of the bases with
odd exponent is a square. -/
theorem isSquare_prod_pow_iff {M ι : Type*} [CommMonoid M] {s : Finset ι} {f : ι → M}
    (hf : ∀ i ∈ s, IsUnit (f i)) (e : ι → ℕ) :
    IsSquare (∏ i ∈ s, f i ^ e i) ↔ IsSquare (∏ i ∈ s with Odd (e i), f i) := by
  -- `f i ^ e i` is `f i` or `1`, according to the parity of `e i`, times a square.
  have h : ∏ i ∈ s, f i ^ e i =
      (∏ i ∈ s with Odd (e i), f i) * (∏ i ∈ s, f i ^ (e i / 2)) ^ 2 := by
    rw [Finset.prod_filter, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    conv_lhs => rw [← Nat.div_add_mod (e i) 2]
    rw [pow_add, pow_mul', mul_comm]
    congr 1
    rcases Nat.mod_two_eq_zero_or_one (e i) with h | h <;> simp [Nat.odd_iff, h]
  rw [h, (IsUnit.prod_iff.mpr fun i hi ↦ (hf i hi).pow _).isSquare_mul_sq_iff]

end TauCeti
