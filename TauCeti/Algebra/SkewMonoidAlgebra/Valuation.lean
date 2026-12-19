/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.SkewMonoidAlgebra.Basic
public import Mathlib.RingTheory.Valuation.Basic

/-!
# Coefficient valuations of skew monoid algebras

An additive valuation on the coefficient ring gives a height to each coefficient. If every
coefficient of the left factor has infinite height, so does every coefficient of a product.
The same holds for the right factor if the action preserves the valuation.
A nonzero operator over a division ring, or a unit over a ring with a nontrivial value monoid,
has a coefficient of finite valuation. This gives additivity and invariance under multiplication
by units for Newton slope multiplicities of skew Laurent operators.
-/

public section

namespace SkewMonoidAlgebra

variable {G Γ : Type*} [LinearOrderedAddCommMonoidWithTop Γ]

/-- A nonzero skew monoid algebra element over a valued division ring has a coefficient of
finite valuation. -/
theorem exists_valuation_coeff_ne_top {K : Type*} [DivisionRing K] [Nontrivial Γ]
    {P : SkewMonoidAlgebra K G} (hP : P ≠ 0) (v : AddValuation K Γ) :
    ∃ i, v (P.coeff i) ≠ ⊤ :=
  let ⟨a, ha⟩ := Finset.ne_empty_iff_nonempty.mp (mt support_eq_empty.mp hP)
  ⟨a, v.ne_top_iff.mpr (mem_support_iff.mp ha)⟩

variable {R : Type*} [Ring R] {v : AddValuation R Γ}

/-- Right multiplication preserves the property that all coefficients have infinite valuation. -/
theorem forall_valuation_coeff_eq_top_mul_right [Mul G] [SMulZeroClass G R]
    {P Q : SkewMonoidAlgebra R G} (hP : ∀ i, v (P.coeff i) = ⊤) (i : G) :
    v ((P * Q).coeff i) = ⊤ := by
  classical
  rw [← top_le_iff, coeff_mul]
  simp only [Finsupp.sum]
  refine v.map_le_sum fun a _ ↦ v.map_le_sum fun b _ ↦ ?_
  split_ifs <;> simp [v.map_mul, hP]

/-- Left multiplication preserves the property that all coefficients have infinite valuation
if the coefficient action preserves the valuation. -/
theorem forall_valuation_coeff_eq_top_mul_left [Mul G] [SMulZeroClass G R]
    {P Q : SkewMonoidAlgebra R G} (hv : ∀ (a : G) (x : R), v (a • x) = v x)
    (hQ : ∀ i, v (Q.coeff i) = ⊤) (i : G) : v ((P * Q).coeff i) = ⊤ := by
  classical
  rw [← top_le_iff, coeff_mul]
  simp only [Finsupp.sum]
  refine v.map_le_sum fun a _ ↦ v.map_le_sum fun b _ ↦ ?_
  split_ifs <;> simp [v.map_mul, hv, hQ]

/-- A unit of a skew monoid algebra has a coefficient of finite valuation. -/
theorem exists_valuation_coeff_ne_top_of_isUnit [Monoid G] [MulSemiringAction G R] [Nontrivial Γ]
    {P : SkewMonoidAlgebra R G} (hP : IsUnit P) : ∃ i, v (P.coeff i) ≠ ⊤ := by
  obtain ⟨u, rfl⟩ := hP
  by_contra! hall
  have h1 : (0 : Γ) = ⊤ := by
    simpa [← Units.val_mul] using
      forall_valuation_coeff_eq_top_mul_right (Q := (u⁻¹ : _ˣ).val) hall 1
  obtain ⟨x, hx⟩ := exists_ne (⊤ : Γ)
  exact hx (by rw [← zero_add x, h1, top_add])

end SkewMonoidAlgebra
