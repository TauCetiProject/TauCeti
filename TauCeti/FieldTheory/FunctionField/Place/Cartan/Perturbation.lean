/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.Filtration
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.Perturbation

/-!
# Smith type from finite precision at a place

The order filtration treats zero entries and poles uniformly. To decide whether
precision `m` determines the Smith type, test the entries of the inverse at
order `1 - m`. Neither the test nor its conclusion involves a choice of uniformizer.
-/

public section

open Matrix

namespace TauCeti.Place

variable {k F : Type*} [Field k] [Field F] [Algebra k F] (P : Place k F)
  {n : ℕ} (g : GL (Fin n) F) {m : ℤ}

/-- The entries of the inverse have pole order at most `m` precisely when all
Smith exponents are at most `m`. Negative bounds prescribe zeros. -/
theorem forall_cartanExponents_le_iff :
    (∀ i, g.cartanExponents P.integers i ≤ m) ↔
      ∀ i j, (g⁻¹).val i j ∈ P.filtration (-m) := by
  obtain ⟨t, ht⟩ := P.exists_isUniformizer
  obtain ⟨ϖ, hϖ, hπ⟩ := P.exists_irreducible_algebraMap_eq_mk0_of_isUniformizer ht
  rw [g.forall_cartanExponents_le_iff hϖ hπ]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ ?_
  have h := P.mul_mem_filtration_add_ord_iff (zpow_ne_zero m ht.ne_zero)
    (a := -m) (z := (g⁻¹).val i j)
  rw [P.ord_zpow, P.isUniformizer_iff_ord_eq_one.mp ht, mul_one, neg_add_cancel,
    P.mem_filtration_zero_iff] at h
  rw [← h]
  exact Set.ext_iff.mp (Subtype.range_val (s := (P.integers : Set F))) _

/-- Agreement up to order `m` determines the ordered Smith exponents among invertible
matrices exactly when the inverse has entries of order at least `1 - m`. -/
theorem forall_cartanExponents_eq_iff_inv_mem_filtration :
    (∀ g' : GL (Fin n) F, (∀ i j, g'.val i j - g.val i j ∈ P.filtration m) →
      g'.cartanExponents P.integers = g.cartanExponents P.integers) ↔
      ∀ i j, (g⁻¹).val i j ∈ P.filtration (1 - m) := by
  obtain ⟨t, ht⟩ := P.exists_isUniformizer
  obtain ⟨ϖ, hϖ, hπ⟩ := P.exists_irreducible_algebraMap_eq_mk0_of_isUniformizer ht
  have he (z : F) : t ^ m * z ∈ P.filtration m ↔ z ∈ P.integers := by
    simpa only [P.ord_zpow, P.isUniformizer_iff_ord_eq_one.mp ht, mul_one] using
      P.mul_mem_filtration_ord_iff (z := z) (zpow_ne_zero m ht.ne_zero)
  rw [← neg_sub m 1, ← P.forall_cartanExponents_le_iff]
  simp only [Int.le_sub_one_iff]
  rw [← g.forall_cartanExponents_eq_iff_forall_lt hϖ hπ]
  constructor
  · intro h g' C hC
    apply h g'
    intro i j
    rw [← Matrix.sub_apply, hC]
    exact (he _).mpr (C i j).property
  · intro h g' hg'
    have hc (i j : Fin n) : (g'.val i j - g.val i j) / t ^ m ∈ P.integers := by
      rw [← he, mul_div_cancel₀ _ (zpow_ne_zero m ht.ne_zero)]
      exact hg' i j
    apply h g' (Matrix.of fun i j ↦ ⟨_, hc i j⟩)
    ext i j
    exact (mul_div_cancel₀ _ (zpow_ne_zero m ht.ne_zero)).symm

end TauCeti.Place
