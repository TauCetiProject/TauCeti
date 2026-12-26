/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.Filtration
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Perturbation

/-!
# Integral changes of frame at a place

A bound in the filtration on the entries of the inverse controls the precision at
which an additive approximation determines the same lattice.
-/

public section

open Matrix Matrix.GeneralLinearGroup

namespace TauCeti.Place

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {n : Type*} [Fintype n] [DecidableEq n]

/-- An approximation beyond the poles of the inverse generates the same lattice:
its columns differ from the original frame by an integral invertible matrix. -/
theorem exists_eq_mul_map_of_sub_mem_filtration (P : Place k F) (g : GL n F)
    {A : Matrix n n F} {m : ℤ} (hm : ∀ i j, (g⁻¹).val i j ∈ P.filtration (1 - m))
    (h : ∀ i j, g.val i j - A i j ∈ P.filtration m) :
    ∃ u : GL n P.integers,
      A = (g * GeneralLinearGroup.map (algebraMap P.integers F) u).val := by
  obtain ⟨t, ht⟩ := P.exists_isUniformizer
  obtain ⟨ϖ, hϖ, hπ⟩ := P.exists_irreducible_algebraMap_eq_mk0_of_isUniformizer ht
  have hc (i j : n) : (A i j - g.val i j) / t ^ m ∈ P.integers := by
    rw [← P.mul_mem_filtration_ord_iff (zpow_ne_zero m ht.ne_zero),
      mul_div_cancel₀ _ (zpow_ne_zero m ht.ne_zero), P.ord_zpow,
      P.isUniformizer_iff_ord_eq_one.mp ht, mul_one]
    exact (P.filtration m).neg_mem_iff.mp (by simpa using h i j)
  let C := Matrix.of fun i j ↦ (⟨_, hc i j⟩ : P.integers)
  have hJ : ϖ ∈ Ring.jacobson P.integers := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal, IsLocalRing.mem_maximalIdeal]
    exact hϖ.not_isUnit
  have he (i j : n) : t ^ (m - 1) * (g⁻¹).val i j ∈ Set.range (algebraMap P.integers F) := by
    have hmem : t ^ (m - 1) * (g⁻¹).val i j ∈ P.integers := by
      have hmul := (P.mul_mem_filtration_add_ord_iff
        (zpow_ne_zero (m - 1) ht.ne_zero)).mpr (hm i j)
      rwa [P.ord_zpow, P.isUniformizer_iff_ord_eq_one.mp ht, mul_one, sub_add_sub_cancel,
        sub_self, P.mem_filtration_zero_iff] at hmul
    exact ⟨⟨_, hmem⟩, ValuationSubring.algebraMap_apply _ _⟩
  obtain ⟨u, hu⟩ := g.exists_add_zpow_smul_eq_mul_map_of_inv_mem_range hJ hπ (m := m)
    (by simpa only [Units.val_zpow_eq_zpow_val, Units.val_mk0] using he) C
  refine ⟨u, ?_⟩
  rw [← hu, ← sub_eq_iff_eq_add']
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, C, Matrix.of_apply,
    smul_eq_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0, ValuationSubring.algebraMap_apply]
  exact (mul_div_cancel₀ _ (zpow_ne_zero m ht.ne_zero)).symm

end TauCeti.Place
