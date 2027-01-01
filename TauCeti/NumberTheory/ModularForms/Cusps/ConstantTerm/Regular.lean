/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.Regular
public import TauCeti.NumberTheory.ModularForms.Cusps.ConstantTerm

/-!
# Constant terms at irregular cusps

At an irregular cusp a negative translation forces the constant term of every odd-weight
form to vanish.
-/

public section

open Matrix.SpecialLinearGroup ModularForm
open scoped MatrixGroups

variable {H : Subgroup SL(2, ℤ)} [H.FiniteIndex]

/-- An odd-weight modular form has zero constant term at every irregular cusp. -/
theorem ModularForm.constantTermAt_eq_zero_of_not_isRegular {γ : SL(2, ℤ)}
    (hγ : ¬(H.cuspOrbitOfSL2Z γ).IsRegular (H.map (map (Int.castRingHom ℝ))))
    {k : ℤ} (hk : Odd k) (f : ModularForm (H.map (mapGL ℝ)) k) :
    constantTermAt γ f = 0 := by
  have h : -1 ∉ H := fun h ↦ hγ (Subgroup.CuspOrbit.isRegular_of_neg_one_mem
    H.map_mk'_map_specialLinearGroupMap (Subgroup.mem_map.mpr ⟨-1, h, map_neg_one _⟩) _)
  rw [Subgroup.isRegular_cuspOrbitOfSL2Z_iff _ h] at hγ
  obtain ⟨j, hj⟩ := not_forall.mp hγ
  exact constantTermAt_eq_zero_of_odd (Subgroup.mem_map_of_mem _ (not_not.mp hj))
    (by simp [ModularGroup.coe_T_zpow]) (by simp [ModularGroup.coe_T_zpow]) hk f
