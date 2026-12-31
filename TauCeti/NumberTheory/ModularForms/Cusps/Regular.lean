/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.Regular
public import TauCeti.NumberTheory.ModularForms.Cusps.Weight.One

/-!
# Regular cusps and the weight-one dimension bound

At an irregular cusp a negative translation forces the constant term of every odd-weight
form to vanish. Restricting the weight-one quadratic relation to the regular cusps bounds
twice the dimension of any complement of cusp forms by the regular cusp count. This gives
the upper bound in the weight-one dimension formula of Diamond–Shurman, §3.6.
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

namespace TauCeti.ModularForm

/-- A weight-one subspace disjoint from cusp forms has dimension at most half the number
of regular cusps. -/
theorem two_mul_finrank_le_card_isRegular_cuspOrbit_of_disjoint
    {V : Submodule ℂ (ModularForm (H.map (mapGL ℝ)) 1)}
    (hV : Disjoint V (cuspFormSubmodule (H.map (mapGL ℝ)) 1)) :
    2 * Module.finrank ℂ V ≤ Nat.card {C : (H.map sl2zToPSL2R).CuspOrbit //
      C.IsRegular (H.map (map (Int.castRingHom ℝ)))} := by
  refine two_mul_finrank_le_natCard_of_disjoint H
    (fun C ↦ Function.surjInv H.cuspOrbitOfSL2Z_surjective C.val) (fun γ ↦ ?_) hV
  by_cases hγ : (H.cuspOrbitOfSL2Z γ).IsRegular (H.map (map (Int.castRingHom ℝ)))
  · exact .inl ⟨⟨_, hγ⟩, Function.surjInv_eq H.cuspOrbitOfSL2Z_surjective _⟩
  exact .inr (constantTermAt_eq_zero_of_not_isRegular hγ odd_one)

end TauCeti.ModularForm
