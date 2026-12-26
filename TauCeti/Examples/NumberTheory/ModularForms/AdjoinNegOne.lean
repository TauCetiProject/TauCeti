/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.NumberTheory.ModularForms.AdjoinNegOne
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.NumberTheory.ModularForms.ArithmeticSubgroups

/-!
# Checks for modular forms on `±Γ`

* Every unit of `ℤ/3` is `±1`, so `±Γ₁(3) = Γ₀(3)`.
* Hence in even weight `M_k(Γ₀(3))` and `M_k(Γ₁(3))` have the same dimension, and so do the cusp
  form spaces.
* A modular form of weight `2` on `Γ₁(3)` is invariant under all of `Γ₀(3)`, although
  `-I ∉ Γ₁(3)`.
* For any `Γ` of determinant one, `M_k(±Γ)` has the dimension of `M_k(Γ)` in even weight and is
  zero in odd weight.
-/

public section

open CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm

namespace TauCeti.Examples.AdjoinNegOneForms

/-- `±Γ₁(3) = Γ₀(3)`. -/
example : (Gamma1 3).adjoinNegOne = Gamma0 3 :=
  adjoinNegOne_Gamma1_eq_Gamma0 (by decide)

/-- In even weight, `M_k(Γ₀(3))` and `M_k(Γ₁(3))`, and `S_k(Γ₀(3))` and `S_k(Γ₁(3))`, have the same
dimensions. -/
example {k : ℤ} (hk : Even k) :
    Module.finrank ℂ (ModularForm ((Gamma0 3).map (mapGL ℝ)) k) =
        Module.finrank ℂ (ModularForm ((Gamma1 3).map (mapGL ℝ)) k) ∧
      Module.finrank ℂ (CuspForm ((Gamma0 3).map (mapGL ℝ)) k) =
        Module.finrank ℂ (CuspForm ((Gamma1 3).map (mapGL ℝ)) k) := by
  have h : (Gamma1 3).map (mapGL ℝ) ≤ (Gamma0 3).map (mapGL ℝ) :=
    Subgroup.map_mono (Gamma1_le_Gamma0 3)
  have h' : (Gamma0 3).map (mapGL ℝ) ≤ ((Gamma1 3).map (mapGL ℝ)).adjoinNegOne := by
    rw [← Subgroup.map_mapGL_adjoinNegOne, adjoinNegOne_Gamma1_eq_Gamma0 (by decide)]
  exact ⟨ModularForm.finrank_eq_of_le_adjoinNegOne hk h h',
    CuspForm.finrank_eq_of_le_adjoinNegOne hk h h'⟩

/-- A modular form of weight `2` on `Γ₁(3)` is invariant under `Γ₀(3)`. -/
example (f : ModularForm ((Gamma1 3).map (mapGL ℝ)) 2) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 3) :
    ⇑f ∣[(2 : ℤ)] γ = ⇑f := by
  have hmem : mapGL ℝ γ ∈ ((Gamma1 3).map (mapGL ℝ)).adjoinNegOne := by
    rw [← Subgroup.map_mapGL_adjoinNegOne, adjoinNegOne_Gamma1_eq_Gamma0 (by decide)]
    exact ⟨γ, hγ, rfl⟩
  rw [ModularForm.SL_slash]
  exact TauCeti.ModularForm.slash_eq_of_mem_adjoinNegOne (fun g hg ↦ f.slash_action_eq' g hg)
    even_two hmem

/-- For any `Γ` of determinant one, `±Γ` has determinant one too, so the comparison applies with
`Γ' = ±Γ`: in even weight `M_k(±Γ)` and `M_k(Γ)` have the same dimension, while in odd weight
`M_k(±Γ)` is zero. -/
example {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] {k : ℤ} :
    (Even k → Module.finrank ℂ (ModularForm Γ.adjoinNegOne k) =
      Module.finrank ℂ (ModularForm Γ k)) ∧
    (Odd k → ∀ f : ModularForm Γ.adjoinNegOne k, f = 0) :=
  ⟨fun hk ↦ ModularForm.finrank_eq_of_le_adjoinNegOne hk Γ.le_adjoinNegOne le_rfl,
    fun hk ↦ ModularForm.eq_zero_of_neg_one_mem Γ.neg_one_mem_adjoinNegOne hk⟩

end TauCeti.Examples.AdjoinNegOneForms
