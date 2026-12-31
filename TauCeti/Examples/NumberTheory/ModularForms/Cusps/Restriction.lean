/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.NumberTheory.ModularForms.Cusps.ConstantTerm
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic

/-!
# Checks: expansions under restriction from `Γ(2)` to `Γ(4)`

`Γ(4) ≤ Γ(2)` are normal in `SL(2, ℤ)`, so every cusp has strict width `4` for `Γ(4)` and `2` for
`Γ(2)`; here `-I ∈ Γ(2)` but `-I ∉ Γ(4)`. The ratio `m = 2` is forced by the widths, and the
expansion at any representative of a form on `Γ(2)`, regarded as a form on `Γ(4)`, has the
coefficients of the `Γ(2)` expansion at the even places and zeros at the odd places. Restricting a
level-one form to `Γ(2)` gives, at every cusp, its expansion at `∞` in `q ^ 2`.

After adjoining `-I`, the strict widths are the effective widths of the original groups.
In these widths the coordinate power at a level map gives the same substitution on the
completed series of the restricted form. This is the local analytic form of cusp ramification
under a level map at a common cusp representative.

## References

* [F. Diamond and J. Shurman, *A First Course in Modular Forms*][diamondshurman2005], §§2.4, 3.1.
-/

public section

open UpperHalfPlane ModularGroup Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm Pointwise

namespace TauCeti.Examples.QExpansionRestriction

/-- Restricting a form on `Γ(2)` to `Γ(4)` doubles the exponents of its expansion at every cusp:
the coefficient of `q ^ (2 n)` is that of `q ^ n` before restriction, and the odd ones vanish. -/
example {k : ℤ} (f : ModularForm ((CongruenceSubgroup.Gamma 2).map (mapGL ℝ)) k) (γ : SL(2, ℤ))
    (n : ℕ) :
    let f' := ModularForm.restrict (Subgroup.map_mono
      (CongruenceSubgroup.Gamma_le_Gamma_of_dvd (by norm_num : 2 ∣ 4))) f
    (ModularForm.qExpansionAt γ f').coeff (2 * n) = (ModularForm.qExpansionAt γ f).coeff n ∧
      (ModularForm.qExpansionAt γ f').coeff (2 * n + 1) = 0 := by
  intro f'
  have hconj (N : ℕ) : (ConjAct.toConjAct (mapGL ℝ γ)⁻¹ •
      (CongruenceSubgroup.Gamma N).map (mapGL ℝ)).strictWidthInfty = N := by
    rw [CongruenceSubgroup.Gamma_map_inv_conjAct_eq]
    exact_mod_cast CongruenceSubgroup.strictWidthInfty_Gamma N
  obtain ⟨m, hm, hw, he⟩ := ModularForm.exists_qExpansionAt_restrict_eq_expand
    (Subgroup.map_mono (CongruenceSubgroup.Gamma_le_Gamma_of_dvd (by norm_num : 2 ∣ 4))) γ f
  rw [hconj, hconj] at hw
  push_cast at hw
  obtain rfl : m = 2 := by exact_mod_cast (by linarith : (m : ℝ) = 2)
  refine ⟨?_, ?_⟩
  · rw [he, PowerSeries.coeff_expand_mul]
  · rw [he, PowerSeries.coeff_expand_of_not_dvd]
    omega

/-- Restricting a level-one form to `Γ(2)` gives, at every cusp, its `q`-expansion at `∞` in the
variable `q ^ 2`. -/
example {k : ℤ} (f : ModularForm 𝒮ℒ k) (γ : SL(2, ℤ)) :
    let f' := ModularForm.restrict (Subgroup.map_le_range (mapGL ℝ) (CongruenceSubgroup.Gamma 2)) f
    ModularForm.qExpansionAt γ f' =
      PowerSeries.expand 2 two_ne_zero (UpperHalfPlane.qExpansion 1 f) := by
  intro f'
  have h2 : (ConjAct.toConjAct (mapGL ℝ γ)⁻¹ •
      (CongruenceSubgroup.Gamma 2).map (mapGL ℝ)).strictWidthInfty = 2 := by
    rw [CongruenceSubgroup.Gamma_map_inv_conjAct_eq]
    exact_mod_cast CongruenceSubgroup.strictWidthInfty_Gamma 2
  have hone : (ConjAct.toConjAct (mapGL ℝ γ)⁻¹ • 𝒮ℒ).strictWidthInfty = 1 := by
    rw [Subgroup.conjAct_pointwise_smul_eq_self (Subgroup.inv_mem _
      (Subgroup.le_normalizer (show mapGL ℝ γ ∈ 𝒮ℒ from ⟨γ, rfl⟩))),
      Subgroup.strictWidthInfty_SL2Z]
  obtain ⟨m, hm, hw, he⟩ := ModularForm.exists_qExpansionAt_restrict_eq_expand
    (Subgroup.map_le_range (mapGL ℝ) (CongruenceSubgroup.Gamma 2)) γ f
  rw [h2, hone, mul_one] at hw
  obtain rfl : m = 2 := by exact_mod_cast hw.symm
  rw [he, ModularForm.qExpansionAt_SL2Z]

/-- In the effective cusp coordinates, restriction pulls the `q`-expansion back along the
same power map that pulls back the parameter. The two groups use the same cusp representative. -/
example {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] [Γ'.HasDetOne]
    [Γ.IsArithmetic] [Γ'.IsArithmetic] {k : ℤ} (h : Γ' ≤ Γ) (γ : SL(2, ℤ))
    (f : ModularForm Γ.adjoinNegOne k) :
    let w := (ConjAct.toConjAct (mapGL ℝ γ)⁻¹ • Γ).widthInfty
    let w' := (ConjAct.toConjAct (mapGL ℝ γ)⁻¹ • Γ').widthInfty
    ∃ (m : ℕ) (hm : 0 < m), w' = m * w ∧
      (∀ z : ℂ, Function.Periodic.qParam w z = Function.Periodic.qParam w' z ^ m) ∧
      ModularForm.qExpansionAt γ (ModularForm.restrict (Subgroup.adjoinNegOne_mono h) f) =
        PowerSeries.expand m hm.ne' (ModularForm.qExpansionAt γ f) := by
  intro w w'
  obtain ⟨m, hm, hw, he⟩ :=
    ModularForm.exists_qExpansionAt_restrict_eq_expand (Subgroup.adjoinNegOne_mono h) γ f
  have hwidth : w' = m * w := by
    simpa only [w, w', Subgroup.widthInfty, Subgroup.adjoinNegOne_conj] using hw
  refine ⟨m, hm, hwidth, fun z ↦ ?_, he⟩
  rw [hwidth]
  exact (TauCeti.Periodic.qParam_nat_mul_pow hm.ne' z).symm

end TauCeti.Examples.QExpansionRestriction
