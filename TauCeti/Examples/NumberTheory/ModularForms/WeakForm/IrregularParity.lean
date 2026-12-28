/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.WeakForm.IrregularParity
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Gamma1
import TauCeti.NumberTheory.ModularForms.Cusps.ConstantTerm

/-!
# Laurent parity at the irregular cusp of `Γ₁(4)`

The cusp `1/2` of `Γ₁(4)` is irregular: for every `γ ∈ SL(2, ℤ)` whose lower-left entry is `2`
modulo `4`, the group contains `γ (-T) γ⁻¹` (`TauCeti.mul_neg_T_mul_inv_mem_Gamma1_four`). Since
`-1 ∉ Γ₁(4)`, odd-weight weak forms need not vanish, and at such `γ` their expansions in
`exp (π i τ)` have only odd exponents. Replacing `γ` by `-γ` scales its principal part by `-1`,
while replacing it by `γ Tʲ` gives the root-of-unity twist from the general representative
transport law. At the regular cusp `∞`, every odd coefficient of an even-weight weak form's
Laurent expansion in `exp (π i τ)` vanishes, read through `±Γ₁(4)`.
-/

public section

open UpperHalfPlane TauCeti TauCeti.UpperHalfPlane CongruenceSubgroup ModularGroup
  Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm Pointwise

namespace TauCeti.Examples.IrregularParity

/-- Every representative of the cusp `1/2` sees the negative translation `-T`. -/
theorem conj_mem {γ : SL(2, ℤ)} (hγ : ((γ 1 0 : ℤ) : ZMod 4) = 2) :
    γ * -(T ^ 1) * γ⁻¹ ∈ Gamma1 4 := by
  rw [pow_one]
  exact mul_neg_T_mul_inv_mem_Gamma1_four hγ

/-- At every representative of the cusp `1/2` of `Γ₁(4)`, an odd-weight weak form has vanishing
Laurent coefficients in even degrees, in `exp (π i τ)`. -/
example {k : ℤ} (hk : Odd k) {f : ℍ → ℂ} (hf : IsWeakForm (Gamma1 4) k f) {γ : SL(2, ℤ)}
    (hγ : ((γ 1 0 : ℤ) : ZMod 4) = 2) {n : ℤ} (hn : Even n) :
    (laurentQExpansion 2 (f ∣[k] γ)).coeff n = 0 := by
  have H := hf.laurentQExpansion_coeff_slash_eq_zero (h := 1) (conj_mem hγ) (n := n)
    (by simp [hn, Int.not_even_iff_odd.mpr hk])
  simpa using H

/-- Representative changes use only periodicity: `-γ` gives the weight sign, and `γ T` gives
the corresponding root-of-unity twist. -/
example {k : ℤ} (hk : Odd k) {f : ℍ → ℂ} (hf : IsWeakForm (Gamma1 4) k f) {γ : SL(2, ℤ)}
    (hγ : ((γ 1 0 : ℤ) : ZMod 4) = 2) :
    principalPart 2 (f ∣[k] (-γ)) = -principalPart 2 (f ∣[k] γ) ∧
      principalPart 2 (f ∣[k] (γ * T ^ (1 : ℤ))) =
        principalTwist (Units.mk0 (Function.Periodic.qParam 2 (1 : ℝ))
          (Function.Periodic.qParam_ne_zero _)) (principalPart 2 (f ∣[k] γ)) := by
  have hΓ : γ * -(T ^ 1) * γ⁻¹ ∈ Gamma1 4 := by
    simpa only [pow_one] using mul_neg_T_mul_inv_mem_Gamma1_four hγ
  have hper : Function.Periodic ((f ∣[k] γ) ∘ ofComplex) (2 : ℂ) := by
    simpa using TauCeti.IsWeakForm.periodic_slash_two_mul hf.slash_eq hΓ
  have hneg := hf.principalPart_slash_neg hper
  have htw := hf.principalPart_slash_mul_T_zpow (p := 2) (by norm_num) hper 1
  rw [hk.neg_one_zpow, neg_one_smul] at hneg
  exact ⟨hneg, by simpa only [Int.cast_one] using htw⟩

/-- The full strict-width power series, not merely its principal part, changes by rescaling when
the representative is replaced by `γ Tʲ`. -/
example {k : ℤ} (f : ModularForm ((Gamma1 4).map (mapGL ℝ)) k) (γ : SL(2, ℤ)) (j : ℤ) :
    ModularForm.qExpansionAt (γ * T ^ j) f = PowerSeries.rescale
      (Function.Periodic.qParam
        (ConjAct.toConjAct (mapGL ℝ γ)⁻¹ • (Gamma1 4).map (mapGL ℝ)).strictWidthInfty j)
      (ModularForm.qExpansionAt γ f) :=
  ModularForm.qExpansionAt_mul_T_zpow γ j f

/-- At the regular cusp `∞`, every odd Laurent coefficient of an even-weight weak form on
`Γ₁(4)` vanishes in the doubled-width parameter `exp (π i τ)`. -/
example {k : ℤ} (hk : Even k) {f : ℍ → ℂ} (hf : IsWeakForm (Gamma1 4) k f) {n : ℤ}
    (hn : ¬ Even n) : (laurentQExpansion 2 f).coeff n = 0 := by
  have hT : (1 : SL(2, ℤ)) * T ^ 1 * 1⁻¹ ∈ Gamma1 4 := by simp
  simpa using hf.laurentQExpansion_coeff_slash_eq_zero_of_even
    (g := (1 : SL(2, ℤ))) (h := 1) hk hT hn

end TauCeti.Examples.IrregularParity
