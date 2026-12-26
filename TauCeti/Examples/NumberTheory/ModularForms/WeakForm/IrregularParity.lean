/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.WeakForm.IrregularParity
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Gamma1
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic

/-!
# Principal-part parity at the irregular cusp of `Γ₁(4)`

The cusp `1/2` of `Γ₁(4)` is irregular: for every `γ ∈ SL(2, ℤ)` whose lower-left entry is `2`
modulo `4`, the group contains `γ (-T) γ⁻¹` (`TauCeti.mul_neg_T_mul_inv_mem_Gamma1_four`). Since
`-1 ∉ Γ₁(4)`, odd-weight weak forms need not vanish, and at such `γ` their expansions in
`exp (π i τ)` have only odd exponents, the principal part included. The representative `γ` is
arbitrary in its class, and replacing it by `-γ` or `γ Tʲ` acts on the principal part by `-1` or by
a phase twist. At the regular cusp `∞` an even-weight weak form has only even exponents in
`exp (π i τ)`, which is read off through `±Γ₁(4)`.
-/

public section

open UpperHalfPlane TauCeti TauCeti.UpperHalfPlane CongruenceSubgroup ModularGroup
open scoped MatrixGroups ModularForm

namespace TauCeti.Examples.IrregularParity

/-- At every representative of the cusp `1/2` of `Γ₁(4)`, an odd-weight weak form has vanishing
Laurent coefficients in even degrees, in `exp (π i τ)`. -/
example {k : ℤ} (hk : Odd k) {f : ℍ → ℂ} (hf : IsWeakForm (Gamma1 4) k f) {γ : SL(2, ℤ)}
    (hγ : ((γ 1 0 : ℤ) : ZMod 4) = 2) {n : ℤ} (hn : Even n) :
    (laurentQExpansion 2 (f ∣[k] γ)).coeff n = 0 := by
  have H := hf.laurentQExpansion_coeff_slash_eq_zero (h := 1) (n := n)
    (by simpa only [pow_one] using mul_neg_T_mul_inv_mem_Gamma1_four hγ)
    (by simp [hn, Int.not_even_iff_odd.mpr hk])
  simpa using H

/-- Its principal part there is odd: `principalSign` acts by `-1`, so the even projection kills
it. -/
example {k : ℤ} (hk : Odd k) {f : ℍ → ℂ} (hf : IsWeakForm (Gamma1 4) k f) {γ : SL(2, ℤ)}
    (hγ : ((γ 1 0 : ℤ) : ZMod 4) = 2) :
    principalPart 2 (f ∣[k] γ) ∈ principalSign.eigenspace (-1) ∧
      Module.End.eigenProjOfInvolutive principalSign_involutive (one_mul 1)
        (principalPart 2 (f ∣[k] γ)) = 0 := by
  have h2 : (2 : ℝ) = 2 * ((1 : ℕ) : ℝ) := by norm_num
  have hmem := hf.principalPart_slash_mem_eigenspace (h := 1)
    (by simpa only [pow_one] using mul_neg_T_mul_inv_mem_Gamma1_four hγ)
  rw [hk.neg_one_zpow, ← h2] at hmem
  exact ⟨hmem, Module.End.eigenProjOfInvolutive_apply_of_mem_neg _ _ (by norm_num) ⟨_, hmem⟩⟩

/-- Replacing the representative `γ` by `-γ` negates the principal part in odd weight, and
replacing it by `γ T` twists it by `𝕢 2 1 = -1`, which is again negation on odd principal parts. -/
example {k : ℤ} (hk : Odd k) {f : ℍ → ℂ} (hf : IsWeakForm (Gamma1 4) k f) {γ : SL(2, ℤ)}
    (hγ : ((γ 1 0 : ℤ) : ZMod 4) = 2) :
    principalPart 2 (f ∣[k] (-γ)) = -principalPart 2 (f ∣[k] γ) ∧
      principalPart 2 (f ∣[k] (γ * T ^ (1 : ℤ))) = -principalPart 2 (f ∣[k] γ) := by
  have h2 : (2 : ℝ) = 2 * ((1 : ℕ) : ℝ) := by norm_num
  have hΓ : γ * -(T ^ 1) * γ⁻¹ ∈ Gamma1 4 := by
    simpa only [pow_one] using mul_neg_T_mul_inv_mem_Gamma1_four hγ
  have hneg := hf.principalPart_slash_neg (h := 1) hΓ
  have htw := hf.principalPart_slash_mul_T_zpow one_pos hΓ 1
  have hsign := hf.principalSign_principalPart_slash (h := 1) hΓ
  have hq : Function.Periodic.qParam 2 1 = -1 := by
    simpa [Function.Periodic.qParam] using
      Function.Periodic.qParam_add_half_period (h := 1) one_ne_zero (0 : ℂ)
  have hu : Units.mk0 (Function.Periodic.qParam (2 * ((1 : ℕ) : ℝ)) ((1 : ℤ) : ℝ))
      (Function.Periodic.qParam_ne_zero _) = -1 :=
    Units.ext (by simpa using hq)
  rw [hu, principalTwist_neg_one] at htw
  rw [hk.neg_one_zpow, neg_one_smul] at hneg hsign
  rw [← h2] at hneg htw hsign
  exact ⟨hneg, htw.trans hsign⟩

/-- At the regular cusp `∞`, an even-weight weak form on `Γ₁(4)` has only even exponents in
`exp (π i τ)`: its principal part at period `2` is fixed by `principalSign`. -/
example {k : ℤ} (hk : Even k) {f : ℍ → ℂ} (hf : IsWeakForm (Gamma1 4) k f) :
    principalPart 2 f ∈ principalSign.eigenspace 1 := by
  have hT : (1 : SL(2, ℤ)) * T ^ 1 * 1⁻¹ ∈ Gamma1 4 := by
    simp
  simpa using hf.principalPart_slash_mem_eigenspace_one_of_even hk (h := 1) hT

end TauCeti.Examples.IrregularParity
