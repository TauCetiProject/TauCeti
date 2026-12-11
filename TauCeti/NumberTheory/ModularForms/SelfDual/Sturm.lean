/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.SelfDual
public import TauCeti.NumberTheory.ModularForms.SturmBound
import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion

/-!
# A finite test for self-duality

The finite test uses the width and Sturm length of a common level for a form and its
reflected conjugate. At a reflection-stable level one can use the original group.
For nondiscrete strict periods,
`ModularFormClass.exists_const_of_not_discreteTopology_strictPeriods` reduces the test
to the reality of the constant term.

## Provenance

Ramin Takloo-Bighash and Xiangmiao Yin derived the finite test from Sturm uniqueness and
their all-coefficients criterion at the strict cusp width for arithmetic groups in
[AINTLIB #5216](https://github.com/CBirkbeck/AINTLIB/pull/5216).
The theorem `ModularFormClass.isSelfDual_iff_forall_im_coeff_eq_zero` in
`TauCeti.NumberTheory.ModularForms.SelfDual` gives the all-coefficients criterion at every
positive strict period.
-/

public section

open UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup TauCeti
open scoped MatrixGroups ModularForm Pointwise

namespace ModularFormClass

/-- Let `H` lie in both `Γ` and its reflected conjugate `J⁻¹ΓJ`, with `H ∩ SL₂(ℤ)` of finite
index in `SL₂(ℤ)`. A weight-`k` form `f` on `Γ` is self-dual if and only if every coefficient of
its expansion at `H.strictWidthInfty` with index `n < ModularForm.sturmLength H k` is real. -/
theorem isSelfDual_iff_forall_lt_sturmLength_im_coeff_eq_zero_of_le
    {Γ H : Subgroup (GL (Fin 2) ℝ)} [H.IsFiniteRelIndex 𝒮ℒ]
    (hΓ : H ≤ Γ) (hJ : H ≤ ConjAct.toConjAct J⁻¹ • Γ) {k : ℤ}
    {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F Γ k] (f : F) :
    IsSelfDual f ↔ ∀ n < ModularForm.sturmLength H k,
      ((qExpansion H.strictWidthInfty f).coeff n).im = 0 := by
  let g := modularForm f
  have hg : ⇑g = ⇑f := coe_modularForm f
  by_cases hd : DiscreteTopology H.strictPeriods
  · have hh := TauCeti.Subgroup.strictWidthInfty_pos_of_finiteRelIndex (𝒢 := H)
    have hp : H.strictWidthInfty ∈ Γ.strictPeriods := hΓ H.strictWidthInfty_mem_strictPeriods
    constructor
    · intro hf n _
      exact (isSelfDual_iff_forall_im_coeff_eq_zero f hh hp).1 hf n
    · intro hr
      have he : ModularForm.conj hJ g = ModularForm.restrict hΓ g := by
        apply ModularForm.eq_of_coeff_eq_of_lt_sturmLength
        intro n hn
        rw [ModularForm.qExpansion_conj hh hp, PowerSeries.coeff_map, ModularForm.coe_restrict,
          hg]
        exact Complex.conj_eq_iff_im.mpr (hr n hn)
      rw [isSelfDual_iff_translate_eq, ModularForm.coe_translate]
      simpa only [ModularForm.coe_restrict, hg] using
        (ModularForm.coe_conj hJ g).symm.trans (congrArg DFunLike.coe he)
  · obtain ⟨c, hc⟩ := exists_const_of_not_discreteTopology_strictPeriods
      (ModularForm.restrict hΓ g) hd
    simp only [ModularForm.coe_restrict, hg] at hc
    have hfix : IsSelfDual f ↔ c.im = 0 := by
      rw [isSelfDual_iff_translate_eq, ModularForm.coe_translate, hc]
      constructor
      · intro he
        apply Complex.conj_eq_iff_im.mp
        simpa only [TauCeti.UpperHalfPlane.slash_J_apply] using congrFun he UpperHalfPlane.I
      · intro hi
        funext z
        simpa only [TauCeti.UpperHalfPlane.slash_J_apply] using Complex.conj_eq_iff_im.mpr hi
    rw [hfix, hc]
    constructor
    · intro hi n _
      by_cases h : n = 0 <;> simp [PowerSeries.coeff_C, h, hi]
    · intro hr
      simpa using hr 0 (by simp [ModularForm.sturmLength_def])

/-- At a reflection-stable level, use the width and Sturm length of the original group. -/
theorem isSelfDual_iff_forall_lt_sturmLength_im_coeff_eq_zero
    {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsFiniteRelIndex 𝒮ℒ]
    (hJ : Γ ≤ ConjAct.toConjAct J⁻¹ • Γ) {k : ℤ}
    {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F Γ k] (f : F) :
    IsSelfDual f ↔ ∀ n < ModularForm.sturmLength Γ k,
      ((qExpansion Γ.strictWidthInfty f).coeff n).im = 0 :=
  isSelfDual_iff_forall_lt_sturmLength_im_coeff_eq_zero_of_le le_rfl hJ f

/-- For level Γ₁(N) the finite reality test uses the usual period-one expansion. -/
theorem isSelfDual_iff_forall_lt_sturmLength_im_coeff_eq_zero_Gamma1
    {N : ℕ} [NeZero N] {k : ℤ} {F : Type*} [FunLike F ℍ ℂ]
    [ModularFormClass F ((Gamma1 N).map (mapGL ℝ)) k] (f : F) :
    IsSelfDual f ↔ ∀ n < ModularForm.sturmLength ((Gamma1 N).map (mapGL ℝ)) k,
      ((qExpansion 1 f).coeff n).im = 0 := by
  simpa only [strictWidthInfty_Gamma1] using
    isSelfDual_iff_forall_lt_sturmLength_im_coeff_eq_zero (Gamma1_map_le_conjAct_inv_J N) f

end ModularFormClass

open ModularForm EisensteinSeries

-- In weight four the constant term is the entire Sturm test.
example : sturmLength 𝒮ℒ 4 = 1 ∧ (qExpansion 1 E₄).coeff 0 = 1 ∧
    (qExpansion 1 (Complex.I • E₄)).coeff 0 = Complex.I ∧
    ¬ ModularFormClass.IsSelfDual (Complex.I • E₄) := by
  have h₀ : (qExpansion 1 E₄).coeff 0 = 1 := E_qExpansion_coeff_zero _ ⟨2, rfl⟩
  have hi : (qExpansion 1 (Complex.I • E₄)).coeff 0 = Complex.I := by
    simp [ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, h₀]
  have hlen : sturmLength 𝒮ℒ 4 = 1 := by norm_num [sturmLength_def, Subgroup.subgroupOf_self]
  refine ⟨hlen, h₀, hi, fun hf ↦ ?_⟩
  have hr := (ModularFormClass.isSelfDual_iff_forall_lt_sturmLength_im_coeff_eq_zero
    SL_le_conjAct_inv_J _).mp hf 0 (by omega)
  simp [hi] at hr

-- In weight twelve the constant term of iΔ passes, but its last tested coefficient fails.
example : sturmLength 𝒮ℒ 12 = 2 ∧ (qExpansion 1 (Complex.I • CuspForm.discriminant)).coeff 0 = 0 ∧
    (qExpansion 1 (Complex.I • CuspForm.discriminant)).coeff 1 = Complex.I ∧
    ¬ ModularFormClass.IsSelfDual (Complex.I • CuspForm.discriminant) := by
  have hq (n : ℕ) : (qExpansion 1 (Complex.I • CuspForm.discriminant)).coeff n =
      Complex.I * (qExpansion 1 discriminant).coeff n := by
    rw [ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, PowerSeries.coeff_smul,
      CuspForm.coe_discriminant, smul_eq_mul]
  have h₁ : (qExpansion 1 (Complex.I • CuspForm.discriminant)).coeff 1 = Complex.I := by
    simp only [hq, discriminant_qExpansion_coeff_one, mul_one]
  have hlen : sturmLength 𝒮ℒ 12 = 2 := by norm_num [sturmLength_def, Subgroup.subgroupOf_self]
  refine ⟨hlen, ?_, h₁, fun hf ↦ ?_⟩
  · simp only [hq, TauCeti.ModularForm.discriminant_qExpansion_coeff_zero, mul_zero]
  · have hr := (ModularFormClass.isSelfDual_iff_forall_lt_sturmLength_im_coeff_eq_zero
      SL_le_conjAct_inv_J _).mp hf 1 (by omega)
    simp only [Subgroup.strictWidthInfty_SL2Z, FunLike.coe_smul, h₁, Complex.I_im,
      one_ne_zero] at hr

-- At full level the normalized Eisenstein series `E_k` is fixed for every even `k ≥ 4`: its
-- coefficients `1` and `-(2k / B_k) σ_{k-1}(n)` are rational.
example {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k) : ModularFormClass.IsSelfDual (E hk) := by
  refine (ModularFormClass.isSelfDual_iff_forall_im_coeff_eq_zero _ one_pos
    one_mem_strictPeriods_SL).mpr fun n ↦ ?_
  rw [E_qExpansion_coeff hk hk2]
  split_ifs <;> simp
