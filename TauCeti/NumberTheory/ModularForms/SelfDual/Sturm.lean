/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.SelfDual
public import TauCeti.NumberTheory.ModularForms.SturmBound
import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# A finite test for self-duality

The finite test uses the width and Sturm length of a common level for a form and its
reflected conjugate. At a reflection-stable level one can use the original group.
If strict periods are dense, holomorphicity forces the form to be constant.

## Provenance

Ramin Takloo-Bighash and Xiangmiao Yin derived the finite test from Sturm uniqueness and
their all-coefficients criterion at the strict cusp width for arithmetic groups in
[AINTLIB #5216](https://github.com/CBirkbeck/AINTLIB/pull/5216).
[Tau Ceti #53242](https://github.com/TauCetiProject/TauCeti/pull/53242) extends it to any positive strict period.
-/

public section

open UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup TauCeti
open scoped MatrixGroups ModularForm Pointwise

namespace ModularFormClass

open Filter Complex Topology

private theorem exists_const_of_not_discrete_strictPeriods
    {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} (f : ModularForm Γ k)
    (hd : ¬ DiscreteTopology Γ.strictPeriods) : ∃ c : ℂ, ⇑f = fun _ ↦ c := by
  have hdense : Dense (Γ.strictPeriods : Set ℝ) :=
    AddSubgroup.dense_iff_not_isAddCyclic.mpr
      (hd ∘ AddSubgroup.isAddCyclic_iff_discreteTopology.mp)
  let g := f ∘ ofComplex
  have hg : AnalyticOnNhd ℂ g upperHalfPlaneSet :=
    (UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo f)).analyticOnNhd
      isOpen_upperHalfPlaneSet
  have ht : Tendsto (fun t : ℝ ↦ I + (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] I) := by
    have hc : Continuous (fun t : ℝ ↦ I + (t : ℂ)) := by fun_prop
    simpa only [ofReal_zero, add_zero] using (hc.continuousWithinAt (x := 0)).tendsto_nhdsWithin
      (s := ({0}ᶜ : Set ℝ)) (t := ({I}ᶜ : Set ℂ)) (fun t ht ↦ by simpa using ht)
  have hp : ∃ᶠ t in 𝓝[≠] (0 : ℝ), t ∈ Γ.strictPeriods :=
    mem_closure_ne_iff_frequently_within.mp ((hdense.sdiff_singleton 0) 0)
  have he := hg.eqOn_of_preconnected_of_frequently_eq (g := fun _ ↦ g I) analyticOnNhd_const
    (convex_halfSpace_im_gt 0).isPreconnected (z₀ := I) (by simp [upperHalfPlaneSet])
    (ht.frequently (hp.mono fun t ht ↦ SlashInvariantFormClass.periodic_comp_ofComplex f ht I))
  exact ⟨g I, funext fun z ↦ by simpa [g] using he z.im_pos⟩

private theorem qExpansion_const_coeff (h : ℝ) (c : ℂ) (n : ℕ) :
    (qExpansion h (fun _ ↦ c)).coeff n = if n = 0 then c else 0 := by
  have hc : cuspFunction h (fun _ ↦ c) = fun _ ↦ c := by
    funext q
    rcases eq_or_ne q 0 with rfl | hq
    · simpa [cuspFunction, Function.Periodic.cuspFunction] using!
        (tendsto_const_nhds (x := c) (f := 𝓝[≠] (0 : ℂ))).limUnder_eq
    · simp [cuspFunction, Function.Periodic.cuspFunction_eq_of_ne_zero h _ hq]
  rw [qExpansion_coeff, hc, iteratedDeriv_const]
  split_ifs <;> simp_all

/-- Test a form and its reflected conjugate on a common comparison level. The width and
the Sturm length are those of the comparison level `H`. -/
theorem isSelfDual_iff_forall_im_coeff_eq_zero_of_lt_sturmLength_of_le
    {Γ H : Subgroup (GL (Fin 2) ℝ)} [H.IsFiniteRelIndex 𝒮ℒ]
    (hΓ : H ≤ Γ) (hJ : H ≤ ConjAct.toConjAct J⁻¹ • Γ) {k : ℤ}
    {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F Γ k] (f : F) :
    IsSelfDual f ↔ ∀ n < ModularForm.sturmLength H k,
      ((qExpansion H.strictWidthInfty f).coeff n).im = 0 := by
  let g := modularForm f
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
        rw [ModularForm.qExpansion_conj hh hp, PowerSeries.coeff_map, ModularForm.coe_restrict]
        exact Complex.conj_eq_iff_im.mpr (hr n hn)
      rw [isSelfDual_iff_translate_eq, ModularForm.coe_translate]
      exact (ModularForm.coe_conj hJ g).symm.trans (congrArg DFunLike.coe he)
  · obtain ⟨c, hc⟩ := exists_const_of_not_discrete_strictPeriods (ModularForm.restrict hΓ g) hd
    change ⇑f = fun _ ↦ c at hc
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
      by_cases h : n = 0 <;> simp [qExpansion_const_coeff, h, hi]
    · intro hr
      simpa [qExpansion_const_coeff] using
        hr 0 (by simp [ModularForm.sturmLength_def])

/-- At a reflection-stable level, use the width and Sturm length of the original group. -/
theorem isSelfDual_iff_forall_im_coeff_eq_zero_of_lt_sturmLength
    {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsFiniteRelIndex 𝒮ℒ]
    (hJ : Γ ≤ ConjAct.toConjAct J⁻¹ • Γ) {k : ℤ}
    {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F Γ k] (f : F) :
    IsSelfDual f ↔ ∀ n < ModularForm.sturmLength Γ k,
      ((qExpansion Γ.strictWidthInfty f).coeff n).im = 0 :=
  isSelfDual_iff_forall_im_coeff_eq_zero_of_lt_sturmLength_of_le le_rfl hJ f

/-- For level Γ₁(N) the finite reality test uses the usual period-one expansion. -/
theorem isSelfDual_iff_forall_im_coeff_eq_zero_of_lt_sturmLength_Gamma1
    {N : ℕ} [NeZero N] {k : ℤ} {F : Type*} [FunLike F ℍ ℂ]
    [ModularFormClass F ((Gamma1 N).map (mapGL ℝ)) k] (f : F) :
    IsSelfDual f ↔ ∀ n < ModularForm.sturmLength ((Gamma1 N).map (mapGL ℝ)) k,
      ((qExpansion 1 f).coeff n).im = 0 := by
  simpa only [strictWidthInfty_Gamma1] using
    isSelfDual_iff_forall_im_coeff_eq_zero_of_lt_sturmLength (Gamma1_map_le_conjAct_inv_J N) f

end ModularFormClass

open ModularForm EisensteinSeries

private theorem fullLevel_le_conjAct_inv_J : 𝒮ℒ ≤ ConjAct.toConjAct J⁻¹ • 𝒮ℒ := by
  simpa only [Gamma1_one_map_eq_SL] using Gamma1_map_le_conjAct_inv_J 1

-- In weight four the constant term is the entire Sturm test.
example : sturmLength 𝒮ℒ 4 = 1 ∧ (qExpansion 1 E₄).coeff 0 = 1 ∧
    (qExpansion 1 (Complex.I • E₄)).coeff 0 = Complex.I ∧
    ¬ ModularFormClass.IsSelfDual (Complex.I • E₄) := by
  have h₀ : (qExpansion 1 E₄).coeff 0 = 1 := E_qExpansion_coeff_zero _ ⟨2, rfl⟩
  have hi : (qExpansion 1 (Complex.I • E₄)).coeff 0 = Complex.I := by
    simp [ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, h₀]
  have hlen : sturmLength 𝒮ℒ 4 = 1 := by norm_num [sturmLength_def, Subgroup.subgroupOf_self]
  refine ⟨hlen, h₀, hi, fun hf ↦ ?_⟩
  have hr := (ModularFormClass.isSelfDual_iff_forall_im_coeff_eq_zero_of_lt_sturmLength
    fullLevel_le_conjAct_inv_J _).mp hf 0 (by omega)
  simp [hi] at hr

-- In weight twelve the constant term of iΔ passes, but its last tested coefficient fails.
example : sturmLength 𝒮ℒ 12 = 2 ∧ (qExpansion 1 (Complex.I • CuspForm.discriminant)).coeff 0 = 0 ∧
    (qExpansion 1 (Complex.I • CuspForm.discriminant)).coeff 1 = Complex.I ∧
    ¬ ModularFormClass.IsSelfDual (Complex.I • CuspForm.discriminant) := by
  have hq := ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL Complex.I
    CuspForm.discriminant
  have h₁ : (qExpansion 1 (Complex.I • CuspForm.discriminant)).coeff 1 = Complex.I := by
    rw [hq, PowerSeries.coeff_smul, CuspForm.coe_discriminant,
      discriminant_qExpansion_coeff_one, smul_eq_mul, mul_one]
  have hlen : sturmLength 𝒮ℒ 12 = 2 := by norm_num [sturmLength_def, Subgroup.subgroupOf_self]
  refine ⟨hlen, ?_, h₁, fun hf ↦ ?_⟩
  · rw [hq, PowerSeries.coeff_smul, CuspForm.coe_discriminant,
      TauCeti.ModularForm.discriminant_qExpansion_coeff_zero, smul_zero]
  · have hr := (ModularFormClass.isSelfDual_iff_forall_im_coeff_eq_zero_of_lt_sturmLength
      fullLevel_le_conjAct_inv_J _).mp hf 1 (by omega)
    rw [Subgroup.strictWidthInfty_SL2Z, FunLike.coe_smul, h₁] at hr
    exact one_ne_zero hr
