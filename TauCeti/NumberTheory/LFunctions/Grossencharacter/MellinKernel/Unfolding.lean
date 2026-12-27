/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Grossencharacter.Data
public import TauCeti.NumberTheory.LFunctions.Grossencharacter.MellinKernel.Basic
import Mathlib.LinearAlgebra.Countable
import TauCeti.Analysis.SpecialFunctions.Gamma.Archimedean
import TauCeti.NumberTheory.LFunctions.DedekindZeta.Unfolding
import TauCeti.NumberTheory.LFunctions.Grossencharacter.Theta.Scaling
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.FundamentalCone
import TauCeti.RingTheory.FractionalIdeal.Norm

/-!
# Unfolding the twisted theta integral

The integral of the centered, weighted twisted theta series over the cone above a unit
fundamental domain is a sum of archimedean gamma integrals, one per integral ideal in the
inverse ideal class. The finite character and harmonic polynomial together give the same unit
scaling as the archimedean weight. This lets one sum over the unit multiples of a generator
by integrating over the full positive orthant.

The radial Mellin substitution absorbs the norm of the fractional ideal and the powers of two
from the Euclidean covolume and the complex-place gamma integrals. The Mellin transform of the
centered kernel then gives the completed primitive unitary Dirichlet series of the inverse
ideal class, multiplied by the unitary character of the fractional ideal.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VII, (8.2)–(8.3).
-/

public section

noncomputable section

open Complex MeasureTheory Set IsDedekindDomain NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
open scoped NumberField nonZeroDivisors

namespace TauCeti.LFunctions.Grossencharacter

open GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {𝔪 : Modulus K}

private def weightedGaussian (χ : Grossencharacter K 𝔪) (s : ℂ) (a : K) (y : realSpace K) : ℂ :=
  (χ.primitive.finiteCharacterField a * χ.harmonicFactor (mixedEmbedding K a)) *
    (archGaussian y (mixedEmbedding K a) * (χ.archWeight y : ℂ) * (archNorm y : ℂ) ^ (s / 2))

private theorem weightedGaussian_unit_smul (χ : Grossencharacter K 𝔪) (s : ℂ)
    (u : (𝓞 K)ˣ) (a : K) (y : realSpace K) :
    weightedGaussian χ s (u • a) y = weightedGaussian χ s a (unitScale u y) := by
  rw [weightedGaussian, weightedGaussian, χ.finiteCharacterField_mul_harmonicFactor_unit_smul,
    mixedEmbedding_units_smul, archGaussian_unit_smul, archWeight_unitScale, archNorm_unitScale,
    ofReal_mul]
  ring

private theorem weightedGammaConverges (χ : Grossencharacter K 𝔪) {s : ℂ} (hs : 0 < s.re)
    (w : InfinitePlace K) : 0 < (mult w : ℝ) * s.re + χ.harmonicExponent w := by
  exact add_pos_of_pos_of_nonneg
    (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero mult_ne_zero)) hs) (Nat.cast_nonneg _)

private theorem integrable_weightedGaussian (χ : Grossencharacter K 𝔪)
    {s : ℂ} (hs : 0 < s.re) {a : K} (ha : a ≠ 0) :
    Integrable (weightedGaussian χ s a) (archHaar K) := by
  have hn : mixedEmbedding.norm (mixedEmbedding K a) ≠ 0 :=
    (norm_eq_zero_iff' ⟨a, rfl⟩).not.mpr
      ((map_eq_zero_iff _ (mixedEmbedding_injective K)).not.mpr ha)
  exact (χ.integrable_archGaussian_mul_archWeight_mul_archNorm_cpow hn
    (weightedGammaConverges χ hs)).const_mul _

private theorem integral_weightedGaussian (χ : Grossencharacter K 𝔪)
    (a : K) {s : ℂ} (hs : 0 < s.re) :
    ∫ y, weightedGaussian χ s a y ∂archHaar K =
      (∏ w : InfinitePlace K, Gammaℝ (mult w * s + χ.harmonicExponent w)) *
        (χ.primitive.finiteCharacterField a * χ.harmonicFactor (mixedEmbedding K a) *
          ((‖χ.harmonicFactor (mixedEmbedding K a)‖ : ℝ) : ℂ)⁻¹ *
          (mixedEmbedding.norm (mixedEmbedding K a) : ℂ) ^ (-s)) := by
  simp only [weightedGaussian]
  rw [integral_const_mul,
    χ.integral_archGaussian_mul_archWeight_mul_archNorm_cpow _ (weightedGammaConverges χ hs),
    χ.norm_harmonicFactor]
  ring

private abbrev IdealPoint (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) := (J : Submodule (𝓞 K) K)

private abbrev NonzeroIdealPoint (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :=
  {a : IdealPoint J // (a : K) ≠ 0}

private def nonzeroIdealPointEquiv (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    NonzeroIdealPoint J ≃ {z : idealLattice K J // z ≠ 0} :=
  Equiv.subtypeEquiv (idealLatticeEquiv J) fun a ↦ by
    have h := (Submodule.coe_eq_zero (p := idealLattice K J) (x := idealLatticeEquiv J a)).not
    rw [coe_idealLatticeEquiv, map_eq_zero_iff _ (mixedEmbedding_injective K)] at h
    exact h

private theorem coe_nonzeroIdealPointEquiv (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (a : NonzeroIdealPoint J) :
    (((nonzeroIdealPointEquiv J a).val : idealLattice K J) : mixedSpace K) =
      mixedEmbedding K (a.val : K) :=
  coe_idealLatticeEquiv J a.val

private abbrev InverseClassIdeal (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :=
  {b : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 b = (ClassGroup.mk K J)⁻¹}

private def idealOrbitEquiv (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    InverseClassIdeal J × (𝓞 K)ˣ ≃ NonzeroIdealPoint J :=
  (idealLatticeNeZeroEquiv J).trans (nonzeroIdealPointEquiv J).symm

private theorem coe_idealOrbitEquiv (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (p : InverseClassIdeal J × (𝓞 K)ˣ) :
    ((idealOrbitEquiv J p).val : K) = p.2 • coneGen J p.1 := by
  apply mixedEmbedding_injective K
  rw [← coe_nonzeroIdealPointEquiv, mixedEmbedding_units_smul,
    ← coe_idealLatticeNeZeroEquiv J p]
  exact congrArg (fun z : {z : idealLattice K J // z ≠ 0} ↦ (z.val : mixedSpace K))
    ((nonzeroIdealPointEquiv J).apply_symm_apply _)

private theorem tsum_weightedGaussian_eq (χ : Grossencharacter K 𝔪)
    (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (s : ℂ) (y : realSpace K) :
    (∑' a : NonzeroIdealPoint J, weightedGaussian χ s (a.val : K) y) =
      (archNorm y : ℂ) ^ (s / 2) *
        ((χ.archWeight y : ℂ) * (χ.heckeTheta J y - χ.heckeEpsilon)) := by
  classical
  refine (tsum_subtype {a : IdealPoint J | (a : K) ≠ 0}
    (fun a ↦ weightedGaussian χ s (a : K) y)).trans ?_
  have h (a : IdealPoint J) :
      {a : IdealPoint J | (a : K) ≠ 0}.indicator (fun b ↦ weightedGaussian χ s (b : K) y) a =
        weightedGaussian χ s (a : K) y := by
    by_cases ha : (a : K) = 0
    · simp [ha, weightedGaussian]
    · exact indicator_of_mem ha _
  simp only [h, heckeTheta_def, add_sub_cancel_left, ← tsum_mul_left]
  refine tsum_congr fun a ↦ ?_
  unfold weightedGaussian
  ring

private theorem norm_weightedGaussian_le (χ : Grossencharacter K 𝔪) (s : ℂ)
    (a : K) (y : realSpace K) {C : ℝ}
    (h : ‖(χ.archWeight y : ℂ) * χ.harmonicFactor (mixedEmbedding K a) *
      archGaussian y (mixedEmbedding K a)‖ ≤
      C * ‖archGaussian ((1 / 2 : ℝ) • y) (mixedEmbedding K a)‖) :
    ‖weightedGaussian χ s a y‖ ≤ C * ‖(archNorm y : ℂ) ^ (s / 2)‖ *
      ‖archGaussian ((1 / 2 : ℝ) • y) (mixedEmbedding K a)‖ := by
  calc
    _ = ‖χ.primitive.finiteCharacterField a‖ *
        ‖(χ.archWeight y : ℂ) * χ.harmonicFactor (mixedEmbedding K a) *
          archGaussian y (mixedEmbedding K a)‖ *
        ‖(archNorm y : ℂ) ^ (s / 2)‖ := by simp only [weightedGaussian, norm_mul]; ring
    _ ≤ _ := by
      have ha := χ.primitive.norm_finiteCharacterField_le a
      refine (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (norm_nonneg _) ha).trans h)
        (norm_nonneg _)).trans_eq ?_
      ring

private theorem summable_integral_norm_weightedGaussian (χ : Grossencharacter K 𝔪)
    (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    {s : ℂ} (hs : 1 < s.re) :
    Summable fun a : NonzeroIdealPoint J ↦
      ∫ y in unitCone D, ‖weightedGaussian χ s (a.val : K) y‖ ∂archHaar K := by
  classical
  obtain ⟨C, hC, hbound⟩ := χ.exists_norm_archWeight_mul_harmonicFactor_mul_archGaussian_le
  let c : ℝ := 1 / 2
  let g : realSpace K → ℝ := fun y ↦
    C * ‖(archNorm y : ℂ) ^ (s / 2) *
      (latticeTheta (idealLattice K J) (c • y) - 1)‖
  have hg : IntegrableOn g (unitCone D) (archHaar K) :=
    (integrableOn_unitCone_archNorm_cpow_mul_latticeTheta_smul_sub_one J hD hs
      (c := c) (by norm_num [c])).norm.const_mul C
  have hInt (a : NonzeroIdealPoint J) :=
    (integrable_weightedGaussian χ (zero_lt_one.trans hs) a.property).integrableOn
    (s := unitCone D)
  refine summable_of_sum_le (c := ∫ y in unitCone D, g y ∂archHaar K)
    (fun a ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun t ↦ ?_
  rw [← integral_finsetSum t fun a _ ↦ (hInt a).norm]
  refine integral_mono_ae (integrable_finsetSum t fun a _ ↦ (hInt a).norm) hg ?_
  filter_upwards [ae_restrict_mem (measurableSet_unitCone hD.measurableSet)] with y hy
  have hypos := (mem_unitCone.mp hy).1
  have hcpos (w : InfinitePlace K) : 0 < (c • y) w :=
    mul_pos (by norm_num [c]) (hypos w)
  let f : NonzeroIdealPoint J → ℂ := fun a ↦ archGaussian (c • y) (mixedEmbedding K (a.val : K))
  have hf : Summable f := by
    simpa only [f, Function.comp_def, coe_nonzeroIdealPointEquiv] using
      (nonzeroIdealPointEquiv J).summable_iff.mpr
        ((summable_archGaussian (idealLattice K J) (c • y) hcpos).subtype
          (fun z : idealLattice K J ↦ z ≠ 0))
  have hf_norm (a : NonzeroIdealPoint J) : (‖f a‖ : ℂ) = f a := by
    simp only [f, archGaussian_apply, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
  have htheta : (∑' a, (‖f a‖ : ℂ)) = latticeTheta (idealLattice K J) (c • y) - 1 := by
    rw [latticeTheta_eq_one_add _ _ hcpos, add_sub_cancel_left, tsum_congr hf_norm,
      ← (nonzeroIdealPointEquiv J).tsum_eq]
    simp only [f, coe_nonzeroIdealPointEquiv]
  rw [show g y = C * ‖(archNorm y : ℂ) ^ (s / 2)‖ * (∑' a, ‖f a‖) by
    dsimp only [g]
    rw [norm_mul, ← htheta, ← ofReal_tsum, Complex.norm_real,
      Real.norm_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _), mul_assoc]]
  calc
    _ ≤ ∑ a ∈ t, (C * ‖(archNorm y : ℂ) ^ (s / 2)‖) * ‖f a‖ := by
      exact Finset.sum_le_sum fun a _ ↦ norm_weightedGaussian_le χ s _ y (hbound y hypos _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hf.norm.sum_le_tsum t (fun _ _ ↦ norm_nonneg _))
        (mul_nonneg hC (norm_nonneg _))

private theorem integral_unitCone_eq_tsum_weightedGaussian (χ : Grossencharacter K 𝔪)
    (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    {s : ℂ} (hs : 1 < s.re) :
    ∫ y in unitCone D, (archNorm y : ℂ) ^ (s / 2) *
      ((χ.archWeight y : ℂ) * (χ.heckeTheta J y - χ.heckeEpsilon)) ∂archHaar K =
      ∑' a : NonzeroIdealPoint J,
        ∫ y in unitCone D, weightedGaussian χ s (a.val : K) y ∂archHaar K := by
  have : Countable (idealLattice K J) := Countable.of_moduleFinite (R := ℤ)
  have : Countable (NonzeroIdealPoint J) := (nonzeroIdealPointEquiv J).injective.countable
  refine (setIntegral_congr_fun (measurableSet_unitCone hD.measurableSet) (fun y _ ↦
    (tsum_weightedGaussian_eq χ J s y).symm)).trans ?_
  exact (integral_tsum_of_summable_integral_norm
    (fun a ↦ (integrable_weightedGaussian χ (zero_lt_one.trans hs) a.property).integrableOn)
    (summable_integral_norm_weightedGaussian χ J hD hs)).symm

private theorem tsum_integral_weightedGaussian_eq_orbits (χ : Grossencharacter K 𝔪)
    (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    {s : ℂ} (hs : 1 < s.re) :
    (∑' a : NonzeroIdealPoint J,
        ∫ y in unitCone D, weightedGaussian χ s (a.val : K) y ∂archHaar K) =
      ∑' b : InverseClassIdeal J,
        (Units.torsionOrder K : ℂ) * ∫ y, weightedGaussian χ s (coneGen J b) y ∂archHaar K := by
  have hsum : Summable fun a : NonzeroIdealPoint J ↦
      ∫ y in unitCone D, weightedGaussian χ s (a.val : K) y ∂archHaar K :=
    (summable_integral_norm_weightedGaussian χ J hD hs).of_norm_bounded
      fun _ ↦ norm_integral_le_integral_norm _
  have horbits : Summable fun p : InverseClassIdeal J × (𝓞 K)ˣ ↦
      ∫ y in unitCone D, weightedGaussian χ s ((idealOrbitEquiv J p).val : K) y ∂archHaar K :=
    (idealOrbitEquiv J).summable_iff.mpr hsum
  rw [← (idealOrbitEquiv J).tsum_eq,
    horbits.tsum_prod' fun b ↦ horbits.comp_injective (Prod.mk_right_injective b)]
  refine tsum_congr fun b ↦ ?_
  simp_rw [coe_idealOrbitEquiv, weightedGaussian_unit_smul]
  rw [← torsionOrder_smul_integral_archHaar_eq_tsum_unitCone hD
    (integrable_weightedGaussian χ (zero_lt_one.trans hs) (coneGen_ne_zero J b)), nsmul_eq_mul]

/-- The weighted, centered theta integral is a sum of full archimedean gamma integrals, indexed
by the integral ideals in the inverse class of `J`. Each integral is evaluated at a generator
of `b * J`, and the torsion order accounts for the multiplicity of the unit action on the
parameter space. -/
private theorem integral_unitCone_eq_tsum_coneGen
    (χ : Grossencharacter K 𝔪) (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D) {s : ℂ} (hs : 1 < s.re) :
    ∫ y in unitCone D, (archNorm y : ℂ) ^ (s / 2) *
      ((χ.archWeight y : ℂ) * (χ.heckeTheta J y - χ.heckeEpsilon)) ∂archHaar K =
      (Units.torsionOrder K : ℂ) *
        (∏ w : InfinitePlace K, Gammaℝ (mult w * s + χ.harmonicExponent w)) *
        (∑' b : {b : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 b = (ClassGroup.mk K J)⁻¹},
          χ.primitive.finiteCharacterField (coneGen J b) *
            χ.harmonicFactor (mixedEmbedding K (coneGen J b)) *
            ((‖χ.harmonicFactor (mixedEmbedding K (coneGen J b))‖ : ℝ) : ℂ)⁻¹ *
            (mixedEmbedding.norm (mixedEmbedding K (coneGen J b)) : ℂ) ^ (-s)) := by
  rw [integral_unitCone_eq_tsum_weightedGaussian χ J hD hs,
    tsum_integral_weightedGaussian_eq_orbits χ J hD hs]
  simp_rw [integral_weightedGaussian χ _ (zero_lt_one.trans hs), tsum_mul_left]
  rw [mul_assoc]

open NumberFieldArithmetic in
private theorem normalized_coefficient_coneGen (χ : Grossencharacter K 𝔪)
    (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hJ : J ∈ idealsPrimeTo χ.toHeckeCharacter.unitaryPart.conductorModulus)
    (b : InverseClassIdeal J) :
    χ.primitive.finiteCharacterField (coneGen J b) *
        χ.harmonicFactor (mixedEmbedding K (coneGen J b)) *
        ((‖χ.harmonicFactor (mixedEmbedding K (coneGen J b))‖ : ℝ) : ℂ)⁻¹ =
      (χ.toHeckeCharacter.unitaryPart.idealCharacter ⟨J, hJ⟩ : ℂ) *
        χ.toHeckeCharacter.unitaryIdealWeight.val (b.val : Ideal (𝓞 K)) := by
  let 𝔣 := χ.toHeckeCharacter.unitaryPart.conductorModulus
  let x := Units.mk0 (coneGen J b) (coneGen_ne_zero J b)
  let B := FractionalIdeal.mk0 K b.val
  have hx : (x : K) = coneGen J b := Units.val_mk0 _
  have hBJ : B * J = toPrincipalIdeal (𝓞 K) K x := Units.ext (by
    rw [Units.val_mul, FractionalIdeal.coe_mk0, coe_toPrincipalIdeal, hx]
    exact mul_eq_spanSingleton_coneGen J b)
  have hB : B ∈ idealsPrimeTo 𝔣 ↔ (b.val : Ideal (𝓞 K)) ∈ integralIdealsPrimeTo 𝔣 := by
    have hb : (b.val : Ideal (𝓞 K)) ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp b.val.property
    rw [mem_idealsAway_iff, mem_integralIdealsAway_iff_count_eq_zero (K := K)]
    simp only [B, FractionalIdeal.coe_mk0]
    exact ⟨fun h ↦ ⟨hb, h⟩, And.right⟩
  have hsupp : χ.conductor.support = 𝔣.support := by
    ext v
    simp only [Modulus.mem_support_iff, finitePart_conductor, 𝔣,
      HeckeCharacter.conductorModulus_finitePart, HeckeCharacter.finiteConductor_unitaryPart]
  have hprime : x ∈ primeToSubgroup χ.conductor ↔ B ∈ idealsPrimeTo 𝔣 := by
    rw [← toPrincipalIdeal_mem_idealsAway_iff, hsupp, ← hBJ,
      (idealsPrimeTo 𝔣).mul_mem_cancel_right hJ]
  by_cases hb : (b.val : Ideal (𝓞 K)) ∈ integralIdealsPrimeTo 𝔣
  · let z : primeToSubgroup χ.conductor := ⟨x, hprime.mpr (hB.mpr hb)⟩
    let B' := integralIdealsAwayHom K 𝔣.support ⟨(b.val : Ideal (𝓞 K)), hb⟩
    have hz : (toPrincipalIdeal (𝓞 K) K x : (FractionalIdeal (𝓞 K)⁰ K)ˣ) ∈ idealsPrimeTo 𝔣 :=
      hBJ ▸ (idealsPrimeTo 𝔣).mul_mem (hB.mpr hb) hJ
    have hprod : (⟨toPrincipalIdeal (𝓞 K) K x, hz⟩ : idealsPrimeTo 𝔣) = B' * ⟨J, hJ⟩ := by
      refine Subtype.ext (hBJ.symm.trans (congrArg (· * J) (Units.ext ?_)))
      rw [FractionalIdeal.coe_mk0, coe_integralIdealsAwayHom]
    have hn : (↑‖χ.harmonicFactor (mixedEmbedding K (x : K))‖ : ℂ) ≠ 0 := by
      rw [ofReal_ne_zero, χ.norm_harmonicFactor]
      exact Finset.prod_ne_zero_iff.mpr fun w _ ↦ by
        rw [normAtPlace_apply]
        exact pow_ne_zero _ ((InfinitePlace.pos_iff.mpr x.ne_zero).ne')
    rw [← hx, finiteCharacterField_coe χ.primitive z,
      χ.finiteCharacterK_mul_harmonicFactor_eq_unitaryPart_idealCharacter_mul_norm z hz,
      mul_inv_cancel_right₀ hn, hprod, map_mul, Units.val_mul,
      χ.toHeckeCharacter.unitaryIdealWeight_apply_integralIdealsAwayHom ⟨_, hb⟩, mul_comm]
  · have hx_bad : x ∉ primeToSubgroup χ.conductor := (hprime.trans hB).not.mpr hb
    have hvanish := χ.primitive.finiteCharacterField_eq_zero (x := coneGen J b) fun z hz ↦
      hx_bad (show x ∈ primeToSubgroup χ.conductor from
        (Units.ext (hz.trans hx.symm) : (z : Kˣ) = x) ▸ z.property)
    have hbad : ¬ Ideal.IsPrimeTo (b.val : Ideal (𝓞 K))
        {v : HeightOneSpectrum (𝓞 K) | v.asIdeal ∣ χ.toHeckeCharacter.finiteConductor} := by
      rw [mem_integralIdealsAway_iff_isPrimeTo] at hb
      convert hb using 2
      ext v
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Modulus.mem_support_iff, 𝔣,
        HeckeCharacter.conductorModulus_finitePart, HeckeCharacter.finiteConductor_unitaryPart]
    rw [hvanish, χ.toHeckeCharacter.unitaryIdealWeight_apply_of_not_isPrimeTo hbad,
      zero_mul, zero_mul, mul_zero]

/-- **Unfolding of the twisted theta integral** (Neukirch VII (8.3), before the radial Mellin
substitution). The cone integral is the primitive unitary Dirichlet series of the inverse
ideal class, times the unitary character of `J`, the torsion order, the shifted archimedean
gamma integrals and `N(J)^(-s)`. Each summand is zero at ideals divisible by a prime of the
finite conductor. -/
theorem integral_unitCone_archNorm_cpow_mul_archWeight_mul_heckeTheta_sub
    (χ : Grossencharacter K 𝔪) (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hJ : J ∈ idealsPrimeTo χ.toHeckeCharacter.unitaryPart.conductorModulus)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D) {s : ℂ} (hs : 1 < s.re) :
    ∫ y in unitCone D, (archNorm y : ℂ) ^ (s / 2) *
      ((χ.archWeight y : ℂ) * (χ.heckeTheta J y - χ.heckeEpsilon)) ∂archHaar K =
      (Units.torsionOrder K : ℂ) *
        (∏ w : InfinitePlace K, Gammaℝ (mult w * s + χ.harmonicExponent w)) *
        ((FractionalIdeal.absNorm J.val : ℚ) : ℂ) ^ (-s) *
        (χ.toHeckeCharacter.unitaryPart.idealCharacter ⟨J, hJ⟩ : ℂ) *
        (∑' b : {b : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 b = (ClassGroup.mk K J)⁻¹},
          χ.toHeckeCharacter.unitaryIdealWeight.val (b.val : Ideal (𝓞 K)) *
            (Ideal.absNorm (b.val : Ideal (𝓞 K)) : ℂ) ^ (-s)) := by
  rw [integral_unitCone_eq_tsum_coneGen χ J hD hs]
  simp_rw [normalized_coefficient_coneGen χ J hJ, norm_mixedEmbedding_coneGen, ofReal_mul,
    Complex.ofReal_mul_cpow (Nat.cast_nonneg _), ofReal_natCast, ofReal_ratCast]
  let w := χ.toHeckeCharacter.unitaryIdealWeight.val
  let c : ℂ := χ.toHeckeCharacter.unitaryPart.idealCharacter ⟨J, hJ⟩
  let n : ℂ := ((FractionalIdeal.absNorm J.val : ℚ) : ℂ) ^ (-s)
  have hsum : (∑' b : InverseClassIdeal J,
      c * w (b.val : Ideal (𝓞 K)) * ((Ideal.absNorm (b.val : Ideal (𝓞 K)) : ℂ) ^ (-s) * n)) =
      (n * c) * ∑' b : InverseClassIdeal J, w (b.val : Ideal (𝓞 K)) *
        (Ideal.absNorm (b.val : Ideal (𝓞 K)) : ℂ) ^ (-s) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun _ ↦ by ring
  rw [hsum]
  ring

open scoped Classical in
private abbrev halfComplexDegree (χ : Grossencharacter K 𝔪) : ℝ :=
  (∑ w : {w : InfinitePlace K // w.IsComplex}, (χ.harmonicExponent w : ℝ)) / 2

open scoped Classical in
private theorem two_pow_mul_prod_Gammaℝ (χ : Grossencharacter K 𝔪) (s : ℂ) :
    (2 : ℂ) ^ nrComplexPlaces K *
      (∏ w : InfinitePlace K, Gammaℝ (mult w * s + χ.harmonicExponent w)) =
      ((2 : ℂ) ^ s) ^ nrComplexPlaces K * (2 : ℂ) ^ (halfComplexDegree χ : ℂ) *
        (grossencharacterData χ).gammaFactor s := by
  have hp (w : {w : InfinitePlace K // w.IsComplex}) :
      2 * Gammaℝ (2 * s + χ.harmonicExponent w) =
        (2 : ℂ) ^ (s + χ.harmonicExponent w / 2) * Gammaℂ (s + χ.harmonicExponent w / 2) := by
    rw [show 2 * s + χ.harmonicExponent w = 2 * (s + χ.harmonicExponent w / 2) by ring,
      two_mul_Gammaℝ_two_mul]
  have hprod :
      (∏ w : {w : InfinitePlace K // w.IsComplex}, (2 : ℂ) ^ (s + χ.harmonicExponent w / 2)) =
        ((2 : ℂ) ^ s) ^ nrComplexPlaces K * (2 : ℂ) ^ (halfComplexDegree χ : ℂ) := by
    simp_rw [cpow_add _ _ two_ne_zero]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      ← TauCeti.cpow_sum two_ne_zero]
    congr 2
    push_cast
    rw [Finset.sum_div]
  rw [prod_eq_prod_mul_prod]
  simp_rw [mult_isReal, mult_isComplex, Nat.cast_one, Nat.cast_ofNat, one_mul]
  calc
    _ = (∏ w : {w : InfinitePlace K // w.IsReal}, Gammaℝ (s + χ.harmonicExponent w)) *
        ∏ w : {w : InfinitePlace K // w.IsComplex}, 2 * Gammaℝ (2 * s + χ.harmonicExponent w) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      ring
    _ = _ := by
      simp_rw [hp, Finset.prod_mul_distrib, hprod, grossencharacterData_gammaFactor]
      ring

open scoped Classical in
private theorem heckeScale_cpow_mul_absNorm_cpow (χ : Grossencharacter K 𝔪)
    (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (s : ℂ) :
    (χ.heckeScale J : ℂ) ^ (s / 2) * ((FractionalIdeal.absNorm J.val : ℚ) : ℂ) ^ (-s) *
      ((2 : ℂ) ^ s) ^ nrComplexPlaces K =
      (((grossencharacterData χ).conductor : ℕ) : ℂ) ^ (s / 2) := by
  let NI : ℝ := FractionalIdeal.absNorm J.val
  let r := nrComplexPlaces K
  let A : ℝ := ((grossencharacterData χ).conductor : ℕ)
  let d : ℝ := (2⁻¹ : ℝ) ^ r
  have hNI : 0 < NI := Rat.cast_pos.mpr (FractionalIdeal.absNorm_pos J.ne_zero)
  have hd : 0 ≤ d := by positivity
  have hD : 0 ≤ (↑(|discr K|) : ℝ) := by positivity
  have hA : A = (↑(|discr K|) : ℝ) * (Ideal.absNorm χ.toHeckeCharacter.finiteConductor : ℝ) := by
    simp only [A, grossencharacterData_conductor, finitePart_conductor, Nat.cast_mul, Int.cast_abs,
      Nat.cast_natAbs]
  have hV : ZLattice.covolume (idealLattice K J) = NI * d * √(↑(|discr K|) : ℝ) := by
    rw [covolume_idealLattice]
    simp [NI, d, r]
  have hscale : χ.heckeScale J = (NI * d) ^ 2 * A := by
    rw [heckeScale_def, hV, hA, mul_pow, Real.sq_sqrt hD]
    ring
  have hN : (NI : ℂ) ^ s * (NI : ℂ) ^ (-s) = 1 := by
    rw [← cpow_add _ _ (ofReal_ne_zero.mpr hNI.ne'), add_neg_cancel, cpow_zero]
  have h2 : (d : ℂ) ^ s * ((2 : ℂ) ^ s) ^ r = 1 := by
    dsimp only [d]
    rw [ofReal_pow, TauCeti.ofReal_pow_cpow (by positivity), cpow_nat_mul, ← mul_pow,
      ← ofReal_ofNat 2, ← Complex.ofReal_mul_cpow (by positivity)]
    norm_num
  rw [hscale, ofReal_mul, Complex.ofReal_mul_cpow (sq_nonneg _), ofReal_pow,
    TauCeti.ofReal_pow_cpow (mul_nonneg hNI.le hd), Nat.cast_ofNat,
    mul_div_cancel₀ _ two_ne_zero, ofReal_mul, Complex.ofReal_mul_cpow hNI.le, ← ofReal_ratCast]
  rw [show ((FractionalIdeal.absNorm J.val : ℝ) : ℂ) = (NI : ℂ) from rfl, ← ofReal_natCast]
  calc
    _ = ((NI : ℂ) ^ s * (NI : ℂ) ^ (-s)) * ((d : ℂ) ^ s * ((2 : ℂ) ^ s) ^ r) *
        (A : ℂ) ^ (s / 2) := by ring
    _ = _ := by rw [hN, h2, one_mul, one_mul]

open scoped Classical in
/-- **Mellin transform of the centered Hecke kernel** (Neukirch VII (8.3)). For a fractional ideal
prime to the conductor and `Re s > 1`, the Mellin transform at
`s / 2 + Tr(p) / (2 [K : ℚ])` converges. Its value is the unitary character of the ideal times
the completed Dirichlet series of its inverse class, with the conductor and gamma factor
of the analytic card. -/
theorem hasMellin_heckeMellinKernel_sub_eq_tsum (χ : Grossencharacter K 𝔪)
    (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hJ : J ∈ idealsPrimeTo χ.toHeckeCharacter.unitaryPart.conductorModulus)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D) {s : ℂ} (hs : 1 < s.re) :
    HasMellin (fun u ↦ χ.heckeMellinKernel D J u - χ.heckeEpsilon * mellinConstant K)
      (s / 2 + ((χ.harmonicDegree : ℝ) / (2 * (Module.finrank ℚ K : ℝ)) : ℝ))
      ((χ.toHeckeCharacter.unitaryPart.idealCharacter ⟨J, hJ⟩ : ℂ) *
        (((grossencharacterData χ).conductor : ℕ) : ℂ) ^ (s / 2) *
        (grossencharacterData χ).gammaFactor s *
        (∑' b : {b : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 b = (ClassGroup.mk K J)⁻¹},
          χ.toHeckeCharacter.unitaryIdealWeight.val (b.val : Ideal (𝓞 K)) *
            (Ideal.absNorm (b.val : Ideal (𝓞 K)) : ℂ) ^ (-s))) := by
  have hm := χ.hasMellin_heckeMellinKernel_sub J hD hs
  rw [χ.integral_unitCone_archNorm_cpow_mul_archWeight_mul_heckeTheta_sub J hJ hD hs] at hm
  refine ⟨hm.1, hm.2.trans ?_⟩
  let r := nrComplexPlaces K
  let Γ := ∏ w : InfinitePlace K, Gammaℝ (mult w * s + χ.harmonicExponent w)
  let S := (χ.heckeScale J : ℂ) ^ (s / 2)
  let N := ((FractionalIdeal.absNorm J.val : ℚ) : ℂ) ^ (-s)
  let w : ℂ := Units.torsionOrder K
  let q : ℂ := (halfComplexDegree χ : ℂ)
  have hw : w ≠ 0 := Nat.cast_ne_zero.mpr (Units.torsionOrder_ne_zero K)
  have hq : (↑((2 : ℝ) ^ (-(∑ w : {w : InfinitePlace K // w.IsComplex},
      (χ.harmonicExponent w : ℝ)) / 2)) : ℂ) = ((2 : ℂ) ^ q)⁻¹ := by
    rw [neg_div, Complex.ofReal_cpow (by positivity), ofReal_ofNat, ofReal_neg, cpow_neg]
  have hq0 : (2 : ℂ) ^ q ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)
  rw [hq]
  have hfactor :
      (2 : ℂ) ^ r / w * ((2 : ℂ) ^ q)⁻¹ * S * (w * Γ * N) =
        (((grossencharacterData χ).conductor : ℕ) : ℂ) ^ (s / 2) *
          (grossencharacterData χ).gammaFactor s := by
    calc
      _ = ((2 : ℂ) ^ r * Γ) * ((2 : ℂ) ^ q)⁻¹ * (S * N) := by field_simp
      _ = _ := by
        rw [show (2 : ℂ) ^ r * Γ = _ from two_pow_mul_prod_Gammaℝ χ s]
        calc
          _ = (S * N * ((2 : ℂ) ^ s) ^ r) * (grossencharacterData χ).gammaFactor s := by
            field_simp; ring
          _ = _ := by rw [heckeScale_cpow_mul_absNorm_cpow]
  linear_combination hfactor *
    (χ.toHeckeCharacter.unitaryPart.idealCharacter ⟨J, hJ⟩ : ℂ) *
      (∑' b : InverseClassIdeal J,
        χ.toHeckeCharacter.unitaryIdealWeight.val (b.val : Ideal (𝓞 K)) *
          (Ideal.absNorm (b.val : Ideal (𝓞 K)) : ℂ) ^ (-s))

end TauCeti.LFunctions.Grossencharacter
