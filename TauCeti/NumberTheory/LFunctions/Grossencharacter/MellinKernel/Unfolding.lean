/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Gamma.Archimedean
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.CompletedPartialZeta
public import TauCeti.NumberTheory.LFunctions.Grossencharacter.MellinKernel.Principal
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.NumberTheory.LFunctions.DedekindZeta.Unfolding
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.FundamentalCone
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.IdealLattice
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.RingTheory.ClassGroup.Basic
import TauCeti.RingTheory.FractionalIdeal.Norm

/-!
# Unfolding the Hecke Mellin kernel of an ideal class

For a presented algebraic Hecke character `χ` of a number field `K` and any invertible fractional
ideal `J`, the unitary partial completion (Neukirch VII (8.3)) is

`Λ(𝔎, χ_u, s) =`
`  (|d_K| N(𝔣₀)) ^ (s / 2) (∏_{w real} Γ_ℝ(s + P_w))`
`  × (∏_{w complex} Γ_ℂ(s + P_w / 2)) × ∑_{𝔟 ⊆ 𝓞 K, 𝔟 ≠ 0, [𝔟] = [J]⁻¹} χ_u(𝔟) N(𝔟) ^ (-s)`,

where `𝔣₀` and `χ_u` are the finite conductor and primitive unitary ideal weight of
`χ.toHeckeCharacter`, `P_w` are its harmonic exponents, and the sum runs over nonzero integral
ideals `𝔟` of `𝓞 K` in the inverse ideal class `[J]⁻¹`.

For a unit fundamental domain `D` (`IsUnitFundamentalDomain K D`), a fractional ideal `J` prime to
the finite conductor of `χ.toHeckeCharacter.unitaryPart`, and `Re s > 1`, unfolding the cone
integral representation `hasMellin_heckeMellinKernel_sub` along the `(𝓞 K)ˣ` orbits of nonzero
lattice points `idealLattice K J` identifies `Λ(𝔎, χ_u, s)` with `χ_u(J)⁻¹` times the Mellin
transform of `χ.heckeMellinKernel D J - χ.heckeEpsilon * mellinConstant K` at the shifted
exponent `s / 2 + Tr(p) / (2 [K : ℚ])`. The finite character at a unit orbit splits off the
archimedean sign and phase polynomial on `(𝓞 K)ˣ`, leaving the harmonic factor norm at the cone
generator which cancels the corresponding denominator from the weighted archimedean gamma
integral `integral_archGaussian_mul_archWeight_mul_archNorm_cpow`.

## Main definitions

* `TauCeti.LFunctions.Grossencharacter.unitaryPartialCompletion`: the per-class unitary partial
  completion `Λ(𝔎, χ_u, s)`.

## Main results

* `TauCeti.LFunctions.Grossencharacter.unitaryPartialCompletion_congr` and
  `TauCeti.LFunctions.Grossencharacter.unitaryPartialCompletion_congr_class`: invariance under
  presentation modulus and ideal class.
* `TauCeti.LFunctions.Grossencharacter.unitaryPartialCompletion_eq_completedPartialZeta`:
  specialization to `completedPartialZeta` when the unitary weight is `1` and `Tr(p) = 0`.
* `TauCeti.LFunctions.Grossencharacter.hasMellin_heckeMellinKernel_sub_mul_unitaryPartialCompletion`
  and `TauCeti.LFunctions.Grossencharacter.hasMellin_inv_mul_heckeMellinKernel_sub`, together
  with `TauCeti.LFunctions.Grossencharacter.unitaryPartialCompletion_eq_mellin`: Neukirch VII
  (8.3), the Mellin-transform unfolding of the centered Hecke Mellin kernel for a unit fundamental
  domain `D`, a fractional ideal `J` prime to the finite conductor of
  `χ.toHeckeCharacter.unitaryPart`, and `Re s > 1`.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VII, §8, (8.3).
-/

public section

noncomputable section

open Complex Filter IsDedekindDomain MeasureTheory NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone Set Submodule
  TauCeti.GlobalNumberFields TauCeti.NumberField.mixedEmbedding
open scoped ENNReal NumberField nonZeroDivisors

namespace TauCeti.LFunctions.Grossencharacter

variable {K : Type*} [Field K] [NumberField K] {𝔪 𝔫 : Modulus K}

/-! ### Definition and invariance -/

open scoped Classical in
/-- **The unitary partial completion** of a Grossencharacter `χ` at any invertible fractional
ideal `J` (Neukirch VII (8.3)):

`(|d_K| N(𝔣₀)) ^ (s / 2) (∏_{w real} Γ_ℝ(s + P_w)) (∏_{w complex} Γ_ℂ(s + P_w / 2))`
`  × ∑_{𝔟 ⊆ 𝓞 K, 𝔟 ≠ 0, [𝔟] = [J]⁻¹} χ_u(𝔟) N(𝔟) ^ (-s)`,

where `𝔣₀` and `χ_u` are the finite conductor and primitive unitary ideal weight of
`χ.toHeckeCharacter`, `P_w = χ.harmonicExponent w`, and the sum runs over nonzero integral ideals
`𝔟` of `𝓞 K` in `[J]⁻¹`. -/
def unitaryPartialCompletion (χ : Grossencharacter K 𝔪)
    (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (s : ℂ) : ℂ :=
  ((|discr K| : ℤ) : ℂ) ^ (s / 2) *
    (Ideal.absNorm χ.toHeckeCharacter.finiteConductor : ℂ) ^ (s / 2) *
    (∏ w : {w : InfinitePlace K // w.IsReal},
      Gammaℝ (s + (χ.harmonicExponent w.val : ℂ))) *
    (∏ w : {w : InfinitePlace K // w.IsComplex},
      Gammaℂ (s + (χ.harmonicExponent w.val : ℂ) / 2)) *
    ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = (ClassGroup.mk K J)⁻¹},
      χ.toHeckeCharacter.unitaryIdealWeight.val 𝔟.val *
        (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s)

open scoped Classical in
/-- Defining formula of `unitaryPartialCompletion`. -/
theorem unitaryPartialCompletion_def (χ : Grossencharacter K 𝔪)
    (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (s : ℂ) :
    χ.unitaryPartialCompletion J s =
      ((|discr K| : ℤ) : ℂ) ^ (s / 2) *
        (Ideal.absNorm χ.toHeckeCharacter.finiteConductor : ℂ) ^ (s / 2) *
        (∏ w : {w : InfinitePlace K // w.IsReal},
          Gammaℝ (s + (χ.harmonicExponent w.val : ℂ))) *
        (∏ w : {w : InfinitePlace K // w.IsComplex},
          Gammaℂ (s + (χ.harmonicExponent w.val : ℂ) / 2)) *
        ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = (ClassGroup.mk K J)⁻¹},
          χ.toHeckeCharacter.unitaryIdealWeight.val 𝔟.val *
            (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s) :=
  (rfl)

/-- The unitary partial completion depends only on the underlying Hecke character. -/
theorem unitaryPartialCompletion_congr {χ : Grossencharacter K 𝔪} {ψ : Grossencharacter K 𝔫}
    (h : χ.toHeckeCharacter = ψ.toHeckeCharacter) :
    χ.unitaryPartialCompletion = ψ.unitaryPartialCompletion := by
  classical
  ext J s
  simp only [unitaryPartialCompletion_def, h, harmonicExponent_congr h]

/-- The primitive presentation has the same unitary partial completion. -/
@[simp]
theorem unitaryPartialCompletion_primitive (χ : Grossencharacter K 𝔪) :
    χ.primitive.unitaryPartialCompletion = χ.unitaryPartialCompletion :=
  unitaryPartialCompletion_congr χ.toHeckeCharacter_primitive

/-- The unitary partial completion depends on `J` only through its ideal class in
`ClassGroup (𝓞 K)`. -/
theorem unitaryPartialCompletion_congr_class (χ : Grossencharacter K 𝔪)
    {I J : (FractionalIdeal (𝓞 K)⁰ K)ˣ} (h : ClassGroup.mk K I = ClassGroup.mk K J) :
    χ.unitaryPartialCompletion I = χ.unitaryPartialCompletion J := by
  ext s
  rw [unitaryPartialCompletion_def, unitaryPartialCompletion_def, h]

/-- When `χ.toHeckeCharacter` has trivial unitary ideal weight and harmonic degree zero (in
particular when `χ.heckeEpsilon = 1` and `χ.toHeckeCharacter.unitaryIdealWeight = 1`),
`unitaryPartialCompletion` agrees with `completedPartialZeta` on `Re s > 1`. -/
theorem unitaryPartialCompletion_eq_completedPartialZeta (χ : Grossencharacter K 𝔪)
    (hw : χ.toHeckeCharacter.unitaryIdealWeight = 1) (hdeg : χ.harmonicDegree = 0)
    (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {s : ℂ} (hs : 1 < s.re) :
    χ.unitaryPartialCompletion J s = completedPartialZeta J s := by
  classical
  have hP := χ.harmonicExponent_eq_zero_of_harmonicDegree_eq_zero hdeg
  have hcond := χ.toHeckeCharacter.finiteConductor_eq_top_of_unitaryIdealWeight_eq_one hw
  have hprod_r : (∏ _w : {w : InfinitePlace K // w.IsReal}, Gammaℝ s) =
      Gammaℝ s ^ nrRealPlaces K := by
    rw [Finset.prod_const, Finset.card_univ]
  have hprod_c : (∏ _w : {w : InfinitePlace K // w.IsComplex}, Gammaℂ s) =
      Gammaℂ s ^ nrComplexPlaces K := by
    rw [Finset.prod_const, Finset.card_univ]
  rw [unitaryPartialCompletion_def, completedPartialZeta_eq_tsum J hs, hw, hcond,
    Ideal.absNorm_top]
  simp only [Nat.cast_one, one_cpow, mul_one, hP, Nat.cast_zero, add_zero, zero_div,
    hprod_r, hprod_c]
  congr 1
  refine tsum_congr fun 𝔟 ↦ ?_
  have hne : (𝔟.val : Ideal (𝓞 K)) ≠ ⊥ := nonZeroDivisors.coe_ne_zero 𝔟.val
  simp [hne]

/-! ### Orbit unfolding over the unit cone -/

section Unfolding

/-- The type of nonzero integral ideals in the inverse ideal class of `J`. -/
private abbrev InvClassIdeal (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : Type _ :=
  {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = (ClassGroup.mk K J)⁻¹}

private theorem harmonicExponent_pos_re_add (χ : Grossencharacter K 𝔪) {s : ℂ} (hs : 1 < s.re)
    (w : InfinitePlace K) : 0 < (mult w : ℝ) * s.re + χ.harmonicExponent w := by
  have hm : (1 : ℝ) ≤ mult w := by
    rcases w.isReal_or_isComplex with hr | hc
    · rw [mult_isReal ⟨w, hr⟩]
      norm_num
    · rw [mult_isComplex ⟨w, hc⟩]
      norm_num
  have hmul : 0 < (mult w : ℝ) * s.re := mul_pos (by linarith) (zero_lt_one.trans hs)
  linarith [Nat.cast_nonneg (α := ℝ) (χ.harmonicExponent w)]

-- Prime-to branch of `finiteCharacterField_mul_harmonicFactor_coneGen`.
private theorem finiteCharacterField_mul_harmonicFactor_coneGen_of_isPrimeTo
    (χ : Grossencharacter K 𝔪) {J : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (hJ : J ∈ idealsPrimeTo ⟨χ.toHeckeCharacter.unitaryPart.finiteConductor,
      χ.toHeckeCharacter.unitaryPart.finiteConductor_ne_bot, ∅⟩)
    (𝔟 : InvClassIdeal J)
    (h𝔟 : Ideal.IsPrimeTo (𝔟.val : Ideal (𝓞 K))
      ((⟨χ.toHeckeCharacter.unitaryPart.finiteConductor,
        χ.toHeckeCharacter.unitaryPart.finiteConductor_ne_bot, ∅⟩ : Modulus K).support :
        Set (HeightOneSpectrum (𝓞 K)))) :
    χ.primitive.finiteCharacterField (coneGen J 𝔟) *
        χ.harmonicFactor (mixedEmbedding K (coneGen J 𝔟)) =
      χ.toHeckeCharacter.unitaryIdealWeight.val 𝔟.val *
        (χ.toHeckeCharacter.unitaryPart.idealCharacter ⟨J, hJ⟩ : ℂ) *
        (‖χ.harmonicFactor (mixedEmbedding K (coneGen J 𝔟))‖ : ℂ) := by
  let 𝔣₀ : Modulus K := ⟨χ.toHeckeCharacter.unitaryPart.finiteConductor,
    χ.toHeckeCharacter.unitaryPart.finiteConductor_ne_bot, ∅⟩
  set ua₀ : Kˣ := Units.mk0 (coneGen J 𝔟) (coneGen_ne_zero J 𝔟)
  have hprin := toPrincipalIdeal_coneGen J 𝔟
  have h𝔟_frac : FractionalIdeal.mk0 K 𝔟.val ∈ idealsPrimeTo 𝔣₀ :=
    NumberFieldArithmetic.mk0_mem_idealsAway_iff_isPrimeTo.mpr h𝔟
  have hprin_mem : toPrincipalIdeal (𝓞 K) K ua₀ ∈ idealsPrimeTo 𝔣₀ := by
    rw [hprin]
    exact (idealsPrimeTo 𝔣₀).mul_mem h𝔟_frac hJ
  let a' : primeToSubgroup χ.conductor :=
    ⟨ua₀, (χ.toPrincipalIdeal_mem_idealsPrimeTo_unitaryPart_iff ua₀).mp hprin_mem⟩
  have ha'_val : ((a' : Kˣ) : K) = coneGen J 𝔟 := Units.val_mk0 (coneGen_ne_zero J 𝔟)
  have hf_eq :
      χ.primitive.finiteCharacterField (coneGen J 𝔟) = (χ.primitive.finiteCharacterK a' : ℂ) := by
    simpa only [ha'_val] using χ.primitive.finiteCharacterField_coe a'
  have hmul_ideal :
      χ.toHeckeCharacter.unitaryPart.idealCharacter ⟨toPrincipalIdeal (𝓞 K) K ua₀, hprin_mem⟩ =
        χ.toHeckeCharacter.unitaryPart.idealCharacter ⟨FractionalIdeal.mk0 K 𝔟.val, h𝔟_frac⟩ *
          χ.toHeckeCharacter.unitaryPart.idealCharacter ⟨J, hJ⟩ :=
    (congrArg χ.toHeckeCharacter.unitaryPart.idealCharacter (Subtype.ext hprin)).trans
      (map_mul _ _ _)
  have hkey := χ.finiteCharacterK_mul_harmonicFactor_eq_unitaryPart_idealCharacter_mul_norm
    a' hprin_mem
  rw [ha'_val, ← hf_eq] at hkey
  rw [hkey, hmul_ideal, Units.val_mul,
    ← χ.toHeckeCharacter.unitaryIdealWeight_apply_of_mem_idealsPrimeTo h𝔟_frac]

-- Not-prime-to branch of `finiteCharacterField_mul_harmonicFactor_coneGen`.
private theorem finiteCharacterField_coneGen_eq_zero_of_not_isPrimeTo
    (χ : Grossencharacter K 𝔪) {J : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (hJ : J ∈ idealsPrimeTo ⟨χ.toHeckeCharacter.unitaryPart.finiteConductor,
      χ.toHeckeCharacter.unitaryPart.finiteConductor_ne_bot, ∅⟩)
    (𝔟 : InvClassIdeal J)
    (h𝔟 : ¬ Ideal.IsPrimeTo (𝔟.val : Ideal (𝓞 K))
      ((⟨χ.toHeckeCharacter.unitaryPart.finiteConductor,
        χ.toHeckeCharacter.unitaryPart.finiteConductor_ne_bot, ∅⟩ : Modulus K).support :
        Set (HeightOneSpectrum (𝓞 K)))) :
    χ.primitive.finiteCharacterField (coneGen J 𝔟) = 0 := by
  let 𝔣₀ : Modulus K := ⟨χ.toHeckeCharacter.unitaryPart.finiteConductor,
    χ.toHeckeCharacter.unitaryPart.finiteConductor_ne_bot, ∅⟩
  set ua₀ : Kˣ := Units.mk0 (coneGen J 𝔟) (coneGen_ne_zero J 𝔟)
  have hprin := toPrincipalIdeal_coneGen J 𝔟
  refine χ.primitive.finiteCharacterField_eq_zero fun y hy ↦ h𝔟 ?_
  have hy_eq : (y : Kˣ) = ua₀ := Units.ext (hy.trans (Units.val_mk0 _).symm)
  have hy_mem : ua₀ ∈ primeToSubgroup χ.conductor := by
    rw [← hy_eq]
    exact y.property
  have hprin_mem : toPrincipalIdeal (𝓞 K) K ua₀ ∈ idealsPrimeTo 𝔣₀ :=
    (χ.toPrincipalIdeal_mem_idealsPrimeTo_unitaryPart_iff ua₀).mpr hy_mem
  have h𝔟_frac : FractionalIdeal.mk0 K 𝔟.val ∈ idealsPrimeTo 𝔣₀ := by
    have heq : FractionalIdeal.mk0 K 𝔟.val = toPrincipalIdeal (𝓞 K) K ua₀ * J⁻¹ := by
      rw [hprin, mul_assoc, mul_inv_cancel, mul_one]
    rw [heq]
    exact (idealsPrimeTo 𝔣₀).mul_mem hprin_mem ((idealsPrimeTo 𝔣₀).inv_mem hJ)
  exact NumberFieldArithmetic.mk0_mem_idealsAway_iff_isPrimeTo.mp h𝔟_frac

-- Orbit-generator evaluation: finite character times harmonic factor at `coneGen J 𝔟`.
private theorem finiteCharacterField_mul_harmonicFactor_coneGen (χ : Grossencharacter K 𝔪)
    {J : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (hJ : J ∈ idealsPrimeTo ⟨χ.toHeckeCharacter.unitaryPart.finiteConductor,
      χ.toHeckeCharacter.unitaryPart.finiteConductor_ne_bot, ∅⟩)
    (𝔟 : InvClassIdeal J) :
    χ.primitive.finiteCharacterField (coneGen J 𝔟) *
        χ.harmonicFactor (mixedEmbedding K (coneGen J 𝔟)) =
      χ.toHeckeCharacter.unitaryIdealWeight.val 𝔟.val *
        (χ.toHeckeCharacter.unitaryPart.idealCharacter ⟨J, hJ⟩ : ℂ) *
        (‖χ.harmonicFactor (mixedEmbedding K (coneGen J 𝔟))‖ : ℂ) := by
  let 𝔣₀ : Modulus K := ⟨χ.toHeckeCharacter.unitaryPart.finiteConductor,
    χ.toHeckeCharacter.unitaryPart.finiteConductor_ne_bot, ∅⟩
  by_cases h𝔟 : Ideal.IsPrimeTo (𝔟.val : Ideal (𝓞 K))
      (𝔣₀.support : Set (HeightOneSpectrum (𝓞 K)))
  · exact finiteCharacterField_mul_harmonicFactor_coneGen_of_isPrimeTo χ hJ 𝔟 h𝔟
  · have hw0 : χ.toHeckeCharacter.unitaryIdealWeight.val 𝔟.val = 0 := by
      refine χ.toHeckeCharacter.unitaryIdealWeight_apply_of_not_isPrimeTo fun hg ↦ h𝔟 ?_
      have hs_eq :
          {v : HeightOneSpectrum (𝓞 K) | v.asIdeal ∣ χ.toHeckeCharacter.finiteConductor} =
            (𝔣₀.support : Set (HeightOneSpectrum (𝓞 K))) := by
        ext v
        simp [𝔣₀]
      rwa [← hs_eq]
    rw [hw0, finiteCharacterField_coneGen_eq_zero_of_not_isPrimeTo χ hJ 𝔟 h𝔟,
      zero_mul, zero_mul, zero_mul]

-- Weighted lattice-point Gaussian integrand on `unitCone D`.
private def archGaussianIntegrand (χ : Grossencharacter K 𝔪) (s : ℂ) (a : K)
    (y : realSpace K) : ℂ :=
  (archNorm y : ℂ) ^ (s / 2) * ((χ.archWeight y : ℂ) *
    (χ.primitive.finiteCharacterField a * χ.harmonicFactor (mixedEmbedding K a) *
      archGaussian y (mixedEmbedding K a)))

-- Pointwise unit-orbit identity for the weighted Gaussian integrand in `idealNeZeroEquiv`
-- coordinates.
private theorem archGaussianIntegrand_idealNeZeroEquiv (χ : Grossencharacter K 𝔪)
    (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (𝔟 : InvClassIdeal J) (u : (𝓞 K)ˣ)
    (y : realSpace K) (s : ℂ) :
    archGaussianIntegrand χ s (idealNeZeroEquiv J (𝔟, u) : K) y =
      (χ.primitive.finiteCharacterField (coneGen J 𝔟) *
          χ.harmonicFactor (mixedEmbedding K (coneGen J 𝔟))) *
        (archGaussian (unitScale u y) (mixedEmbedding K (coneGen J 𝔟)) *
          (χ.archWeight (unitScale u y) : ℂ) *
          (archNorm (unitScale u y) : ℂ) ^ (s / 2)) := by
  simp only [archGaussianIntegrand, coe_idealNeZeroEquiv, map_mul, ← unitSMul_smul,
    χ.finiteCharacterField_mul_harmonicFactor_unit_smul, archGaussian_unit_smul,
    archWeight_unitScale, archNorm_unitScale, Complex.ofReal_mul]
  ring

-- Global integrability on `archHaar K` of the weighted Gaussian at a cone generator.
private theorem integrable_archGaussian_coneGen (χ : Grossencharacter K 𝔪)
    (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (𝔟 : InvClassIdeal J) {s : ℂ} (hs : 1 < s.re) :
    Integrable (fun y ↦ archGaussian y (mixedEmbedding K (coneGen J 𝔟)) *
        (χ.archWeight y : ℂ) * (archNorm y : ℂ) ^ (s / 2))
      (archHaar K) :=
  χ.integrable_archGaussian_mul_archWeight_mul_archNorm_cpow
    (norm_pos_of_mem (mixedEmbedding_coneGen_mem J 𝔟)).ne'
    (χ.harmonicExponent_pos_re_add hs)

-- Integrability of each nonzero lattice term on `unitCone D`.
private theorem integrable_unitCone_heckeTheta_term (χ : Grossencharacter K 𝔪)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {s : ℂ} (hs : 1 < s.re)
    (a : {a : (J : Submodule (𝓞 K) K) // a ≠ 0}) :
    Integrable (archGaussianIntegrand χ s (a : K)) ((archHaar K).restrict (unitCone D)) := by
  obtain ⟨⟨𝔟, u⟩, rfl⟩ := (idealNeZeroEquiv J).surjective a
  have hint := ((measurePreserving_unitScale u).integrable_comp_of_integrable
    (χ.integrable_archGaussian_coneGen J 𝔟 hs)).const_mul
    (χ.primitive.finiteCharacterField (coneGen J 𝔟) *
      χ.harmonicFactor (mixedEmbedding K (coneGen J 𝔟)))
  exact hint.integrableOn.congr_fun
    (fun y _ ↦ (archGaussianIntegrand_idealNeZeroEquiv χ J 𝔟 u y s).symm)
    (measurableSet_unitCone hD.measurableSet)

-- Complex weighted Gaussian cone integrals along one ideal orbit `(𝔟, u)` summed over
-- `u : (𝓞 K)ˣ`.
private theorem tsum_unit_setIntegral_archGaussian (χ : Grossencharacter K 𝔪)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    {J : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (hJ : J ∈ idealsPrimeTo ⟨χ.toHeckeCharacter.unitaryPart.finiteConductor,
      χ.toHeckeCharacter.unitaryPart.finiteConductor_ne_bot, ∅⟩)
    (𝔟 : InvClassIdeal J) {s : ℂ} (hs : 1 < s.re) :
    (∑' u : (𝓞 K)ˣ, ∫ y in unitCone D,
        archGaussianIntegrand χ s (idealNeZeroEquiv J (𝔟, u) : K) y ∂archHaar K) =
      (Units.torsionOrder K : ℂ) *
        (∏ w : InfinitePlace K, Gammaℝ (mult w * s + χ.harmonicExponent w)) *
        (χ.toHeckeCharacter.unitaryPart.idealCharacter ⟨J, hJ⟩ : ℂ) *
        ((FractionalIdeal.absNorm J.val : ℚ) : ℂ) ^ (-s) *
        (χ.toHeckeCharacter.unitaryIdealWeight.val 𝔟.val *
          (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s)) := by
  set a₀ := coneGen J 𝔟
  set x₀ := mixedEmbedding K a₀
  have hx₀ : mixedEmbedding.norm x₀ ≠ 0 :=
    (norm_pos_of_mem (mixedEmbedding_coneGen_mem J 𝔟)).ne'
  have hu_eq (u : (𝓞 K)ˣ) :
      (∫ y in unitCone D,
          archGaussianIntegrand χ s (idealNeZeroEquiv J (𝔟, u) : K) y ∂archHaar K) =
        (χ.primitive.finiteCharacterField a₀ * χ.harmonicFactor x₀) *
          ∫ y in unitCone D, archGaussian (unitScale u y) x₀ *
            (χ.archWeight (unitScale u y) : ℂ) *
            (archNorm (unitScale u y) : ℂ) ^ (s / 2) ∂archHaar K := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun (measurableSet_unitCone hD.measurableSet) fun y _ ↦
      archGaussianIntegrand_idealNeZeroEquiv χ J 𝔟 u y s
  simp_rw [hu_eq, tsum_mul_left]
  rw [← torsionOrder_smul_integral_archHaar_eq_tsum_unitCone hD
      (χ.integrable_archGaussian_coneGen J 𝔟 hs),
    nsmul_eq_mul, χ.integral_archGaussian_mul_archWeight_mul_archNorm_cpow x₀
      (χ.harmonicExponent_pos_re_add hs),
    finiteCharacterField_mul_harmonicFactor_coneGen χ hJ 𝔟, χ.norm_harmonicFactor x₀,
    norm_mixedEmbedding_coneGen, Complex.ofReal_mul,
    Complex.ofReal_mul_cpow (Nat.cast_nonneg _), Complex.ofReal_natCast, Complex.ofReal_ratCast]
  have hc :
      ((∏ w : InfinitePlace K, normAtPlace w x₀ ^ χ.harmonicExponent w : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr <| Finset.prod_ne_zero_iff.mpr fun w _ ↦
      pow_ne_zero _ (mixedEmbedding.norm_ne_zero_iff.mp hx₀ w)
  set P : ℂ := ((∏ w : InfinitePlace K, normAtPlace w x₀ ^ χ.harmonicExponent w : ℝ) : ℂ)
  calc
    χ.toHeckeCharacter.unitaryIdealWeight.val 𝔟.val *
          (χ.toHeckeCharacter.unitaryPart.idealCharacter ⟨J, hJ⟩ : ℂ) * P *
        ((Units.torsionOrder K : ℂ) *
          ((∏ w : InfinitePlace K, Gammaℝ (mult w * s + χ.harmonicExponent w)) * P⁻¹ *
            ((Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s) *
              ((FractionalIdeal.absNorm J.val : ℚ) : ℂ) ^ (-s)))) =
        (P * P⁻¹) * ((Units.torsionOrder K : ℂ) *
          (∏ w : InfinitePlace K, Gammaℝ (mult w * s + χ.harmonicExponent w)) *
          (χ.toHeckeCharacter.unitaryPart.idealCharacter ⟨J, hJ⟩ : ℂ) *
          ((FractionalIdeal.absNorm J.val : ℚ) : ℂ) ^ (-s) *
          (χ.toHeckeCharacter.unitaryIdealWeight.val 𝔟.val *
            (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s))) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hc, one_mul]

-- Pointwise finite-sum bound for the twisted Gaussian norms against `latticeTheta` at `y / 2`.
private theorem sum_norm_archGaussianIntegrand_le (χ : Grossencharacter K 𝔪)
    (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (s : ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ (y : realSpace K), (∀ w, 0 < y w) → ∀ x : mixedSpace K,
      ‖(χ.archWeight y : ℂ) * χ.harmonicFactor x * archGaussian y x‖ ≤
        C * ‖archGaussian ((1 / 2 : ℝ) • y) x‖)
    (F : Finset {a : (J : Submodule (𝓞 K) K) // a ≠ 0})
    {y : realSpace K} (hy : ∀ w, 0 < y w) :
    ∑ a ∈ F, ‖archGaussianIntegrand χ s (a : K) y‖ ≤
      C * ‖(archNorm y : ℂ) ^ (s / 2) *
        (latticeTheta (idealLattice K J) ((1 / 2 : ℝ) • y) - 1)‖ := by
  have hhalf : ∀ w, 0 < ((1 / 2 : ℝ) • y) w := fun w ↦ mul_pos (by positivity) (hy w)
  have hterm (a : {a : (J : Submodule (𝓞 K) K) // a ≠ 0}) :
      ‖archGaussianIntegrand χ s (a : K) y‖ ≤
        C * ‖(archNorm y : ℂ) ^ (s / 2)‖ *
          ‖archGaussian ((1 / 2 : ℝ) • y) (mixedEmbedding K (a : K))‖ := by
    simp only [archGaussianIntegrand, norm_mul, mul_assoc C, mul_left_comm C]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have h1 : ‖(χ.archWeight y : ℂ)‖ * (‖χ.primitive.finiteCharacterField a‖ *
        ‖χ.harmonicFactor (mixedEmbedding K a)‖ * ‖archGaussian y (mixedEmbedding K a)‖) =
        ‖χ.primitive.finiteCharacterField a‖ *
          ‖(χ.archWeight y : ℂ) * χ.harmonicFactor (mixedEmbedding K a) *
            archGaussian y (mixedEmbedding K a)‖ := by simp only [norm_mul]; ring
    rw [h1]
    simpa only [one_mul] using mul_le_mul (χ.primitive.norm_finiteCharacterField_le a)
      (hle y hy (mixedEmbedding K a)) (norm_nonneg _) zero_le_one
  let emb : {a : (J : Submodule (𝓞 K) K) // a ≠ 0} ↪ {z : idealLattice K J // z ≠ 0} :=
    ⟨fun a ↦ ⟨idealLatticeEquiv J a.val, fun h ↦ a.property <|
      (idealLatticeEquiv J).injective (h.trans (Subtype.ext (by simp [coe_idealLatticeEquiv])))⟩,
      fun _ _ h ↦ Subtype.ext ((idealLatticeEquiv J).injective (Subtype.ext_iff.mp h))⟩
  have hs_gauss : Summable fun z : {z : idealLattice K J // z ≠ 0} ↦
      ‖archGaussian ((1 / 2 : ℝ) • y) (z : mixedSpace K)‖ :=
    ((summable_archGaussian (idealLattice K J) _ hhalf).subtype _).norm
  have htsum_norm :
      ‖latticeTheta (idealLattice K J) ((1 / 2 : ℝ) • y) - 1‖ =
        ∑' z : {z : idealLattice K J // z ≠ 0},
          ‖archGaussian ((1 / 2 : ℝ) • y) (z : mixedSpace K)‖ := by
    rw [latticeTheta_eq_one_add _ _ hhalf, add_sub_cancel_left]
    simp only [archGaussian_apply, ← Complex.ofReal_tsum, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (tsum_nonneg fun _ ↦ (Real.exp_pos _).le)]
  calc
    ∑ a ∈ F, ‖archGaussianIntegrand χ s (a : K) y‖
      ≤ ∑ a ∈ F, C * ‖(archNorm y : ℂ) ^ (s / 2)‖ *
          ‖archGaussian ((1 / 2 : ℝ) • y) (mixedEmbedding K (a : K))‖ :=
          Finset.sum_le_sum fun a _ ↦ hterm a
    _ = C * ‖(archNorm y : ℂ) ^ (s / 2)‖ *
          ∑ z ∈ F.map emb, ‖archGaussian ((1 / 2 : ℝ) • y) (z : mixedSpace K)‖ := by
          rw [← Finset.mul_sum, Finset.sum_map]
          exact congrArg (C * ‖(archNorm y : ℂ) ^ (s / 2)‖ * ·) <| Finset.sum_congr rfl fun a _ ↦
            congrArg (fun x ↦ ‖archGaussian _ x‖) (coe_idealLatticeEquiv J a.val).symm
    _ ≤ C * ‖(archNorm y : ℂ) ^ (s / 2)‖ *
          ∑' z : {z : idealLattice K J // z ≠ 0},
            ‖archGaussian ((1 / 2 : ℝ) • y) (z : mixedSpace K)‖ :=
          mul_le_mul_of_nonneg_left
            (hs_gauss.sum_le_tsum (F.map emb) fun _ _ ↦ norm_nonneg _)
            (mul_nonneg hC (norm_nonneg _))
    _ = _ := by rw [norm_mul, ← htsum_norm, mul_assoc]

/-- **Absolute convergence of the twisted lattice-point Gaussian integrals over `unitCone D`.**
For `Re s > 1` and any unit fundamental domain `D`, the integrals over `unitCone D` of the
pointwise norms of the weighted Gaussians are summable over all nonzero `a ∈ J`. -/
theorem summable_setIntegral_norm_archGaussian_unitCone (χ : Grossencharacter K 𝔪)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {s : ℂ} (hs : 1 < s.re) :
    Summable fun a : {a : (J : Submodule (𝓞 K) K) // a ≠ 0} ↦
      ∫ y in unitCone D, ‖(archNorm y : ℂ) ^ (s / 2) * ((χ.archWeight y : ℂ) *
        (χ.primitive.finiteCharacterField a * χ.harmonicFactor (mixedEmbedding K a) *
          archGaussian y (mixedEmbedding K a)))‖ ∂archHaar K := by
  let μ := (archHaar K).restrict (unitCone D)
  obtain ⟨C, hC, hle⟩ := χ.exists_norm_archWeight_mul_harmonicFactor_mul_archGaussian_le
  have hint : Integrable (fun y ↦ C * ‖(archNorm y : ℂ) ^ (s / 2) *
      (latticeTheta (idealLattice K J) ((1 / 2 : ℝ) • y) - 1)‖) μ :=
    (integrableOn_unitCone_archNorm_cpow_mul_latticeTheta_smul_sub_one J hD hs
      (by positivity : (0 : ℝ) < 1 / 2)).norm.const_mul C
  refine summable_of_sum_le
    (c := ∫ y in unitCone D, C * ‖(archNorm y : ℂ) ^ (s / 2) *
      (latticeTheta (idealLattice K J) ((1 / 2 : ℝ) • y) - 1)‖ ∂archHaar K)
    (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun F ↦ ?_
  have hF_int : ∀ a ∈ F, Integrable (fun y ↦ ‖archGaussianIntegrand χ s (a : K) y‖) μ :=
    fun a _ ↦ (integrable_unitCone_heckeTheta_term χ hD J hs a).norm
  change ∑ a ∈ F, ∫ y, ‖archGaussianIntegrand χ s (a : K) y‖ ∂μ ≤ _
  rw [← integral_finsetSum F hF_int]
  exact setIntegral_mono_on (integrable_finsetSum F hF_int) hint
    (measurableSet_unitCone hD.measurableSet) fun y hy ↦
      sum_norm_archGaussianIntegrand_le χ J s hC hle F (mem_unitCone.mp hy).1

-- Duplication-formula identity over the complex places.
open scoped Classical in
private theorem two_pow_mul_prod_gammaℝ_two_mul (χ : Grossencharacter K 𝔪) (s : ℂ) :
    (2 : ℂ) ^ nrComplexPlaces K *
        (∏ w : {w : InfinitePlace K // w.IsComplex},
          Gammaℝ (2 * (s + (χ.harmonicExponent w.val : ℂ) / 2))) =
      ((2 : ℂ) ^ s) ^ nrComplexPlaces K *
        (2 : ℂ) ^ (((∑ w : {w : InfinitePlace K // w.IsComplex},
          (χ.harmonicExponent w : ℝ)) / 2 : ℝ) : ℂ) *
        ∏ w : {w : InfinitePlace K // w.IsComplex},
          Gammaℂ (s + (χ.harmonicExponent w.val : ℂ) / 2) := by
  have hr2 : (2 : ℂ) ^ nrComplexPlaces K =
      ∏ _w : {w : InfinitePlace K // w.IsComplex}, (2 : ℂ) := by
    simp
  have hpow_split (w : {w : InfinitePlace K // w.IsComplex}) :
      (2 : ℂ) ^ (s + (χ.harmonicExponent w.val : ℂ) / 2) =
        (2 : ℂ) ^ s * (2 : ℂ) ^ ((χ.harmonicExponent w.val : ℂ) / 2) :=
    Complex.cpow_add _ _ two_ne_zero
  rw [hr2, ← Finset.prod_mul_distrib]
  simp_rw [Complex.two_mul_Gammaℝ_two_mul, hpow_split, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, (TauCeti.cpow_sum two_ne_zero _ _).symm]
  congr 2
  simp only [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast,
    Complex.ofReal_ofNat, Finset.sum_div]

-- Splitting the archimedean Gamma product into real and complex places.
open scoped Classical in
private theorem prod_gammaℝ_eq_prod_real_mul_complex (χ : Grossencharacter K 𝔪) (s : ℂ) :
    (∏ w : InfinitePlace K, Gammaℝ (mult w * s + χ.harmonicExponent w)) =
      (∏ w : {w : InfinitePlace K // w.IsReal}, Gammaℝ (s + (χ.harmonicExponent w.val : ℂ))) *
        ∏ w : {w : InfinitePlace K // w.IsComplex},
          Gammaℝ (2 * (s + (χ.harmonicExponent w.val : ℂ) / 2)) := by
  rw [InfinitePlace.prod_eq_prod_mul_prod]
  congr 1 <;> refine Finset.prod_congr rfl fun w _ ↦ ?_
  · rw [mult_isReal w, Nat.cast_one, one_mul]
  · rw [mult_isComplex w, Nat.cast_ofNat]; ring_nf

-- Prefactor and archimedean gamma cancellation for the twisted Mellin unfolding.
open scoped Classical in
private theorem heckeMellinKernel_prefactor_mul_eq (χ : Grossencharacter K 𝔪)
    (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (s : ℂ) :
    (2 : ℂ) ^ nrComplexPlaces K / (Units.torsionOrder K : ℂ) *
        ((2 : ℝ) ^ (-(∑ w : {w : InfinitePlace K // w.IsComplex},
          (χ.harmonicExponent w : ℝ)) / 2) : ℝ) * (χ.heckeScale J : ℂ) ^ (s / 2) *
        ((Units.torsionOrder K : ℂ) *
          (∏ w : InfinitePlace K, Gammaℝ (mult w * s + χ.harmonicExponent w)) *
          ((FractionalIdeal.absNorm J.val : ℚ) : ℂ) ^ (-s)) =
      ((|discr K| : ℤ) : ℂ) ^ (s / 2) *
        (Ideal.absNorm χ.toHeckeCharacter.finiteConductor : ℂ) ^ (s / 2) *
        (∏ w : {w : InfinitePlace K // w.IsReal},
          Gammaℝ (s + (χ.harmonicExponent w.val : ℂ))) *
        (∏ w : {w : InfinitePlace K // w.IsComplex},
          Gammaℂ (s + (χ.harmonicExponent w.val : ℂ) / 2)) := by
  let r₂ := nrComplexPlaces K
  let P_c : ℝ := ∑ w : {w : InfinitePlace K // w.IsComplex}, (χ.harmonicExponent w : ℝ)
  have hw : (Units.torsionOrder K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Units.torsionOrder_ne_zero K)
  have hNJ_pos : 0 < (FractionalIdeal.absNorm J.val : ℝ) :=
    Rat.cast_pos.mpr (FractionalIdeal.absNorm_pos J.ne_zero)
  have hNJ_cancel :
      ((FractionalIdeal.absNorm J.val : ℝ) : ℂ) ^ s *
        ((FractionalIdeal.absNorm J.val : ℚ) : ℂ) ^ (-s) = 1 := by
    rw [← Complex.ofReal_ratCast,
      ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hNJ_pos.ne'), add_neg_cancel,
      Complex.cpow_zero]
  have hscale :
      (χ.heckeScale J : ℂ) ^ (s / 2) =
        (ZLattice.covolume (idealLattice K J) ^ 2 : ℂ) ^ (s / 2) *
          (Ideal.absNorm χ.toHeckeCharacter.finiteConductor : ℂ) ^ (s / 2) := by
    rw [heckeScale_def, Complex.ofReal_mul,
      Complex.ofReal_mul_cpow (sq_nonneg _), Complex.ofReal_pow, Complex.ofReal_natCast]
  have h2_cancel1 : (((2⁻¹ : ℝ) : ℂ) ^ s) ^ r₂ * ((2 : ℂ) ^ s) ^ r₂ = 1 := by
    rw [← Complex.ofReal_ofNat, ← mul_pow, ← Complex.ofReal_mul_cpow (by positivity)]
    norm_num
  have h2_cancel2 : (((2 : ℝ) ^ (-P_c / 2) : ℝ) : ℂ) * (2 : ℂ) ^ ((P_c / 2 : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_cpow (by positivity), ← Complex.ofReal_ofNat,
      ← Complex.cpow_add _ _ (by norm_num), ← Complex.ofReal_add, neg_div, neg_add_cancel,
      Complex.ofReal_zero, Complex.cpow_zero]
  rw [hscale, covolume_sq_idealLattice_cpow, prod_gammaℝ_eq_prod_real_mul_complex]
  set G_r := ∏ w : {w : InfinitePlace K // w.IsReal}, Gammaℝ (s + (χ.harmonicExponent w.val : ℂ))
  set G_c := ∏ w : {w : InfinitePlace K // w.IsComplex},
    Gammaℝ (2 * (s + (χ.harmonicExponent w.val : ℂ) / 2))
  set D_c := ((|discr K| : ℤ) : ℂ) ^ (s / 2)
  set F_c := (Ideal.absNorm χ.toHeckeCharacter.finiteConductor : ℂ) ^ (s / 2)
  have hrearr1 :
      (2 : ℂ) ^ r₂ / (Units.torsionOrder K : ℂ) * (((2 : ℝ) ^ (-P_c / 2) : ℝ) : ℂ) *
          (((FractionalIdeal.absNorm J.val : ℝ) : ℂ) ^ s * (((2⁻¹ : ℝ) : ℂ) ^ s) ^ r₂ * D_c *
            F_c) *
          ((Units.torsionOrder K : ℂ) * (G_r * G_c) *
            ((FractionalIdeal.absNorm J.val : ℚ) : ℂ) ^ (-s)) =
        ((Units.torsionOrder K : ℂ) / (Units.torsionOrder K : ℂ)) *
          (((FractionalIdeal.absNorm J.val : ℝ) : ℂ) ^ s *
            ((FractionalIdeal.absNorm J.val : ℚ) : ℂ) ^ (-s)) *
          ((((2⁻¹ : ℝ) : ℂ) ^ s) ^ r₂ * ((2 : ℂ) ^ r₂ * G_c)) *
          (((2 : ℝ) ^ (-P_c / 2) : ℝ) : ℂ) * (D_c * F_c * G_r) := by ring
  rw [hrearr1, div_self hw, hNJ_cancel, χ.two_pow_mul_prod_gammaℝ_two_mul s]
  calc
    _ = D_c * F_c * G_r *
          (∏ w : {w : InfinitePlace K // w.IsComplex},
            Gammaℂ (s + (χ.harmonicExponent w.val : ℂ) / 2)) *
          ((((2⁻¹ : ℝ) : ℂ) ^ s) ^ r₂ * ((2 : ℂ) ^ s) ^ r₂) *
          ((((2 : ℝ) ^ (-P_c / 2) : ℝ) : ℂ) * (2 : ℂ) ^ ((P_c / 2 : ℝ) : ℂ)) := by ring
    _ = _ := by rw [h2_cancel1, h2_cancel2, mul_one, mul_one]

-- Dropping the zero lattice point from `χ.heckeTheta J y - χ.heckeEpsilon`.
private theorem tsum_ne_zero_heckeTheta_sub (χ : Grossencharacter K 𝔪)
    (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (y : realSpace K) :
    χ.heckeTheta J y - χ.heckeEpsilon =
      ∑' a : {a : (J : Submodule (𝓞 K) K) // a ≠ 0},
        χ.primitive.finiteCharacterField a * χ.harmonicFactor (mixedEmbedding K a) *
          archGaussian y (mixedEmbedding K a) := by
  have h0 : χ.primitive.finiteCharacterField ((0 : (J : Submodule (𝓞 K) K)) : K) *
      χ.harmonicFactor (mixedEmbedding K (0 : (J : Submodule (𝓞 K) K))) *
      archGaussian y (mixedEmbedding K (0 : (J : Submodule (𝓞 K) K))) = 0 := by
    simp [χ.primitive.finiteCharacterField_zero]
  rw [heckeTheta_def, add_sub_cancel_left]
  exact ((Subtype.val_injective (p := fun a : (J : Submodule (𝓞 K) K) ↦ a ≠ 0)).tsum_eq
    (f := fun a : (J : Submodule (𝓞 K) K) ↦ χ.primitive.finiteCharacterField a *
      χ.harmonicFactor (mixedEmbedding K a) * archGaussian y (mixedEmbedding K a))
    fun a ha ↦ ⟨⟨a, fun ha0 ↦ ha (by rw [ha0]; exact h0)⟩, rfl⟩).symm

-- Unfolding of the cone integral for `χ` at `J` on `Re s > 1`.
private theorem unitCone_integral_heckeTheta_sub (χ : Grossencharacter K 𝔪)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    {J : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (hJ : J ∈ idealsPrimeTo ⟨χ.toHeckeCharacter.unitaryPart.finiteConductor,
      χ.toHeckeCharacter.unitaryPart.finiteConductor_ne_bot, ∅⟩)
    {s : ℂ} (hs : 1 < s.re) :
    ∫ y in unitCone D, (archNorm y : ℂ) ^ (s / 2) *
        ((χ.archWeight y : ℂ) * (χ.heckeTheta J y - χ.heckeEpsilon)) ∂archHaar K =
      (Units.torsionOrder K : ℂ) *
        (∏ w : InfinitePlace K, Gammaℝ (mult w * s + χ.harmonicExponent w)) *
        (χ.toHeckeCharacter.unitaryPart.idealCharacter ⟨J, hJ⟩ : ℂ) *
        ((FractionalIdeal.absNorm J.val : ℚ) : ℂ) ^ (-s) *
        ∑' 𝔟 : InvClassIdeal J, χ.toHeckeCharacter.unitaryIdealWeight.val 𝔟.val *
          (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s) := by
  let μ := (archHaar K).restrict (unitCone D)
  let F : {a : (J : Submodule (𝓞 K) K) // a ≠ 0} → realSpace K → ℂ :=
    fun a ↦ archGaussianIntegrand χ s (a : K)
  have hF_int (a : {a : (J : Submodule (𝓞 K) K) // a ≠ 0}) : Integrable (F a) μ :=
    integrable_unitCone_heckeTheta_term χ hD J hs a
  have hF_sum : Summable fun a ↦ ∫ y, ‖F a y‖ ∂μ :=
    summable_setIntegral_norm_archGaussian_unitCone χ hD J hs
  have hint_eq :
      (∫ y in unitCone D, (archNorm y : ℂ) ^ (s / 2) *
          ((χ.archWeight y : ℂ) * (χ.heckeTheta J y - χ.heckeEpsilon)) ∂archHaar K) =
        ∑' a, ∫ y, F a y ∂μ := by
    refine (setIntegral_congr_fun (measurableSet_unitCone hD.measurableSet) fun y _ ↦ ?_).trans
      (integral_tsum_of_summable_integral_norm hF_int hF_sum).symm
    rw [tsum_ne_zero_heckeTheta_sub, ← tsum_mul_left, ← tsum_mul_left]
    rfl
  have hint_sum : Summable fun a ↦ ∫ y, F a y ∂μ :=
    hF_sum.of_norm_bounded fun a ↦ norm_integral_le_integral_norm (F a)
  have hprod_sum : Summable fun p : InvClassIdeal J × (𝓞 K)ˣ ↦
      ∫ y, F (idealNeZeroEquiv J p) y ∂μ :=
    (idealNeZeroEquiv J).summable_iff.mpr hint_sum
  rw [hint_eq, ← (idealNeZeroEquiv J).tsum_eq, hprod_sum.tsum_prod'
    fun 𝔟 ↦ hprod_sum.comp_injective (Prod.mk_right_injective 𝔟)]
  simp_rw [F, μ, tsum_unit_setIntegral_archGaussian χ hD hJ _ hs, tsum_mul_left]

end Unfolding

/-! ### Mellin-transform unfolding on `Re s > 1` (Neukirch VII (8.3)) -/

open scoped Classical in
/-- **Mellin-transform unfolding of the centered Hecke Mellin kernel**, pre-inverted form: for any
unit fundamental domain `D`, fractional ideal `J` prime to the finite conductor of
`χ.toHeckeCharacter.unitaryPart`, and `Re s > 1`, the centered kernel `χ.heckeMellinKernel D J u -
χ.heckeEpsilon * mellinConstant K` has Mellin transform at `s / 2 + Tr(p) / (2 [K : ℚ])` equal to
`χ_u(J) * χ.unitaryPartialCompletion J s`. -/
theorem hasMellin_heckeMellinKernel_sub_mul_unitaryPartialCompletion
    (χ : Grossencharacter K 𝔪) {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    {J : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (hJ : J ∈ idealsPrimeTo ⟨χ.toHeckeCharacter.unitaryPart.finiteConductor,
      χ.toHeckeCharacter.unitaryPart.finiteConductor_ne_bot, ∅⟩)
    {s : ℂ} (hs : 1 < s.re) :
    HasMellin (fun u ↦ χ.heckeMellinKernel D J u - χ.heckeEpsilon * mellinConstant K)
      (s / 2 + ((χ.harmonicDegree : ℝ) / (2 * (Module.finrank ℚ K : ℝ)) : ℝ))
      ((χ.toHeckeCharacter.unitaryPart.idealCharacter ⟨J, hJ⟩ : ℂ) *
        χ.unitaryPartialCompletion J s) := by
  have hm := χ.hasMellin_heckeMellinKernel_sub J hD hs
  rw [unitCone_integral_heckeTheta_sub χ hD hJ hs] at hm
  refine ⟨hm.1, hm.2.trans ?_⟩
  rw [unitaryPartialCompletion_def]
  calc
    (2 : ℂ) ^ nrComplexPlaces K / (Units.torsionOrder K : ℂ) *
        ((2 : ℝ) ^ (-(∑ w : {w : InfinitePlace K // w.IsComplex},
          (χ.harmonicExponent w : ℝ)) / 2) : ℝ) * (χ.heckeScale J : ℂ) ^ (s / 2) *
        ((Units.torsionOrder K : ℂ) *
          (∏ w : InfinitePlace K, Gammaℝ (mult w * s + χ.harmonicExponent w)) *
          (χ.toHeckeCharacter.unitaryPart.idealCharacter ⟨J, hJ⟩ : ℂ) *
          ((FractionalIdeal.absNorm J.val : ℚ) : ℂ) ^ (-s) *
          ∑' 𝔟 : InvClassIdeal J, χ.toHeckeCharacter.unitaryIdealWeight.val 𝔟.val *
            (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s))
      = (χ.toHeckeCharacter.unitaryPart.idealCharacter ⟨J, hJ⟩ : ℂ) *
          ((2 : ℂ) ^ nrComplexPlaces K / (Units.torsionOrder K : ℂ) *
            ((2 : ℝ) ^ (-(∑ w : {w : InfinitePlace K // w.IsComplex},
              (χ.harmonicExponent w : ℝ)) / 2) : ℝ) * (χ.heckeScale J : ℂ) ^ (s / 2) *
            ((Units.torsionOrder K : ℂ) *
              (∏ w : InfinitePlace K, Gammaℝ (mult w * s + χ.harmonicExponent w)) *
              ((FractionalIdeal.absNorm J.val : ℚ) : ℂ) ^ (-s))) *
          ∑' 𝔟 : InvClassIdeal J, χ.toHeckeCharacter.unitaryIdealWeight.val 𝔟.val *
            (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s) := by ring
    _ = _ := by
        rw [heckeMellinKernel_prefactor_mul_eq χ J s]
        ring

open scoped Classical in
/-- **Mellin-transform representation of the unitary partial completion (`HasMellin` form)**,
Neukirch VII (8.3): for any unit fundamental domain `D`, any fractional ideal `J` prime to the
finite conductor of `χ.toHeckeCharacter.unitaryPart`, and `Re s > 1`,
`χ.unitaryPartialCompletion J s` is the Mellin transform at `s / 2 + Tr(p) / (2 [K : ℚ])` of
`χ_u(J)⁻¹ * (χ.heckeMellinKernel D J u - χ.heckeEpsilon * mellinConstant K)`. -/
theorem hasMellin_inv_mul_heckeMellinKernel_sub
    (χ : Grossencharacter K 𝔪) {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    {J : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (hJ : J ∈ idealsPrimeTo ⟨χ.toHeckeCharacter.unitaryPart.finiteConductor,
      χ.toHeckeCharacter.unitaryPart.finiteConductor_ne_bot, ∅⟩)
    {s : ℂ} (hs : 1 < s.re) :
    HasMellin (fun u ↦ (χ.toHeckeCharacter.unitaryPart.idealCharacter ⟨J, hJ⟩ : ℂ)⁻¹ *
        (χ.heckeMellinKernel D J u - χ.heckeEpsilon * mellinConstant K))
      (s / 2 + ((χ.harmonicDegree : ℝ) / (2 * (Module.finrank ℚ K : ℝ)) : ℝ))
      (χ.unitaryPartialCompletion J s) := by
  have hm := hasMellin_heckeMellinKernel_sub_mul_unitaryPartialCompletion χ hD hJ hs
  simpa only [smul_eq_mul, hm.2,
    inv_mul_cancel_left₀ (Units.ne_zero (χ.toHeckeCharacter.unitaryPart.idealCharacter ⟨J, hJ⟩))]
    using hasMellin_const_smul hm.1 (χ.toHeckeCharacter.unitaryPart.idealCharacter ⟨J, hJ⟩ : ℂ)⁻¹

open scoped Classical in
/-- **Mellin-transform representation of the unitary partial completion (`mellin` form)**,
Neukirch VII (8.3), for any unit fundamental domain `D`, any fractional ideal `J` prime to the
finite conductor of `χ.toHeckeCharacter.unitaryPart`, and `Re s > 1`. -/
theorem unitaryPartialCompletion_eq_mellin
    (χ : Grossencharacter K 𝔪) {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    {J : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (hJ : J ∈ idealsPrimeTo ⟨χ.toHeckeCharacter.unitaryPart.finiteConductor,
      χ.toHeckeCharacter.unitaryPart.finiteConductor_ne_bot, ∅⟩)
    {s : ℂ} (hs : 1 < s.re) :
    χ.unitaryPartialCompletion J s =
      mellin (fun u ↦ (χ.toHeckeCharacter.unitaryPart.idealCharacter ⟨J, hJ⟩ : ℂ)⁻¹ *
        (χ.heckeMellinKernel D J u - χ.heckeEpsilon * mellinConstant K))
        (s / 2 + ((χ.harmonicDegree : ℝ) / (2 * (Module.finrank ℚ K : ℝ)) : ℝ)) :=
  (hasMellin_inv_mul_heckeMellinKernel_sub χ hD hJ hs).2.symm

end TauCeti.LFunctions.Grossencharacter
