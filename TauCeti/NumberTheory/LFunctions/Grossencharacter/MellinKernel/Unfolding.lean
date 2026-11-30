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
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convergence
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.FundamentalCone
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.IdealLattice
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.RingTheory.ClassGroup.Basic
import TauCeti.RingTheory.DedekindDomain.Ideal.UnitsAway
import TauCeti.RingTheory.FractionalIdeal.Norm

/-!
# Unfolding the Hecke Mellin kernel of an ideal class

For a presented algebraic Hecke character `χ` of a number field `K` and a fractional ideal `J`
prime to the finite conductor `𝔣₀` of `χ`, the unitary partial completion (Neukirch VII (8.3))
on `Re s > 1` is

`Λ(𝔎, χ_u, s) =`
`  (|d_K| N(𝔣₀)) ^ (s / 2) (∏_{w real} Γ_ℝ(s + P_w))`
`  × (∏_{w complex} Γ_ℂ(s + P_w / 2)) × ∑_{𝔟 ∈ [J]⁻¹} χ_u(𝔟) N(𝔟) ^ (-s)`,

where `χ_u` is the primitive unitary ideal weight of `χ.toHeckeCharacter` and `P_w` are its
harmonic exponents.

Unfolding the cone integral representation `hasMellin_heckeMellinKernel_sub` along the `(𝓞 K)ˣ`
orbits of nonzero lattice points `idealLattice K J` identifies `Λ(𝔎, χ_u, s)` on `Re s > 1`
with `χ_u(J)⁻¹` times the Mellin transform of
`χ.heckeMellinKernel D J - χ.heckeEpsilon * mellinConstant K`
at the shifted exponent `s / 2 + Tr(p) / (2 [K : ℚ])`. The finite character at a unit orbit splits
off the archimedean sign and phase polynomial on `(𝓞 K)ˣ`, leaving the harmonic factor norm at
the cone generator which cancels the corresponding denominator from the weighted archimedean gamma
integral `integral_archGaussian_mul_archWeight_mul_archNorm_cpow`.

## Main definitions

* `TauCeti.LFunctions.Grossencharacter.unitaryPartialCompletion`: the per-class unitary partial
  completion `Λ(𝔎, χ_u, s)` on `Re s > 1`.

## Main results

* `TauCeti.LFunctions.Grossencharacter.unitaryPartialCompletion_congr` and
  `TauCeti.LFunctions.Grossencharacter.unitaryPartialCompletion_congr_class`: invariance under
  presentation modulus and ideal class.
* `TauCeti.LFunctions.Grossencharacter.unitaryPartialCompletion_eq_completedPartialZeta`:
  specialization to `completedPartialZeta` when the unitary weight is `1` and `Tr(p) = 0`.
* `hasMellin_heckeMellinKernel_sub_eq_mul_unitaryPartialCompletion`,
  `TauCeti.LFunctions.Grossencharacter.hasMellin_unitaryPartialCompletion`, and
  `TauCeti.LFunctions.Grossencharacter.unitaryPartialCompletion_eq_mellin`: Neukirch VII (8.3),
  the Mellin-transform unfolding of the centered Hecke Mellin kernel at `Re s > 1`.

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
/-- **The unitary partial completion** of a Grossencharacter `χ` at a fractional ideal `J`
(Neukirch VII (8.3)): on `Re s > 1`,

`(|d_K| N(𝔣₀)) ^ (s / 2) (∏_{w real} Γ_ℝ(s + P_w)) (∏_{w complex} Γ_ℂ(s + P_w / 2))`
`  × ∑_{𝔟 ∈ [J]⁻¹} χ_u(𝔟) N(𝔟) ^ (-s)`,

where `𝔣₀` and `χ_u` are the finite conductor and primitive unitary ideal weight of
`χ.toHeckeCharacter`, and `P_w = χ.harmonicExponent w`. -/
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
particular when `χ.heckeEpsilon = 1`), `unitaryPartialCompletion` agrees with
`completedPartialZeta` on `Re s > 1`. -/
theorem unitaryPartialCompletion_eq_completedPartialZeta (χ : Grossencharacter K 𝔪)
    (hw : χ.toHeckeCharacter.unitaryIdealWeight = 1) (hdeg : χ.harmonicDegree = 0)
    (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {s : ℂ} (hs : 1 < s.re) :
    χ.unitaryPartialCompletion J s = completedPartialZeta J s := by
  classical
  have hP := χ.harmonicExponent_eq_zero_of_harmonicDegree_eq_zero hdeg
  have hcond : χ.toHeckeCharacter.finiteConductor = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    let v : HeightOneSpectrum (𝓞 K) :=
      ⟨m, hm.isPrime, ne_bot_of_le_ne_bot χ.toHeckeCharacter.finiteConductor_ne_bot hle⟩
    have h0 := χ.toHeckeCharacter.unitaryIdealWeight_apply_of_dvd
      (Ideal.dvd_iff_le.mpr (show χ.toHeckeCharacter.finiteConductor ≤ v.asIdeal from hle))
    have h1 : (1 : UnitaryIdealWeight K).val v.asIdeal = 1 := by
      change (1 : MultiplicativeIdealWeight K) v.asIdeal = 1
      simp [MultiplicativeIdealWeight.one_apply, v.ne_bot]
    rw [hw, h1] at h0
    exact one_ne_zero h0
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
  have h1 : (1 : UnitaryIdealWeight K).val 𝔟.val = 1 := by
    change (1 : MultiplicativeIdealWeight K) 𝔟.val = 1
    simp only [MultiplicativeIdealWeight.one_apply, ite_eq_right_iff, zero_ne_one, imp_false]
    exact mem_nonZeroDivisors_iff_ne_zero.mp 𝔟.val.property
  rw [h1, one_mul]

/-! ### Orbit unfolding over the unit cone -/

section Unfolding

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

-- Product of the finite character and harmonic factor at a unit multiple of the cone generator.
private theorem finiteCharacterField_mul_harmonicFactor_unit_smul (χ : Grossencharacter K 𝔪)
    (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (𝔟 : InvClassIdeal J) (u : (𝓞 K)ˣ) :
    let a₀ := coneGen J 𝔟
    let x₀ := mixedEmbedding K a₀
    χ.primitive.finiteCharacterField ((u : K) * a₀) * χ.harmonicFactor (u • x₀) =
      ((∏ w : InfinitePlace K,
          normAtPlace w (mixedEmbedding K (u : K)) ^ χ.harmonicExponent w : ℝ) : ℂ) *
        (χ.primitive.finiteCharacterField a₀ * χ.harmonicFactor x₀) := by
  intro a₀ x₀
  have hmul :
      χ.primitive.finiteCharacterField ((u : K) * a₀) =
        χ.primitive.finiteCharacterField (u : K) * χ.primitive.finiteCharacterField a₀ := by
    have hcoe : (u : K) = ((unitsToPrimeToSubgroup χ.conductor u : Kˣ) : K) := by
      simp
    rw [hcoe, χ.primitive.finiteCharacterField_coe_mul, χ.primitive.finiteCharacterField_coe]
  have hu :
      χ.primitive.finiteCharacterField (u : K) * χ.harmonicFactor (mixedEmbedding K (u : K)) =
        ((∏ w : InfinitePlace K,
          normAtPlace w (mixedEmbedding K (u : K)) ^ χ.harmonicExponent w : ℝ) : ℂ) := by
    rw [χ.primitive.finiteCharacterField_algebraMap,
      ← harmonicFactor_congr χ.toHeckeCharacter_primitive,
      χ.primitive.finiteCharacter_mul_harmonicFactor_unit u]
    simp_rw [harmonicExponent_congr χ.toHeckeCharacter_primitive]
  have hharm : χ.harmonicFactor (u • x₀) = χ.harmonicFactor (mixedEmbedding K (u : K)) *
      χ.harmonicFactor x₀ := by
    dsimp only [x₀]
    rw [← mixedEmbedding_units_smul, Units.smul_def, Algebra.smul_def,
      ← RingOfIntegers.coe_eq_algebraMap, map_mul, χ.harmonicFactor_mul]
  rw [hmul, hharm, ← hu]
  ring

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
  have hsupp : 𝔣₀.support = χ.conductor.support := by
    ext v
    simp only [𝔣₀, Modulus.mem_support_iff, HeckeCharacter.finiteConductor_unitaryPart,
      χ.finitePart_conductor]
  set a₀ := coneGen J 𝔟
  set ua₀ : Kˣ := Units.mk0 a₀ (coneGen_ne_zero J 𝔟)
  have hprin : toPrincipalIdeal (𝓞 K) K ua₀ =
      FractionalIdeal.mk0 K 𝔟.val * J := by
    apply Units.ext
    rw [Units.val_mul, coe_toPrincipalIdeal, Units.val_mk0, FractionalIdeal.coe_mk0,
      mul_eq_spanSingleton_coneGen J 𝔟]
  by_cases h𝔟 : Ideal.IsPrimeTo (𝔟.val : Ideal (𝓞 K))
      (𝔣₀.support : Set (HeightOneSpectrum (𝓞 K)))
  · have h𝔟_int :
        (𝔟.val : Ideal (𝓞 K)) ∈ NumberFieldArithmetic.integralIdealsAway 𝔣₀.support :=
      NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mpr h𝔟
    have h𝔟_frac : FractionalIdeal.mk0 K 𝔟.val ∈ idealsPrimeTo 𝔣₀ :=
      NumberFieldArithmetic.mem_idealsAway_iff.mpr fun v hv ↦ by
        rw [FractionalIdeal.coe_mk0]
        exact (NumberFieldArithmetic.mem_integralIdealsAway_iff_count_eq_zero.mp h𝔟_int).2 v hv
    have hprin_mem : toPrincipalIdeal (𝓞 K) K ua₀ ∈ idealsPrimeTo 𝔣₀ := by
      rw [hprin]
      exact (idealsPrimeTo 𝔣₀).mul_mem h𝔟_frac hJ
    have hua₀_mem : ua₀ ∈ primeToSubgroup χ.conductor := by
      change ua₀ ∈ (χ.conductor.support : Set (HeightOneSpectrum (𝓞 K)))ᶜ.unit K
      rw [← hsupp]
      exact NumberFieldArithmetic.toPrincipalIdeal_mem_idealsAway_iff.mp hprin_mem
    let a' : primeToSubgroup χ.conductor := ⟨ua₀, hua₀_mem⟩
    have ha'_val : ((a' : Kˣ) : K) = a₀ := Units.val_mk0 (coneGen_ne_zero J 𝔟)
    have hf_eq :
        χ.primitive.finiteCharacterField a₀ = (χ.primitive.finiteCharacterK a' : ℂ) := by
      have h1 := χ.primitive.finiteCharacterField_coe a'
      rw [ha'_val] at h1
      exact h1
    have hmul_ideal :
        χ.toHeckeCharacter.unitaryPart.idealCharacter
            ⟨toPrincipalIdeal (𝓞 K) K ua₀, hprin_mem⟩ =
          χ.toHeckeCharacter.unitaryPart.idealCharacter
              ⟨FractionalIdeal.mk0 K 𝔟.val, h𝔟_frac⟩ *
            χ.toHeckeCharacter.unitaryPart.idealCharacter ⟨J, hJ⟩ :=
      (congrArg χ.toHeckeCharacter.unitaryPart.idealCharacter (Subtype.ext hprin)).trans
        (map_mul _ _ _)
    have h𝔟_char :
        (χ.toHeckeCharacter.unitaryPart.idealCharacter
            ⟨FractionalIdeal.mk0 K 𝔟.val, h𝔟_frac⟩ : ℂ) =
          χ.toHeckeCharacter.unitaryIdealWeight.val 𝔟.val := by
      let f : NumberFieldArithmetic.integralIdealsAway 𝔣₀.support →* ℂ :=
        (Units.coeHom ℂ).comp
          (χ.toHeckeCharacter.unitaryPart.idealCharacter.comp
            (NumberFieldArithmetic.integralIdealsAwayHom K 𝔣₀.support))
      let g : NumberFieldArithmetic.integralIdealsAway 𝔣₀.support →* ℂ :=
        { toFun I := χ.toHeckeCharacter.unitaryIdealWeight.val I
          map_one' := by simp
          map_mul' I₁ I₂ := by simp [map_mul] }
      have hhom : f = g := NumberFieldArithmetic.integralIdealsAway_hom_ext fun v hv ↦ by
        have hvndvd : ¬ v.asIdeal ∣ χ.toHeckeCharacter.finiteConductor := by
          have hvnot : v ∉ 𝔣₀.support := fun h ↦
            (NumberFieldArithmetic.mem_integralIdealsAway_iff.mp hv).2 v h dvd_rfl
          simpa [𝔣₀, Modulus.mem_support_iff, HeckeCharacter.finiteConductor_unitaryPart]
            using hvnot
        obtain ⟨u, hu⟩ := v.exists_unit_valued_eq_exp K (-1)
        simp only [f, g, MonoidHom.comp_apply, Units.coeHom_apply, MonoidHom.coe_mk,
          OneHom.coe_mk]
        rw [χ.toHeckeCharacter.unitaryPart.idealCharacter_apply_prime _ v
            (NumberFieldArithmetic.coe_integralIdealsAwayHom _ _) u hu,
          χ.toHeckeCharacter.unitaryIdealWeight_apply_prime v hvndvd u hu]
      have hval := DFunLike.congr_fun hhom ⟨𝔟.val, h𝔟_int⟩
      have hideal :
          NumberFieldArithmetic.integralIdealsAwayHom K 𝔣₀.support ⟨𝔟.val, h𝔟_int⟩ =
            ⟨FractionalIdeal.mk0 K 𝔟.val, h𝔟_frac⟩ :=
        Subtype.ext (Units.ext (by simp [NumberFieldArithmetic.coe_integralIdealsAwayHom]))
      simpa only [f, g, MonoidHom.comp_apply, Units.coeHom_apply, MonoidHom.coe_mk,
        OneHom.coe_mk, hideal] using hval
    have hkey := χ.finiteCharacterK_mul_harmonicFactor_eq_unitaryPart_idealCharacter_mul_norm
      a' hprin_mem
    rw [ha'_val, ← hf_eq] at hkey
    rw [hkey, hmul_ideal, Units.val_mul, h𝔟_char]
  · have hw0 : χ.toHeckeCharacter.unitaryIdealWeight.val 𝔟.val = 0 := by
      refine χ.toHeckeCharacter.unitaryIdealWeight_apply_of_not_isPrimeTo fun hg ↦ h𝔟 ?_
      have hs_eq :
          {v : HeightOneSpectrum (𝓞 K) | v.asIdeal ∣ χ.toHeckeCharacter.finiteConductor} =
            (𝔣₀.support : Set (HeightOneSpectrum (𝓞 K))) := by
        ext v
        simp [𝔣₀]
      rwa [← hs_eq]
    have hf0 : χ.primitive.finiteCharacterField a₀ = 0 := by
      refine χ.primitive.finiteCharacterField_eq_zero fun y hy ↦ h𝔟 ?_
      have hua₀_eq : ua₀ = (y : Kˣ) := Units.ext hy.symm
      have hy_mem : ua₀ ∈ primeToSubgroup χ.conductor := by
        simpa [hua₀_eq, χ.conductor_primitive] using y.property
      have hprin_mem : toPrincipalIdeal (𝓞 K) K ua₀ ∈ idealsPrimeTo 𝔣₀ := by
        refine NumberFieldArithmetic.toPrincipalIdeal_mem_idealsAway_iff.mpr ?_
        simpa only [hsupp] using hy_mem
      have h𝔟_frac : FractionalIdeal.mk0 K 𝔟.val ∈ idealsPrimeTo 𝔣₀ := by
        have heq : FractionalIdeal.mk0 K 𝔟.val = toPrincipalIdeal (𝓞 K) K ua₀ * J⁻¹ := by
          rw [hprin, mul_assoc, mul_inv_cancel, mul_one]
        rw [heq]
        exact (idealsPrimeTo 𝔣₀).mul_mem hprin_mem ((idealsPrimeTo 𝔣₀).inv_mem hJ)
      exact NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mp
        (NumberFieldArithmetic.mem_integralIdealsAway_iff_count_eq_zero.mpr
          ⟨nonZeroDivisors.coe_ne_zero 𝔟.val, fun v hv ↦ by
            simpa [FractionalIdeal.coe_mk0] using
              NumberFieldArithmetic.mem_idealsAway_iff.mp h𝔟_frac v hv⟩)
    rw [hw0, hf0, zero_mul, zero_mul, zero_mul]

-- Pointwise unit-orbit identity for the weighted Gaussian integrand.
private theorem heckeGaussian_unit_smul (χ : Grossencharacter K 𝔪)
    (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (𝔟 : InvClassIdeal J) (u : (𝓞 K)ˣ)
    (y : realSpace K) (s : ℂ) :
    (archNorm y : ℂ) ^ (s / 2) * ((χ.archWeight y : ℂ) *
      (χ.primitive.finiteCharacterField ((u : K) * coneGen J 𝔟) *
        χ.harmonicFactor (u • mixedEmbedding K (coneGen J 𝔟)) *
        archGaussian y (u • mixedEmbedding K (coneGen J 𝔟)))) =
      (χ.primitive.finiteCharacterField (coneGen J 𝔟) *
          χ.harmonicFactor (mixedEmbedding K (coneGen J 𝔟))) *
        (archGaussian (unitScale u y) (mixedEmbedding K (coneGen J 𝔟)) *
          (χ.archWeight (unitScale u y) : ℂ) *
          (archNorm (unitScale u y) : ℂ) ^ (s / 2)) := by
  rw [finiteCharacterField_mul_harmonicFactor_unit_smul χ J 𝔟 u, archGaussian_unit_smul,
    archWeight_unitScale, archNorm_unitScale, Complex.ofReal_mul]
  ring

-- Compatibility of `mixedEmbedding` with unit multiplication in `(𝓞 K)ˣ`.
omit [NumberField K] in
private theorem mixedEmbedding_unit_coe_mul (u : (𝓞 K)ˣ) (a : K) :
    mixedEmbedding K ((u : K) * a) = u • mixedEmbedding K a := by
  rw [← mixedEmbedding_units_smul, Units.smul_def, Algebra.smul_def,
    ← RingOfIntegers.coe_eq_algebraMap]

-- Bijection between nonzero elements of `J` and pairs `(𝔟, u)` with `𝔟 ∈ [J]⁻¹`,
-- `u : (𝓞 K)ˣ`.
private noncomputable def idealNeZeroEquiv (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    InvClassIdeal J × (𝓞 K)ˣ ≃ {a : (J : Submodule (𝓞 K) K) // a ≠ 0} :=
  (idealLatticeNeZeroEquiv J).trans
    (Equiv.subtypeEquiv (idealLatticeEquiv J).symm fun x ↦ by
      have h0 : idealLatticeEquiv J 0 = 0 := Subtype.ext (by simp [coe_idealLatticeEquiv])
      have heq : (idealLatticeEquiv J).symm x = 0 ↔ x = 0 :=
        (idealLatticeEquiv J).symm_apply_eq.trans (by simp [h0])
      exact not_congr heq.symm)

private theorem coe_idealNeZeroEquiv (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (p : InvClassIdeal J × (𝓞 K)ˣ) :
    ((idealNeZeroEquiv J p : (J : Submodule (𝓞 K) K)) : K) = (p.2 : K) * coneGen J p.1 := by
  apply mixedEmbedding_injective K
  change mixedEmbedding K ((idealLatticeEquiv J).symm (idealLatticeNeZeroEquiv J p).val : K) = _
  rw [← coe_idealLatticeEquiv, (idealLatticeEquiv J).apply_symm_apply,
    coe_idealLatticeNeZeroEquiv, ← mixedEmbedding_unit_coe_mul]

-- Complex weighted Gaussian cone integrals along one ideal orbit `(𝔟, u)` summed over
-- `u : (𝓞 K)ˣ`.
private theorem tsum_unit_setIntegral_heckeGaussian (χ : Grossencharacter K 𝔪)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    {J : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (hJ : J ∈ idealsPrimeTo ⟨χ.toHeckeCharacter.unitaryPart.finiteConductor,
      χ.toHeckeCharacter.unitaryPart.finiteConductor_ne_bot, ∅⟩)
    (𝔟 : InvClassIdeal J) {s : ℂ} (hs : 1 < s.re) :
    (∑' u : (𝓞 K)ˣ, ∫ y in unitCone D,
        (archNorm y : ℂ) ^ (s / 2) * ((χ.archWeight y : ℂ) *
          (χ.primitive.finiteCharacterField ((u : K) * coneGen J 𝔟) *
            χ.harmonicFactor (u • mixedEmbedding K (coneGen J 𝔟)) *
            archGaussian y (u • mixedEmbedding K (coneGen J 𝔟)))) ∂archHaar K) =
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
  have hint₀ :=
    χ.integrable_archGaussian_mul_archWeight_mul_archNorm_cpow hx₀
      (χ.harmonicExponent_pos_re_add hs)
  have hu_eq (u : (𝓞 K)ˣ) :
      (∫ y in unitCone D, (archNorm y : ℂ) ^ (s / 2) * ((χ.archWeight y : ℂ) *
          (χ.primitive.finiteCharacterField ((u : K) * a₀) *
            χ.harmonicFactor (u • x₀) * archGaussian y (u • x₀))) ∂archHaar K) =
        (χ.primitive.finiteCharacterField a₀ * χ.harmonicFactor x₀) *
          ∫ y in unitCone D, archGaussian (unitScale u y) x₀ *
            (χ.archWeight (unitScale u y) : ℂ) *
            (archNorm (unitScale u y) : ℂ) ^ (s / 2) ∂archHaar K := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun (measurableSet_unitCone hD.measurableSet) fun y _ ↦
      heckeGaussian_unit_smul χ J 𝔟 u y s
  simp_rw [hu_eq, tsum_mul_left]
  rw [← torsionOrder_smul_integral_archHaar_eq_tsum_unitCone hD hint₀, nsmul_eq_mul,
    χ.integral_archGaussian_mul_archWeight_mul_archNorm_cpow x₀
      (χ.harmonicExponent_pos_re_add hs),
    finiteCharacterField_mul_harmonicFactor_coneGen χ hJ 𝔟, χ.norm_harmonicFactor x₀,
    norm_mixedEmbedding_coneGen, Complex.ofReal_mul,
    Complex.ofReal_mul_cpow (Nat.cast_nonneg _), Complex.ofReal_natCast, Complex.ofReal_ratCast]
  have hnorm_pos : (∏ w : InfinitePlace K, normAtPlace w x₀ ^ χ.harmonicExponent w) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun w _ ↦
      pow_ne_zero _ (mixedEmbedding.norm_ne_zero_iff.mp hx₀ w)
  have hc :
      ((∏ w : InfinitePlace K, normAtPlace w x₀ ^ χ.harmonicExponent w : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hnorm_pos
  calc
    (χ.toHeckeCharacter.unitaryIdealWeight.val 𝔟.val *
        (χ.toHeckeCharacter.unitaryPart.idealCharacter ⟨J, hJ⟩ : ℂ) *
        ((∏ w : InfinitePlace K, normAtPlace w x₀ ^ χ.harmonicExponent w : ℝ) : ℂ)) *
      ((Units.torsionOrder K : ℂ) *
        ((∏ w : InfinitePlace K, Gammaℝ (mult w * s + χ.harmonicExponent w)) *
          ((∏ w : InfinitePlace K, normAtPlace w x₀ ^ χ.harmonicExponent w : ℝ) : ℂ)⁻¹ *
          ((Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s) *
            ((FractionalIdeal.absNorm J.val : ℚ) : ℂ) ^ (-s))))
      = (Units.torsionOrder K : ℂ) *
          (∏ w : InfinitePlace K, Gammaℝ (mult w * s + χ.harmonicExponent w)) *
          (χ.toHeckeCharacter.unitaryPart.idealCharacter ⟨J, hJ⟩ : ℂ) *
          ((FractionalIdeal.absNorm J.val : ℚ) : ℂ) ^ (-s) *
          (χ.toHeckeCharacter.unitaryIdealWeight.val 𝔟.val *
            (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s)) *
          (((∏ w : InfinitePlace K, normAtPlace w x₀ ^ χ.harmonicExponent w : ℝ) : ℂ) *
            ((∏ w : InfinitePlace K,
              normAtPlace w x₀ ^ χ.harmonicExponent w : ℝ) : ℂ)⁻¹) := by
        ring
    _ = _ := by rw [mul_inv_cancel₀ hc, mul_one]

-- Sum over `(𝓞 K)ˣ` of the norm-weighted real integrals along one ideal orbit.
private theorem tsum_unit_setIntegral_norm_heckeGaussian (χ : Grossencharacter K 𝔪)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (𝔟 : InvClassIdeal J) {s : ℂ} (hs : 1 < s.re) :
    (∑' u : (𝓞 K)ˣ, ∫ y in unitCone D,
        ‖(archNorm y : ℂ) ^ (s / 2) * ((χ.archWeight y : ℂ) *
          (χ.primitive.finiteCharacterField ((u : K) * coneGen J 𝔟) *
            χ.harmonicFactor (u • mixedEmbedding K (coneGen J 𝔟)) *
            archGaussian y (u • mixedEmbedding K (coneGen J 𝔟))))‖ ∂archHaar K) ≤
      (Units.torsionOrder K : ℝ) *
        ‖∏ w : InfinitePlace K, Gammaℝ (mult w * (s.re : ℂ) + χ.harmonicExponent w)‖ *
        (FractionalIdeal.absNorm J.val : ℝ) ^ (-s.re) *
        (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℝ) ^ (-s.re) := by
  set a₀ := coneGen J 𝔟
  set x₀ := mixedEmbedding K a₀
  have hx₀ : mixedEmbedding.norm x₀ ≠ 0 :=
    (norm_pos_of_mem (mixedEmbedding_coneGen_mem J 𝔟)).ne'
  have hint₀ :=
    χ.integrable_archGaussian_mul_archWeight_mul_archNorm_cpow hx₀
      (χ.harmonicExponent_pos_re_add hs)
  have hu_eq (u : (𝓞 K)ˣ) :
      (∫ y in unitCone D,
          ‖(archNorm y : ℂ) ^ (s / 2) * ((χ.archWeight y : ℂ) *
            (χ.primitive.finiteCharacterField ((u : K) * a₀) *
              χ.harmonicFactor (u • x₀) * archGaussian y (u • x₀)))‖ ∂archHaar K) =
        ‖χ.primitive.finiteCharacterField a₀ * χ.harmonicFactor x₀‖ *
          ∫ y in unitCone D,
            ‖archGaussian (unitScale u y) x₀ * (χ.archWeight (unitScale u y) : ℂ) *
              (archNorm (unitScale u y) : ℂ) ^ (s / 2)‖ ∂archHaar K := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_unitCone hD.measurableSet) fun y _ ↦ ?_
    rw [heckeGaussian_unit_smul χ J 𝔟 u y s, norm_mul]
  have hsum_base :
      (∑' u : (𝓞 K)ˣ, ∫ y in unitCone D,
          ‖archGaussian (unitScale u y) x₀ * (χ.archWeight (unitScale u y) : ℂ) *
            (archNorm (unitScale u y) : ℂ) ^ (s / 2)‖ ∂archHaar K) =
        (Units.torsionOrder K : ℝ) *
          ∫ y, ‖archGaussian y x₀ * (χ.archWeight y : ℂ) * (archNorm y : ℂ) ^ (s / 2)‖
            ∂archHaar K := by
    simpa only [nsmul_eq_mul] using
      (torsionOrder_smul_integral_archHaar_eq_tsum_unitCone hD hint₀.norm).symm
  have hfull_eq :
      (∫ y, ‖archGaussian y x₀ * (χ.archWeight y : ℂ) * (archNorm y : ℂ) ^ (s / 2)‖
          ∂archHaar K) =
        ‖∏ w : InfinitePlace K, Gammaℝ (mult w * (s.re : ℂ) + χ.harmonicExponent w)‖ *
          (∏ w : InfinitePlace K, normAtPlace w x₀ ^ χ.harmonicExponent w)⁻¹ *
          (FractionalIdeal.absNorm J.val : ℝ) ^ (-s.re) *
          (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℝ) ^ (-s.re) := by
    have hae :
        (∫ y, archGaussian y x₀ * (χ.archWeight y : ℂ) *
            (archNorm y : ℂ) ^ ((s.re : ℂ) / 2) ∂archHaar K) =
          ((∫ y, ‖archGaussian y x₀ * (χ.archWeight y : ℂ) *
                (archNorm y : ℂ) ^ (s / 2)‖ ∂archHaar K : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae ?_
      filter_upwards [ae_archHaar_pos] with y hy
      have hN := archNorm_pos hy
      have hW := χ.archWeight_nonneg fun w ↦ (hy w).le
      have hσ : (s.re : ℂ) / 2 = ((s.re / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hW,
        Complex.norm_cpow_eq_rpow_re_of_pos hN, div_ofNat_re,
        archGaussian_apply, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        Complex.ofReal_mul, Complex.ofReal_mul, hσ, ← Complex.ofReal_cpow hN.le]
    have hcond : ∀ w : InfinitePlace K,
        0 < (mult w : ℝ) * (s.re : ℂ).re + χ.harmonicExponent w := by
      simpa using χ.harmonicExponent_pos_re_add hs
    have hI_pos : 0 < (FractionalIdeal.absNorm J.val : ℝ) :=
      Rat.cast_pos.mpr (FractionalIdeal.absNorm_pos J.ne_zero)
    have h𝔟_pos : (0 : ℝ) < Ideal.absNorm (𝔟 : Ideal (𝓞 K)) :=
      Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors 𝔟.val)
    have hprod_pos : 0 ≤ ∏ w : InfinitePlace K, normAtPlace w x₀ ^ χ.harmonicExponent w :=
      Finset.prod_nonneg fun w _ ↦ pow_nonneg (normAtPlace_nonneg w x₀) _
    have hint_val := congrArg Norm.norm hae
    rw [Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
      χ.integral_archGaussian_mul_archWeight_mul_archNorm_cpow x₀ hcond,
      norm_mixedEmbedding_coneGen, norm_mul, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hprod_pos, Complex.ofReal_mul,
      Complex.ofReal_mul_cpow (Nat.cast_nonneg _), norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos h𝔟_pos,
      Complex.norm_cpow_eq_rpow_re_of_pos hI_pos, neg_re, ofReal_re]
      at hint_val
    rw [← hint_val]
    ring
  have hnorm_pos : (∏ w : InfinitePlace K, normAtPlace w x₀ ^ χ.harmonicExponent w) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun w _ ↦
      pow_ne_zero _ (mixedEmbedding.norm_ne_zero_iff.mp hx₀ w)
  have hc_le : ‖χ.primitive.finiteCharacterField a₀ * χ.harmonicFactor x₀‖ ≤
      ∏ w : InfinitePlace K, normAtPlace w x₀ ^ χ.harmonicExponent w := by
    rw [norm_mul, χ.norm_harmonicFactor x₀]
    exact mul_le_of_le_one_left
      (Finset.prod_nonneg fun w _ ↦ pow_nonneg (normAtPlace_nonneg w x₀) _)
      (χ.primitive.norm_finiteCharacterField_le a₀)
  simp_rw [hu_eq, tsum_mul_left, hsum_base]
  have hnonneg : 0 ≤ (Units.torsionOrder K : ℝ) *
      ∫ y, ‖archGaussian y x₀ * (χ.archWeight y : ℂ) * (archNorm y : ℂ) ^ (s / 2)‖
        ∂archHaar K :=
    mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _)
  refine (mul_le_mul_of_nonneg_right hc_le hnonneg).trans_eq ?_
  rw [hfull_eq]
  calc
    (∏ w : InfinitePlace K, normAtPlace w x₀ ^ χ.harmonicExponent w) *
        ((Units.torsionOrder K : ℝ) *
          (‖∏ w : InfinitePlace K, Gammaℝ (mult w * (s.re : ℂ) + χ.harmonicExponent w)‖ *
            (∏ w : InfinitePlace K, normAtPlace w x₀ ^ χ.harmonicExponent w)⁻¹ *
            (FractionalIdeal.absNorm J.val : ℝ) ^ (-s.re) *
            (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℝ) ^ (-s.re)))
      = ((∏ w : InfinitePlace K, normAtPlace w x₀ ^ χ.harmonicExponent w) *
            (∏ w : InfinitePlace K, normAtPlace w x₀ ^ χ.harmonicExponent w)⁻¹) *
          ((Units.torsionOrder K : ℝ) *
            ‖∏ w : InfinitePlace K,
                Gammaℝ (mult w * (s.re : ℂ) + χ.harmonicExponent w)‖ *
            (FractionalIdeal.absNorm J.val : ℝ) ^ (-s.re) *
            (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℝ) ^ (-s.re)) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hnorm_pos, one_mul]

/-- **Absolute convergence of the twisted lattice-point Gaussian integrals over `unitCone D`.**
For `Re s > 1` and any unit fundamental domain `D`, the integrals over `unitCone D` of the
pointwise norms of the weighted Gaussians are summable over all nonzero `a ∈ J`. -/
theorem summable_setIntegral_norm_heckeGaussian_unitCone (χ : Grossencharacter K 𝔪)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {s : ℂ} (hs : 1 < s.re) :
    Summable fun a : {a : (J : Submodule (𝓞 K) K) // a ≠ 0} ↦
      ∫ y in unitCone D, ‖(archNorm y : ℂ) ^ (s / 2) * ((χ.archWeight y : ℂ) *
        (χ.primitive.finiteCharacterField a * χ.harmonicFactor (mixedEmbedding K a) *
          archGaussian y (mixedEmbedding K a)))‖ ∂archHaar K := by
  rw [← (idealNeZeroEquiv J).summable_iff]
  refine (summable_prod_of_nonneg fun p ↦ integral_nonneg fun _ ↦ norm_nonneg _).mpr
    ⟨fun 𝔟 ↦ ?_, ?_⟩
  · set a₀ := coneGen J 𝔟
    set x₀ := mixedEmbedding K a₀
    have hx₀ : mixedEmbedding.norm x₀ ≠ 0 :=
      (norm_pos_of_mem (mixedEmbedding_coneGen_mem J 𝔟)).ne'
    have hint₀ :=
      χ.integrable_archGaussian_mul_archWeight_mul_archNorm_cpow hx₀
        (χ.harmonicExponent_pos_re_add hs)
    refine ((summable_setIntegral_norm_unitCone hD hint₀).mul_left
      ‖χ.primitive.finiteCharacterField a₀ * χ.harmonicFactor x₀‖).congr fun u ↦ ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_unitCone hD.measurableSet) fun y _ ↦ ?_
    rw [coe_idealNeZeroEquiv, mixedEmbedding_unit_coe_mul, heckeGaussian_unit_smul χ J 𝔟 u y s]
    dsimp only [a₀, x₀]
    simp only [norm_mul, mul_assoc]
  · refine (((TauCeti.summable_absNorm_rpow_ideal_iff (K := K)).mpr hs).subtype _ |>.mul_left
      ((Units.torsionOrder K : ℝ) *
        ‖∏ w : InfinitePlace K, Gammaℝ (mult w * (s.re : ℂ) + χ.harmonicExponent w)‖ *
        (FractionalIdeal.absNorm J.val : ℝ) ^ (-s.re))).of_nonneg_of_le
      (fun 𝔟 ↦ tsum_nonneg fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun 𝔟 ↦ ?_
    have hle := tsum_unit_setIntegral_norm_heckeGaussian χ hD J 𝔟 hs
    refine le_trans (le_of_eq (tsum_congr fun u ↦ setIntegral_congr_fun
      (measurableSet_unitCone hD.measurableSet) fun y _ ↦ ?_)) (hle.trans_eq ?_)
    · rw [coe_idealNeZeroEquiv, mixedEmbedding_unit_coe_mul]
    · simp only [Function.comp_def]

-- Complex power `(V_{σ(J)} ^ 2) ^ (s / 2)` expanded in terms of `N(J)`, `2 ^ (-r₂)`,
-- and `|d_K|`.
open scoped Classical in
private theorem covolume_sq_idealLattice_cpow (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (s : ℂ) :
    (ZLattice.covolume (idealLattice K J) ^ 2 : ℂ) ^ (s / 2) =
      ((FractionalIdeal.absNorm J.val : ℝ) : ℂ) ^ s *
        (((2⁻¹ : ℝ) : ℂ) ^ s) ^ nrComplexPlaces K *
        (((|discr K| : ℤ) : ℂ)) ^ (s / 2) := by
  set N_J : ℝ := (FractionalIdeal.absNorm J.val : ℝ)
  set D_K : ℝ := ((|discr K| : ℤ) : ℝ)
  have hNJ_pos : 0 < N_J := Rat.cast_pos.mpr (FractionalIdeal.absNorm_pos J.ne_zero)
  have hDK_pos : 0 < D_K := Int.cast_pos.mpr (abs_pos.mpr (discr_ne_zero K))
  have hV_pos : 0 < ZLattice.covolume (idealLattice K J) := ZLattice.covolume_pos (idealLattice K J)
  have h1 : (ZLattice.covolume (idealLattice K J) ^ 2 : ℂ) ^ (s / 2) =
      (ZLattice.covolume (idealLattice K J) : ℂ) ^ s := by
    rw [TauCeti.ofReal_pow_cpow hV_pos.le 2 (s / 2), Nat.cast_ofNat,
      mul_div_cancel₀ _ two_ne_zero]
  have hcov : ZLattice.covolume (idealLattice K J) = N_J * 2⁻¹ ^ nrComplexPlaces K * √D_K := by
    rw [covolume_idealLattice]
    simp [N_J, D_K]
  rw [h1, hcov, Complex.ofReal_mul,
    Complex.ofReal_mul_cpow (mul_nonneg hNJ_pos.le (by positivity)),
    Complex.ofReal_mul, Complex.ofReal_mul_cpow hNJ_pos.le, Complex.ofReal_pow,
    TauCeti.ofReal_pow_cpow (by positivity) (nrComplexPlaces K) s, Complex.cpow_nat_mul,
    Real.sqrt_eq_rpow, ← Complex.cpow_mul_ofReal_nonneg hDK_pos.le,
    Complex.ofReal_intCast |discr K|]
  congr 2
  push_cast
  ring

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
  have hw : (Units.torsionOrder K : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Units.torsionOrder_ne_zero K)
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
  have hgamma_split :
      (∏ w : InfinitePlace K, Gammaℝ (mult w * s + χ.harmonicExponent w)) =
        (∏ w : {w : InfinitePlace K // w.IsReal},
            Gammaℝ (s + (χ.harmonicExponent w.val : ℂ))) *
          ∏ w : {w : InfinitePlace K // w.IsComplex},
            Gammaℝ (2 * (s + (χ.harmonicExponent w.val : ℂ) / 2)) := by
    rw [InfinitePlace.prod_eq_prod_mul_prod]
    congr 1
    · refine Finset.prod_congr rfl fun w _ ↦ ?_
      rw [mult_isReal w, Nat.cast_one, one_mul]
    · refine Finset.prod_congr rfl fun w _ ↦ ?_
      rw [mult_isComplex w, Nat.cast_ofNat]
      ring_nf
  have h2gamma :
      (2 : ℂ) ^ r₂ *
          (∏ w : {w : InfinitePlace K // w.IsComplex},
            Gammaℝ (2 * (s + (χ.harmonicExponent w.val : ℂ) / 2))) =
        ((2 : ℂ) ^ s) ^ r₂ *
          (2 : ℂ) ^ ((P_c / 2 : ℝ) : ℂ) *
          ∏ w : {w : InfinitePlace K // w.IsComplex},
            Gammaℂ (s + (χ.harmonicExponent w.val : ℂ) / 2) := by
    have hr2 : (2 : ℂ) ^ r₂ = ∏ _w : {w : InfinitePlace K // w.IsComplex}, (2 : ℂ) := by
      simp [r₂]
    have hpow_split (w : {w : InfinitePlace K // w.IsComplex}) :
        (2 : ℂ) ^ (s + (χ.harmonicExponent w.val : ℂ) / 2) =
          (2 : ℂ) ^ s * (2 : ℂ) ^ ((χ.harmonicExponent w.val : ℂ) / 2) :=
      Complex.cpow_add _ _ two_ne_zero
    have hcard : Fintype.card {w : InfinitePlace K // w.IsComplex} = r₂ := rfl
    have hpow_sum (t : Finset {w : InfinitePlace K // w.IsComplex}) :
        (∏ w ∈ t, (2 : ℂ) ^ ((χ.harmonicExponent w.val : ℂ) / 2)) =
          (2 : ℂ) ^ (∑ w ∈ t, (χ.harmonicExponent w.val : ℂ) / 2) := by
      induction t using Finset.induction with
      | empty => simp
      | insert w t hw ih =>
        rw [Finset.prod_insert hw, Finset.sum_insert hw, Complex.cpow_add _ _ two_ne_zero, ih]
    rw [hr2, ← Finset.prod_mul_distrib]
    simp_rw [Complex.two_mul_Gammaℝ_two_mul, hpow_split, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, hcard, hpow_sum]
    congr 2
    simp only [P_c, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast,
      Complex.ofReal_ofNat, Finset.sum_div]
  have h2_cancel1 : (((2⁻¹ : ℝ) : ℂ) ^ s) ^ r₂ * ((2 : ℂ) ^ s) ^ r₂ = 1 := by
    rw [← Complex.ofReal_ofNat, ← mul_pow, ← Complex.ofReal_mul_cpow (by positivity)]
    norm_num
  have h2_cancel2 :
      (((2 : ℝ) ^ (-P_c / 2) : ℝ) : ℂ) * (2 : ℂ) ^ ((P_c / 2 : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_cpow (by positivity), ← Complex.ofReal_ofNat,
      ← Complex.cpow_add _ _ (by norm_num), ← Complex.ofReal_add]
    rw [show ((-P_c / 2 + P_c / 2 : ℝ) : ℂ) = 0 by push_cast; ring, Complex.cpow_zero]
  rw [hscale, covolume_sq_idealLattice_cpow, hgamma_split]
  set G_r := ∏ w : {w : InfinitePlace K // w.IsReal},
    Gammaℝ (s + (χ.harmonicExponent w.val : ℂ))
  set G_c := ∏ w : {w : InfinitePlace K // w.IsComplex},
    Gammaℂ (s + (χ.harmonicExponent w.val : ℂ) / 2)
  set D_c := ((|discr K| : ℤ) : ℂ) ^ (s / 2)
  set F_c := (Ideal.absNorm χ.toHeckeCharacter.finiteConductor : ℂ) ^ (s / 2)
  calc
    (2 : ℂ) ^ r₂ / (Units.torsionOrder K : ℂ) *
        (((2 : ℝ) ^ (-P_c / 2) : ℝ) : ℂ) *
        (((FractionalIdeal.absNorm J.val : ℝ) : ℂ) ^ s *
          (((2⁻¹ : ℝ) : ℂ) ^ s) ^ r₂ * D_c * F_c) *
        ((Units.torsionOrder K : ℂ) * (G_r *
          ∏ w : {w : InfinitePlace K // w.IsComplex},
            Gammaℝ (2 * (s + (χ.harmonicExponent w.val : ℂ) / 2))) *
          ((FractionalIdeal.absNorm J.val : ℚ) : ℂ) ^ (-s))
      = ((Units.torsionOrder K : ℂ) / (Units.torsionOrder K : ℂ)) *
          (((FractionalIdeal.absNorm J.val : ℝ) : ℂ) ^ s *
            ((FractionalIdeal.absNorm J.val : ℚ) : ℂ) ^ (-s)) *
          ((((2⁻¹ : ℝ) : ℂ) ^ s) ^ r₂ *
            ((2 : ℂ) ^ r₂ * ∏ w : {w : InfinitePlace K // w.IsComplex},
              Gammaℝ (2 * (s + (χ.harmonicExponent w.val : ℂ) / 2)))) *
          (((2 : ℝ) ^ (-P_c / 2) : ℝ) : ℂ) * (D_c * F_c * G_r) := by ring
    _ = 1 * 1 * ((((2⁻¹ : ℝ) : ℂ) ^ s) ^ r₂ * ((2 : ℂ) ^ s) ^ r₂ *
          (2 : ℂ) ^ ((P_c / 2 : ℝ) : ℂ) * G_c) *
          (((2 : ℝ) ^ (-P_c / 2) : ℝ) : ℂ) * (D_c * F_c * G_r) := by
        rw [div_self hw, hNJ_cancel, h2gamma]
        ring
    _ = (D_c * F_c * G_r * G_c) *
          ((((2⁻¹ : ℝ) : ℂ) ^ s) ^ r₂ * ((2 : ℂ) ^ s) ^ r₂) *
          ((((2 : ℝ) ^ (-P_c / 2) : ℝ) : ℂ) * (2 : ℂ) ^ ((P_c / 2 : ℝ) : ℂ)) := by ring
    _ = D_c * F_c * G_r * G_c := by rw [h2_cancel1, h2_cancel2, mul_one, mul_one]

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
  let F : {a : (J : Submodule (𝓞 K) K) // a ≠ 0} → realSpace K → ℂ := fun a y ↦
    (archNorm y : ℂ) ^ (s / 2) * ((χ.archWeight y : ℂ) *
      (χ.primitive.finiteCharacterField a * χ.harmonicFactor (mixedEmbedding K a) *
        archGaussian y (mixedEmbedding K a)))
  have hF_int (a : {a : (J : Submodule (𝓞 K) K) // a ≠ 0}) : Integrable (F a) μ := by
    have ha_ne : (a.val : K) ≠ 0 := by
      simpa only [ne_eq, Submodule.coe_eq_zero] using a.property
    have hx_ne : mixedEmbedding.norm (mixedEmbedding K (a.val : K)) ≠ 0 := by
      rw [ne_eq, mixedEmbedding.norm_eq_zero_iff' (Set.mem_range_self _)]
      exact mt (fun h ↦ mixedEmbedding_injective K (h.trans (map_zero _).symm)) ha_ne
    have hint := (χ.integrable_archGaussian_mul_archWeight_mul_archNorm_cpow hx_ne
      (χ.harmonicExponent_pos_re_add hs)).const_mul
      (χ.primitive.finiteCharacterField a * χ.harmonicFactor (mixedEmbedding K a))
    refine hint.integrableOn.congr_fun (fun y _ ↦ ?_) (measurableSet_unitCone hD.measurableSet)
    dsimp only [F]
    ring
  have hF_sum : Summable fun a ↦ ∫ y, ‖F a y‖ ∂μ :=
    summable_setIntegral_norm_heckeGaussian_unitCone χ hD J hs
  have hint_eq :
      (∫ y in unitCone D, (archNorm y : ℂ) ^ (s / 2) *
          ((χ.archWeight y : ℂ) * (χ.heckeTheta J y - χ.heckeEpsilon)) ∂archHaar K) =
        ∑' a, ∫ y, F a y ∂μ := by
    refine (setIntegral_congr_fun (measurableSet_unitCone hD.measurableSet) fun y _ ↦ ?_).trans
      (integral_tsum_of_summable_integral_norm hF_int hF_sum).symm
    have h0 : χ.primitive.finiteCharacterField ((0 : (J : Submodule (𝓞 K) K)) : K) *
        χ.harmonicFactor (mixedEmbedding K (0 : (J : Submodule (𝓞 K) K))) *
        archGaussian y (mixedEmbedding K (0 : (J : Submodule (𝓞 K) K))) = 0 := by
      simp [χ.primitive.finiteCharacterField_zero]
    have hsub :
        (∑' a : {a : (J : Submodule (𝓞 K) K) // a ≠ 0},
          χ.primitive.finiteCharacterField a * χ.harmonicFactor (mixedEmbedding K a) *
            archGaussian y (mixedEmbedding K a)) =
          ∑' a : (J : Submodule (𝓞 K) K),
            χ.primitive.finiteCharacterField a * χ.harmonicFactor (mixedEmbedding K a) *
              archGaussian y (mixedEmbedding K a) :=
      (Subtype.val_injective (p := fun a : (J : Submodule (𝓞 K) K) ↦ a ≠ 0)).tsum_eq
        (f := fun a : (J : Submodule (𝓞 K) K) ↦ χ.primitive.finiteCharacterField a *
          χ.harmonicFactor (mixedEmbedding K a) * archGaussian y (mixedEmbedding K a))
        fun a ha ↦ ⟨⟨a, fun ha0 ↦ ha (by rw [ha0]; exact h0)⟩, rfl⟩
    rw [heckeTheta_def, add_sub_cancel_left, ← hsub, ← tsum_mul_left, ← tsum_mul_left]
  have hint_sum : Summable fun a ↦ ∫ y, F a y ∂μ :=
    hF_sum.of_norm_bounded fun a ↦ norm_integral_le_integral_norm (F a)
  have hprod_sum : Summable fun p : InvClassIdeal J × (𝓞 K)ˣ ↦
      ∫ y, F (idealNeZeroEquiv J p) y ∂μ :=
    (idealNeZeroEquiv J).summable_iff.mpr hint_sum
  rw [hint_eq, ← (idealNeZeroEquiv J).tsum_eq, hprod_sum.tsum_prod'
    fun 𝔟 ↦ hprod_sum.comp_injective (Prod.mk_right_injective 𝔟)]
  have hinner (𝔟 : InvClassIdeal J) :
      (∑' u : (𝓞 K)ˣ, ∫ y, F (idealNeZeroEquiv J (𝔟, u)) y ∂μ) =
        (Units.torsionOrder K : ℂ) *
          (∏ w : InfinitePlace K, Gammaℝ (mult w * s + χ.harmonicExponent w)) *
          (χ.toHeckeCharacter.unitaryPart.idealCharacter ⟨J, hJ⟩ : ℂ) *
          ((FractionalIdeal.absNorm J.val : ℚ) : ℂ) ^ (-s) *
          (χ.toHeckeCharacter.unitaryIdealWeight.val 𝔟.val *
            (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s)) := by
    refine (tsum_congr fun u ↦ setIntegral_congr_fun (measurableSet_unitCone hD.measurableSet)
      fun y _ ↦ ?_).trans (tsum_unit_setIntegral_heckeGaussian χ hD hJ 𝔟 hs)
    simp only [F, coe_idealNeZeroEquiv, mixedEmbedding_unit_coe_mul]
  simp_rw [hinner, tsum_mul_left]

end Unfolding

/-! ### Mellin-transform unfolding on `Re s > 1` (Neukirch VII (8.3)) -/

open scoped Classical in
/-- **Mellin-transform unfolding of the centered Hecke Mellin kernel**, pre-inverted form: for any
unit fundamental domain `D`, fractional ideal `J` prime to the finite conductor of
`χ.toHeckeCharacter.unitaryPart`, and `Re s > 1`, the centered kernel `χ.heckeMellinKernel D J u -
χ.heckeEpsilon * mellinConstant K` has Mellin transform at `s / 2 + Tr(p) / (2 [K : ℚ])` equal to
`χ_u(J) * χ.unitaryPartialCompletion J s`. -/
theorem hasMellin_heckeMellinKernel_sub_eq_mul_unitaryPartialCompletion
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
Neukirch VII (8.3): for `Re s > 1`, `χ.unitaryPartialCompletion J s` is the Mellin transform at
`s / 2 + Tr(p) / (2 [K : ℚ])` of
`χ_u(J)⁻¹ * (χ.heckeMellinKernel D J u - χ.heckeEpsilon * mellinConstant K)`. -/
theorem hasMellin_unitaryPartialCompletion
    (χ : Grossencharacter K 𝔪) {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    {J : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (hJ : J ∈ idealsPrimeTo ⟨χ.toHeckeCharacter.unitaryPart.finiteConductor,
      χ.toHeckeCharacter.unitaryPart.finiteConductor_ne_bot, ∅⟩)
    {s : ℂ} (hs : 1 < s.re) :
    HasMellin (fun u ↦ (χ.toHeckeCharacter.unitaryPart.idealCharacter ⟨J, hJ⟩ : ℂ)⁻¹ *
        (χ.heckeMellinKernel D J u - χ.heckeEpsilon * mellinConstant K))
      (s / 2 + ((χ.harmonicDegree : ℝ) / (2 * (Module.finrank ℚ K : ℝ)) : ℝ))
      (χ.unitaryPartialCompletion J s) := by
  let c : ℂ := χ.toHeckeCharacter.unitaryPart.idealCharacter ⟨J, hJ⟩
  have hc : c ≠ 0 := Units.ne_zero _
  have hm := hasMellin_heckeMellinKernel_sub_eq_mul_unitaryPartialCompletion χ hD hJ hs
  refine ⟨?_, ?_⟩
  · simpa only [MellinConvergent, IntegrableOn, smul_eq_mul, mul_left_comm] using
      hm.1.const_mul c⁻¹
  · have h_eq :
        (fun t : ℝ ↦ (t : ℂ) ^ (s / 2 +
            ((χ.harmonicDegree : ℝ) / (2 * (Module.finrank ℚ K : ℝ)) : ℝ) - 1) •
            (c⁻¹ * (χ.heckeMellinKernel D J t - χ.heckeEpsilon * mellinConstant K))) =
          fun t : ℝ ↦ c⁻¹ * ((t : ℂ) ^ (s / 2 +
            ((χ.harmonicDegree : ℝ) / (2 * (Module.finrank ℚ K : ℝ)) : ℝ) - 1) •
            (χ.heckeMellinKernel D J t - χ.heckeEpsilon * mellinConstant K)) := by
      ext t
      simp only [smul_eq_mul]
      ring
    change ∫ t in Ioi 0, _ = _
    rw [h_eq, integral_const_mul]
    change c⁻¹ * mellin
        (fun u ↦ χ.heckeMellinKernel D J u - χ.heckeEpsilon * mellinConstant K)
        (s / 2 + ((χ.harmonicDegree : ℝ) / (2 * (Module.finrank ℚ K : ℝ)) : ℝ)) = _
    rw [hm.2]
    change c⁻¹ * (c * χ.unitaryPartialCompletion J s) = _
    rw [inv_mul_cancel_left₀ hc]

open scoped Classical in
/-- **Mellin-transform representation of the unitary partial completion (`mellin` form)**,
Neukirch VII (8.3). -/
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
  (hasMellin_unitaryPartialCompletion χ hD hJ hs).2.symm

end TauCeti.LFunctions.Grossencharacter
