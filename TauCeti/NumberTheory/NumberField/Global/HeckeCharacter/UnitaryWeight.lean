/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FiniteComponent
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Shift
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Weight
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Character.Primitive
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Ideal
import TauCeti.NumberTheory.NumberField.Global.RayClass.Character.Conductor
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# The primitive unitary ideal weight of a Hecke character

Every Hecke character `χ` of a number field `K` decomposes as `χ = χ_u · ‖·‖ ^ σ` into its unitary
part `χ_u` and a real power of the idele class norm
(`HeckeCharacter.unitaryPart_mul_normPow_shift`). Since the norm character `‖·‖ ^ s` is trivial on
the local integral units `𝓞_vˣ` at every finite place `v`
(`HeckeCharacter.conductorExponent_normPow`), twisting by it does not alter local ramification:
`χ_u` and `χ` have the same conductor exponents and the same finite conductor
(`HeckeCharacter.finiteConductor_unitaryPart`).

Evaluating the canonical ideal character of `χ_u` (`HeckeCharacter.idealCharacter`) on the integral
ideals prime to `χ.finiteConductor` and extending by zero on all ideals meeting `χ.finiteConductor`
produces a completely multiplicative unitary ideal weight `HeckeCharacter.unitaryIdealWeight`. Its
bad primes are precisely the prime divisors of `χ.finiteConductor`, and at every unramified prime
`v ∤ χ.finiteConductor` its value is the local component of `χ_u` at any uniformizer of `K_v`.

For a character factoring through a ray class group at a modulus `𝔪`, the ray-class ideal weight
at `𝔪` (`HeckeCharacter.toUnitaryIdealWeightAt`) is obtained from `χ.unitaryIdealWeight` by
restricting away from the primes of `𝔪`; when the ray class character is primitive, the two weights
coincide on the nose.

## Main definitions

* `TauCeti.GlobalNumberFields.HeckeCharacter.unitaryModulus`: the modulus whose finite part is
  `χ.unitaryPart.finiteConductor` and whose infinite part is empty.
* `TauCeti.GlobalNumberFields.HeckeCharacter.unitaryIdealWeight`: the canonical unitary ideal
  weight of `χ.unitaryPart` away from `χ.finiteConductor`.

## Main results

* `TauCeti.GlobalNumberFields.HeckeCharacter.unitaryIdealWeight_apply_prime`: at a prime outside
  the finite conductor, the unitary ideal weight equals the local component of `χ.unitaryPart` on
  any uniformizer.
* `TauCeti.GlobalNumberFields.HeckeCharacter.unitaryIdealWeight_apply_of_mem_idealsPrimeTo`: on
  every integral ideal prime to `χ.unitaryModulus`, the unitary ideal weight equals the ideal
  character of `χ.unitaryPart`.
* `TauCeti.GlobalNumberFields.HeckeCharacter.toUnitaryIdealWeightAt_eq_restrictAway`:
  the weight of a finite-order character at a ray modulus `𝔪` is the restriction of
  `unitaryIdealWeight` away from `𝔪.support`.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VII, §6.
* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels and
  A. Fröhlich, eds., *Algebraic Number Theory*, §3.
-/

public section
noncomputable section

open IsDedekindDomain NumberField
open scoped NumberField

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {K : Type*} [Field K] [NumberField K]

/-! ### The canonical unitary ideal weight -/

/-- The modulus whose finite part is the finite conductor of `χ.unitaryPart` and whose infinite
part is empty. Its support is the set of finite primes dividing `χ.finiteConductor`. -/
@[expose] def unitaryModulus (χ : HeckeCharacter K) : Modulus K :=
  ⟨χ.unitaryPart.finiteConductor, χ.unitaryPart.finiteConductor_ne_bot, ∅⟩

/-- The finite part of `χ.unitaryModulus` is `χ.finiteConductor`. -/
@[simp]
theorem unitaryModulus_finitePart (χ : HeckeCharacter K) :
    χ.unitaryModulus.finitePart = χ.finiteConductor :=
  χ.finiteConductor_unitaryPart

/-- The infinite part of `χ.unitaryModulus` is empty. -/
@[simp]
theorem unitaryModulus_infinitePart (χ : HeckeCharacter K) :
    χ.unitaryModulus.infinitePart = ∅ := (rfl)

/-- Passing to the unitary part leaves `unitaryModulus` unchanged. -/
@[simp]
theorem unitaryModulus_unitaryPart (χ : HeckeCharacter K) :
    χ.unitaryPart.unitaryModulus = χ.unitaryModulus := by
  ext <;> simp

/-- The trivial Hecke character has unitary modulus `Modulus.one K`. -/
@[simp]
theorem unitaryModulus_one : (1 : HeckeCharacter K).unitaryModulus = Modulus.one K := by
  ext <;> simp

/-- A prime belongs to `χ.unitaryModulus.support` if and only if it divides
`χ.finiteConductor`. -/
theorem mem_support_unitaryModulus_iff (χ : HeckeCharacter K) (v : HeightOneSpectrum (𝓞 K)) :
    v ∈ χ.unitaryModulus.support ↔ v.asIdeal ∣ χ.finiteConductor := by
  simp [Modulus.mem_support_iff]

open scoped nonZeroDivisors in
/-- The restriction of `χ.unitaryPart.idealCharacter` to integral ideals prime to
`χ.unitaryModulus`. -/
private def unitaryOnIntegralIdeals (χ : HeckeCharacter K) :
    integralIdealsPrimeTo χ.unitaryModulus →* ℂˣ where
  toFun I := χ.unitaryPart.idealCharacter
    ⟨FractionalIdeal.mk0 K ⟨I.val, mem_nonZeroDivisors_of_ne_zero
      (Ideal.isPrimeTo_iff.mp (NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mp
        I.property)).1⟩,
      NumberFieldArithmetic.mk0_mem_idealsAway_iff_isPrimeTo.mpr
        (NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mp I.property)⟩
  map_one' := by
    refine (congrArg χ.unitaryPart.idealCharacter (Subtype.ext (Units.ext ?_))).trans
      (map_one χ.unitaryPart.idealCharacter)
    simp [FractionalIdeal.coe_mk0]
  map_mul' I J := by
    refine (congrArg χ.unitaryPart.idealCharacter (Subtype.ext (Units.ext ?_))).trans
      (map_mul χ.unitaryPart.idealCharacter _ _)
    simp [FractionalIdeal.coe_mk0]

open scoped nonZeroDivisors in
private theorem unitaryOnIntegralIdeals_apply (χ : HeckeCharacter K)
    {I : Ideal (𝓞 K)} (hI : Ideal.IsPrimeTo I χ.unitaryModulus.support)
    (hI' : FractionalIdeal.mk0 K ⟨I, mem_nonZeroDivisors_of_ne_zero (Ideal.isPrimeTo_iff.mp hI).1⟩ ∈
      idealsPrimeTo χ.unitaryModulus :=
        NumberFieldArithmetic.mk0_mem_idealsAway_iff_isPrimeTo.mpr hI) :
    χ.unitaryOnIntegralIdeals
        ⟨I, NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mpr hI⟩ =
      χ.unitaryPart.idealCharacter
        ⟨FractionalIdeal.mk0 K ⟨I, mem_nonZeroDivisors_of_ne_zero (Ideal.isPrimeTo_iff.mp hI).1⟩,
          hI'⟩ := (rfl)

/-- **The primitive unitary ideal weight of a Hecke character** `χ`: the completely multiplicative
unitary weight of `χ.unitaryPart`, extended by zero at the ideals not prime to `χ.finiteConductor`.
At every prime `v ∤ χ.finiteConductor`, its value is the local component of `χ.unitaryPart` at any
uniformizer of `K_v` (`unitaryIdealWeight_apply_prime`). -/
def unitaryIdealWeight (χ : HeckeCharacter K) : TauCeti.UnitaryIdealWeight K :=
  ⟨MultiplicativeIdealWeight.ofIntegralIdealsAway _ χ.unitaryOnIntegralIdeals, fun 𝔭 h𝔭 ↦ by
    rw [MultiplicativeIdealWeight.badPrimes_ofIntegralIdealsAway, Finset.mem_coe] at h𝔭
    have hgood : Ideal.IsPrimeTo 𝔭.asIdeal _ := Ideal.isPrimeTo_asIdeal_iff.mpr h𝔭
    rw [MultiplicativeIdealWeight.ofIntegralIdealsAway_apply_of_isPrimeTo _ hgood,
      unitaryOnIntegralIdeals_apply χ hgood]
    obtain ⟨u, hu⟩ := 𝔭.exists_unit_valued_eq_exp K (-1)
    rw [χ.unitaryPart.idealCharacter_apply_prime _ 𝔭
      (FractionalIdeal.coe_mk0 (K := K) _) u hu, finiteComponent_apply]
    exact χ.norm_unitaryPart _⟩

/-- **At a prime outside the finite conductor, the unitary ideal weight evaluates the local
component of `χ.unitaryPart` on any uniformizer.** -/
theorem unitaryIdealWeight_apply_prime (χ : HeckeCharacter K) (v : HeightOneSpectrum (𝓞 K))
    (hv : ¬ v.asIdeal ∣ χ.finiteConductor) (u : (v.adicCompletion K)ˣ)
    (hu : Valued.v (u : v.adicCompletion K) = WithZero.exp (-1)) :
    χ.unitaryIdealWeight.val v.asIdeal = χ.unitaryPart.finiteComponent v u := by
  have hv' : v ∉ χ.unitaryModulus.support := (χ.mem_support_unitaryModulus_iff v).not.mpr hv
  have hgood : Ideal.IsPrimeTo v.asIdeal χ.unitaryModulus.support :=
    Ideal.isPrimeTo_asIdeal_iff.mpr hv'
  rw [unitaryIdealWeight,
    MultiplicativeIdealWeight.ofIntegralIdealsAway_apply_of_isPrimeTo _ hgood,
    unitaryOnIntegralIdeals_apply χ hgood,
    χ.unitaryPart.idealCharacter_apply_prime _ v (FractionalIdeal.coe_mk0 (K := K) _) u hu]

open scoped nonZeroDivisors in
/-- On an integral ideal whose fractional ideal is prime to `χ.unitaryModulus`,
`χ.unitaryIdealWeight` evaluates the ideal character of `χ.unitaryPart`. -/
theorem unitaryIdealWeight_apply_of_mem_idealsPrimeTo (χ : HeckeCharacter K) {𝔟 : (Ideal (𝓞 K))⁰}
    (h𝔟 : FractionalIdeal.mk0 K 𝔟 ∈ idealsPrimeTo χ.unitaryModulus) :
    χ.unitaryIdealWeight.val 𝔟 =
      (χ.unitaryPart.idealCharacter ⟨FractionalIdeal.mk0 K 𝔟, h𝔟⟩ : ℂ) := by
  have hgood : Ideal.IsPrimeTo (𝔟 : Ideal (𝓞 K))
      (χ.unitaryModulus.support : Set (HeightOneSpectrum (𝓞 K))) :=
    NumberFieldArithmetic.mk0_mem_idealsAway_iff_isPrimeTo.mp h𝔟
  rw [unitaryIdealWeight,
    MultiplicativeIdealWeight.ofIntegralIdealsAway_apply_of_isPrimeTo _ hgood,
    unitaryOnIntegralIdeals_apply χ hgood h𝔟]

/-- **A prime is bad for `χ.unitaryIdealWeight` exactly when it divides `χ.finiteConductor`.** -/
theorem mem_badPrimes_unitaryIdealWeight_iff (χ : HeckeCharacter K)
    (v : HeightOneSpectrum (𝓞 K)) :
    v ∈ χ.unitaryIdealWeight.val.badPrimes ↔ v.asIdeal ∣ χ.finiteConductor := by
  simp [unitaryIdealWeight]

/-- The unitary ideal weight vanishes at every prime dividing `χ.finiteConductor`. -/
theorem unitaryIdealWeight_apply_of_dvd (χ : HeckeCharacter K) {v : HeightOneSpectrum (𝓞 K)}
    (hv : v.asIdeal ∣ χ.finiteConductor) :
    χ.unitaryIdealWeight.val v.asIdeal = 0 :=
  MultiplicativeIdealWeight.mem_badPrimes.mp ((χ.mem_badPrimes_unitaryIdealWeight_iff v).mpr hv)

/-- The unitary ideal weight vanishes on every ideal not prime to the prime divisors of
`χ.finiteConductor`. -/
theorem unitaryIdealWeight_apply_of_not_isPrimeTo (χ : HeckeCharacter K) {I : Ideal (𝓞 K)}
    (hI : ¬ Ideal.IsPrimeTo I {v : HeightOneSpectrum (𝓞 K) | v.asIdeal ∣ χ.finiteConductor}) :
    χ.unitaryIdealWeight.val I = 0 := by
  refine (χ.unitaryIdealWeight.val.apply_eq_zero_iff_not_isGood I).mpr fun hg ↦ hI ?_
  convert hg using 1
  ext v
  exact (χ.mem_badPrimes_unitaryIdealWeight_iff v).symm

/-- If the unitary ideal weight of `χ` is trivial, then its finite conductor is `⊤`. -/
theorem finiteConductor_eq_top_of_unitaryIdealWeight_eq_one (χ : HeckeCharacter K)
    (h : χ.unitaryIdealWeight = 1) : χ.finiteConductor = ⊤ := by
  by_contra hne
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
  let v : HeightOneSpectrum (𝓞 K) :=
    ⟨m, hm.isPrime, ne_bot_of_le_ne_bot χ.finiteConductor_ne_bot hle⟩
  have h0 := χ.unitaryIdealWeight_apply_of_dvd (v := v) (Ideal.dvd_iff_le.mpr hle)
  rw [h] at h0
  simp [v.ne_bot] at h0

/-- If `χ` has trivial finite conductor, then its unitary modulus is `Modulus.one K`. -/
theorem unitaryModulus_eq_one_of_finiteConductor_eq_top (χ : HeckeCharacter K)
    (h : χ.finiteConductor = ⊤) : χ.unitaryModulus = Modulus.one K := by
  ext <;> simp [h]

/-- If `χ` has trivial finite conductor, then every invertible fractional ideal is prime to
`χ.unitaryModulus`. -/
theorem idealsPrimeTo_unitaryModulus_eq_top_of_finiteConductor_eq_top (χ : HeckeCharacter K)
    (h : χ.finiteConductor = ⊤) : idealsPrimeTo χ.unitaryModulus = ⊤ := by
  ext I
  simp [χ.unitaryModulus_eq_one_of_finiteConductor_eq_top h]

/-- The trivial Hecke character has the trivial unitary ideal weight. -/
@[simp]
theorem unitaryIdealWeight_one : (1 : HeckeCharacter K).unitaryIdealWeight = 1 := by
  refine Subtype.ext (MultiplicativeIdealWeight.ext_heightOneSpectrum fun v ↦ ?_)
  have hv : ¬ v.asIdeal ∣ (1 : HeckeCharacter K).finiteConductor := by
    rw [finiteConductor_one]
    exact fun h ↦ v.isPrime.ne_top (top_le_iff.mp (Ideal.dvd_iff_le.mp h))
  obtain ⟨u, hu⟩ := v.exists_unit_valued_eq_exp K (-1)
  rw [unitaryIdealWeight_apply_prime 1 v hv u hu]
  simp [MultiplicativeIdealWeight.one_apply, v.ne_bot]

/-- Passing to the unitary part leaves `unitaryIdealWeight` unchanged. -/
@[simp]
theorem unitaryIdealWeight_unitaryPart (χ : HeckeCharacter K) :
    χ.unitaryPart.unitaryIdealWeight = χ.unitaryIdealWeight := by
  refine Subtype.ext (MultiplicativeIdealWeight.ext_heightOneSpectrum fun v ↦ ?_)
  by_cases hv : v.asIdeal ∣ χ.finiteConductor
  · rw [unitaryIdealWeight_apply_of_dvd _ (by rwa [finiteConductor_unitaryPart]),
      unitaryIdealWeight_apply_of_dvd _ hv]
  · obtain ⟨u, hu⟩ := v.exists_unit_valued_eq_exp K (-1)
    rw [unitaryIdealWeight_apply_prime _ v (by rwa [finiteConductor_unitaryPart]) u hu,
      unitaryIdealWeight_apply_prime _ v hv u hu, unitaryPart_unitaryPart]

/-- Every real norm-power Hecke character `‖·‖ ^ σ` has unitary ideal weight `1`, as its unitary
part is `1`. -/
@[simp]
theorem unitaryIdealWeight_normPow_ofReal (σ : ℝ) :
    (normPow K σ).unitaryIdealWeight = 1 := by
  rw [← unitaryIdealWeight_unitaryPart, unitaryPart_normPow_ofReal, unitaryIdealWeight_one]

/-- Inverting a Hecke character conjugates its unitary ideal weight. -/
@[simp]
theorem unitaryIdealWeight_inv (χ : HeckeCharacter K) :
    χ⁻¹.unitaryIdealWeight = χ.unitaryIdealWeight.conj := by
  refine Subtype.ext (MultiplicativeIdealWeight.ext_heightOneSpectrum fun v ↦ ?_)
  by_cases hv : v.asIdeal ∣ χ.finiteConductor
  · rw [UnitaryIdealWeight.val_conj, MultiplicativeIdealWeight.conj_apply,
      unitaryIdealWeight_apply_of_dvd χ⁻¹ (by rwa [finiteConductor_inv]),
      unitaryIdealWeight_apply_of_dvd χ hv, map_zero]
  · obtain ⟨u, hu⟩ := v.exists_unit_valued_eq_exp K (-1)
    rw [unitaryIdealWeight_apply_prime χ⁻¹ v (by rwa [finiteConductor_inv]) u hu,
      UnitaryIdealWeight.val_conj, MultiplicativeIdealWeight.conj_apply,
      unitaryIdealWeight_apply_prime χ v hv u hu, unitaryPart_inv, finiteComponent_inv_apply,
      finiteComponent_apply, Units.val_inv_eq_inv_val]
    exact Complex.inv_eq_conj (χ.norm_unitaryPart (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v u))

/-! ### Comparison with ray-class ideal weights -/

/-- **For a ray class character `η` of `𝔪`, its ray-class ideal weight is the restriction away from
`𝔪.support` of `(ofRayClassCharacter 𝔪 η).unitaryIdealWeight`.** -/
theorem _root_.TauCeti.GlobalNumberFields.RayClassCharacter.toUnitaryIdealWeight_eq_restrictAway
    {𝔪 : Modulus K} (η : RayClassCharacter 𝔪) :
    η.toUnitaryIdealWeight =
      (ofRayClassCharacter 𝔪 η).unitaryIdealWeight.restrictAway
        𝔪.support 𝔪.support.finite_toSet := by
  classical
  refine Subtype.ext (MultiplicativeIdealWeight.ext_heightOneSpectrum fun v ↦ ?_)
  by_cases hv : v ∈ 𝔪.support
  · have hbad : ¬ Ideal.IsPrimeTo v.asIdeal 𝔪.support :=
      fun hg ↦ (Ideal.isPrimeTo_asIdeal_iff.mp hg) (by simpa using hv)
    rw [RayClassCharacter.val_toUnitaryIdealWeight,
      RayClassCharacter.toMultiplicativeIdealWeight_apply_of_not_isPrimeTo η hbad,
      UnitaryIdealWeight.val_restrictAway, MultiplicativeIdealWeight.restrictAway_apply]
    simp [hbad]
  · have hgood : Ideal.IsPrimeTo v.asIdeal 𝔪.support := Ideal.isPrimeTo_asIdeal_iff.mpr hv
    have hndvd : ¬ v.asIdeal ∣ (ofRayClassCharacter 𝔪 η).finiteConductor := by
      intro hdvd
      have hexp := ((ofRayClassCharacter 𝔪 η).dvd_finiteConductor_iff v).mp hdvd
      have hle := conductorExponent_le_exponent_of_mem_range ⟨η, rfl⟩ v
      have h0 : 𝔪.exponent v = 0 := by
        rw [← not_ne_iff]
        exact fun hne ↦ hv ((𝔪.mem_support_iff_exponent_ne_zero v).mpr hne)
      exact hexp (Nat.eq_zero_of_le_zero (hle.trans_eq h0))
    have : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
    obtain ⟨u, hu⟩ := v.exists_unit_valued_eq_exp K (-1)
    rw [UnitaryIdealWeight.val_restrictAway, MultiplicativeIdealWeight.restrictAway_apply,
      ite_eq_left_iff.mpr fun h ↦ (h hgood).elim,
      unitaryIdealWeight_apply_prime _ v hndvd u hu,
      (unitaryPart_eq_self_iff _).mpr (shift_ofRayClassCharacter η),
      finiteComponent_ofRayClassCharacter_of_isUniformizer η hv
        (v.isUniformizer_iff_valued_eq_exp_neg_one.mpr hu)]
    simp [hgood]

/-- **For a Hecke character factoring through `RayClassGroup 𝔪`, its weight at `𝔪` is the
restriction of `χ.unitaryIdealWeight` away from `𝔪.support`.** -/
theorem toUnitaryIdealWeightAt_eq_restrictAway {𝔪 : Modulus K}
    (χ : HeckeCharacter K) (hχ : χ ∈ (ofRayClassCharacter 𝔪).range) :
    χ.toUnitaryIdealWeightAt 𝔪 hχ =
      χ.unitaryIdealWeight.restrictAway 𝔪.support 𝔪.support.finite_toSet := by
  have h := RayClassCharacter.toUnitaryIdealWeight_eq_restrictAway (χ.rayClassCharacterAt 𝔪 hχ)
  rw [ofRayClassCharacter_rayClassCharacterAt] at h
  exact Subtype.ext ((val_toUnitaryIdealWeightAt χ 𝔪 hχ).trans
    ((RayClassCharacter.val_toUnitaryIdealWeight _).symm.trans (congrArg Subtype.val h)))

/-- **For a primitive ray class character `η`, `(ofRayClassCharacter 𝔪 η).unitaryIdealWeight`
agrees with `η.toUnitaryIdealWeight` on the nose.** -/
@[simp]
theorem unitaryIdealWeight_ofRayClassCharacter_of_isPrimitive {𝔪 : Modulus K}
    {η : RayClassCharacter 𝔪} (hη : η.IsPrimitive) :
    (ofRayClassCharacter 𝔪 η).unitaryIdealWeight = η.toUnitaryIdealWeight := by
  classical
  rw [RayClassCharacter.toUnitaryIdealWeight_eq_restrictAway]
  refine Subtype.ext (MultiplicativeIdealWeight.ext_heightOneSpectrum fun v ↦ ?_)
  rw [UnitaryIdealWeight.val_restrictAway, MultiplicativeIdealWeight.restrictAway_apply]
  by_cases hv : Ideal.IsPrimeTo v.asIdeal 𝔪.support
  · simp [hv]
  · simp only [hv, ite_false]
    have hmem : v ∈ 𝔪.support := by
      by_contra hnot
      exact hv (Ideal.isPrimeTo_asIdeal_iff.mpr hnot)
    have hcond : 𝔪.finitePart = (ofRayClassCharacter 𝔪 η).finiteConductor := by
      have hm : η.conductor = 𝔪 := (RayClassCharacter.isPrimitive_iff_conductor_eq η).mp hη
      calc 𝔪.finitePart
        _ = η.conductor.finitePart := congrArg Modulus.finitePart hm.symm
        _ = ((ofRayClassCharacter 𝔪 η).conductor
              (isFiniteOrder_ofRayClassCharacter η)).finitePart :=
            congrArg Modulus.finitePart
              (conductor_ofRayClassCharacter η (isFiniteOrder_ofRayClassCharacter η)).symm
        _ = (ofRayClassCharacter 𝔪 η).finiteConductor := finitePart_conductor _
    exact unitaryIdealWeight_apply_of_dvd _ (hcond ▸ (𝔪.mem_support_iff v).mp hmem)

end TauCeti.GlobalNumberFields.HeckeCharacter
