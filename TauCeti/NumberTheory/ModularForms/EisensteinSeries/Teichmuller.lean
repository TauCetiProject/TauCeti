/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Bernoulli
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.DirichletCharacter.Conductor
import TauCeti.NumberTheory.DirichletCharacter.Even
import TauCeti.NumberTheory.DirichletCharacter.GeneralizedBernoulli.Congruence
import TauCeti.NumberTheory.ModularForms.Cusps.Basic

/-!
# An Eisenstein series of Teichmüller character congruent to `1`

Let `ℓ` be an odd prime, `red : integralClosure ℤ ℂ → F` a ring homomorphism from the algebraic
integers to a ring of characteristic `ℓ`, and `ω` a Dirichlet character modulo `ℓ` with values in
the algebraic integers lifting reduction modulo `ℓ`, `red (ω a) = a`: when `ker red` is a prime
above `ℓ`, a Teichmüller character for it. For a weight `i ≥ 3` with `ω ^ i ≠ 1`, the normalized
Eisenstein series

`E_i^{1, ω⁻ⁱ} = -B_{i, ω⁻ⁱ} / (2i) + ∑_{n ≥ 1} (∑_{d ∣ n} ω⁻ⁱ(d) dⁱ⁻¹) qⁿ`

of weight `i`, level `Γ₁(ℓ)` and nebentypus `ω⁻ⁱ` has algebraic-integer positive coefficients,
while its constant term `L(1 - i, ω⁻ⁱ) / 2` is not integral at `ker red`, because
`ℓ B_{i, ω⁻ⁱ} ≡ -1` modulo `ker red`
(`DirichletCharacter.exists_algebraMap_eq_natCast_mul_generalizedBernoulli_inv_pow_and_map_eq_neg_one`).
Scaling by `2 i ℓ D` for a suitable natural number `D ≡ 1` modulo `ℓ` therefore makes every
coefficient an algebraic integer, with constant term reducing to `1` and every positive
coefficient reducing to `0`: the scaled series is congruent to `1`.

In Ribet's removal of the coefficient-prime part of the nebentypus, a form of nebentypus `ε ωⁱ` is
multiplied by this series, which removes the factor `ωⁱ` from the nebentypus and raises the weight
by `i` without changing the reduction of the `q`-expansion (`ModularForm.qExpansion_mul`).

## Main results

* `exists_map_eq_qExpansion_natCast_smul_normalizedCharEisensteinSeriesMF_and_map_eq_one`:
  an integral multiple of `E_i^{1, ω⁻ⁱ}` whose `q`-expansion is integral and reduces to `1`.

## References

* K. A. Ribet, *Report on mod `ℓ` representations of `Gal(Qbar/Q)`*, Motives (Seattle, 1991),
  Proc. Sympos. Pure Math. 55, Part 2 (1994), proof of Theorem 2.1, Step 2.
* [F. Diamond and J. Shurman, *A First Course in Modular Forms*][diamondshurman2005],
  Theorem 4.5.1.
-/

public section

open ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane

namespace TauCeti.EisensteinSeries

variable {ℓ : ℕ} [Fact ℓ.Prime] {F : Type*} [CommRing F] [CharP F ℓ]

/-- The parity condition of the Eisenstein series `E_i^{1, ω⁻ⁱ}`: for `ω` lifting reduction modulo
the odd prime `ℓ`, the character `ω⁻ⁱ` has the parity of `i`. -/
private theorem one_apply_neg_one_mul_ringHomComp_inv_pow_apply_neg_one (hℓ : ℓ ≠ 2)
    {ω : DirichletCharacter (integralClosure ℤ ℂ) ℓ} (red : integralClosure ℤ ℂ →+* F)
    (hω : ∀ a : ZMod ℓ, red (ω a) = a.val) {i : ℕ} (hi0 : i ≠ 0) :
    (1 : DirichletCharacter ℂ 1) (-1) *
        ((ω ^ i)⁻¹).ringHomComp (algebraMap (integralClosure ℤ ℂ) ℂ) (-1) = (-1) ^ (i : ℤ) := by
  rw [MulChar.one_apply (isUnit_of_subsingleton _), one_mul, MulChar.ringHomComp_apply,
    MulChar.inv_apply', inv_neg, inv_one, MulChar.pow_apply' _ hi0,
    DirichletCharacter.odd_of_forall_map_apply_eq_val hℓ red hω, zpow_natCast, map_pow, map_neg,
    map_one]

open _root_.DirichletCharacter in
/-- **An Eisenstein series of character `ω⁻ⁱ` congruent to `1`.** Let `ℓ` be a prime and `ω` a
character modulo `ℓ` with algebraic-integer values lifting reduction modulo `ℓ` along
`red : integralClosure ℤ ℂ → F`, with `F` of characteristic `ℓ`. For a weight `i ≥ 3` with
`ω ^ i ≠ 1` (which forces `ℓ` to be odd), some natural multiple of the normalized Eisenstein
series `E_i^{1, ω⁻ⁱ}` of level `Γ₁(ℓ)` has a `q`-expansion with algebraic-integer coefficients
reducing to `1` under `red`. -/
theorem exists_map_eq_qExpansion_natCast_smul_normalizedCharEisensteinSeriesMF_and_map_eq_one
    {ω : DirichletCharacter (integralClosure ℤ ℂ) ℓ} (red : integralClosure ℤ ℂ →+* F)
    (hω : ∀ a : ZMod ℓ, red (ω a) = a.val) {i : ℕ} (hi : 3 ≤ (i : ℤ)) (hωi : ω ^ i ≠ 1) :
    ∃ m : ℕ, ∃ U : PowerSeries (integralClosure ℤ ℂ),
      U.map (algebraMap (integralClosure ℤ ℂ) ℂ) =
          qExpansion 1 ((m : ℂ) • normalizedCharEisensteinSeriesMF (N := ℓ) 1
            (((ω ^ i)⁻¹).ringHomComp (algebraMap (integralClosure ℤ ℂ) ℂ)) hi
              (one_mul ℓ).dvd : ModularForm ((Gamma1 ℓ).map (mapGL ℝ)) i) ∧
        U.map red = 1 := by
  -- every character modulo `2` is trivial
  have hℓ : ℓ ≠ 2 := by
    have := DirichletCharacter.three_le_level_of_ne_one hωi
    omega
  obtain ⟨D, -, b, hb, hbred⟩ :=
    exists_algebraMap_eq_natCast_mul_generalizedBernoulli_inv_pow_and_map_eq_neg_one (R := ℂ) hℓ
      red hω i
  set φ : DirichletCharacter ℂ ℓ :=
    ((ω ^ i)⁻¹).ringHomComp (algebraMap (integralClosure ℤ ℂ) ℂ) with hφ
  have hi0 : i ≠ 0 := by omega
  have hinj : Function.Injective (algebraMap (integralClosure ℤ ℂ) ℂ) :=
    FaithfulSMul.algebraMap_injective _ _
  -- `φ = ω⁻ⁱ` has the parity of `i`, and is primitive since it is nontrivial of prime modulus
  have hpar : (1 : DirichletCharacter ℂ 1) (-1) * φ (-1) = (-1) ^ (i : ℤ) :=
    one_apply_neg_one_mul_ringHomComp_inv_pow_apply_neg_one hℓ red hω hi0
  have hprim : φ.IsPrimitive := DirichletCharacter.isPrimitive_of_ne_one_of_prime Fact.out
    ((MulChar.ringHomComp_ne_one_iff hinj).mpr (inv_ne_one.mpr hωi))
  have hcoeff (n : ℕ) : ∃ z : integralClosure ℤ ℂ,
      algebraMap (integralClosure ℤ ℂ) ℂ z = ((2 * i * ℓ * D : ℕ) : ℂ) *
          (qExpansion 1
            (normalizedCharEisensteinSeriesMF (N := ℓ) 1 φ hi (one_mul ℓ).dvd)).coeff n ∧
        red z = if n = 0 then 1 else 0 := by
    rcases eq_or_ne n 0 with rfl | hn
    · -- the constant term `-B_{i, φ} / (2i)`, scaled by `2 i ℓ D`, is `-(D ℓ B_{i, φ})`
      rw [qExpansion_normalizedCharEisensteinSeriesMF_coeff_zero _ _ hi _ hpar hprim]
      simp only [↓reduceIte]
      refine ⟨-b, ?_, by rw [map_neg, hbred, neg_neg]⟩
      have hi' : (i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hi0
      rw [map_neg, hb]
      push_cast
      field_simp
    · -- the positive coefficients are twisted divisor sums of algebraic integers, times `ℓ`
      rw [qExpansion_normalizedCharEisensteinSeriesMF_coeff _ _ hi _ hpar hprim hn,
        DirichletCharacter.twistedDivisorSum_apply]
      simp only [hn, ↓reduceIte]
      refine ⟨(2 * i * ℓ * D : ℕ) *
        ∑ d ∈ n.divisors, (ω ^ i)⁻¹ d * (d : integralClosure ℤ ℂ) ^ (i - 1), ?_, by simp⟩
      rw [map_mul, map_natCast, map_sum]
      refine congrArg _ (Finset.sum_congr rfl fun d _ ↦ ?_)
      rw [MulChar.one_apply (isUnit_of_subsingleton _), one_mul, map_mul (algebraMap _ ℂ),
        map_pow (algebraMap _ ℂ), map_natCast (algebraMap _ ℂ), hφ, MulChar.ringHomComp_apply]
  choose z hz hred using hcoeff
  refine ⟨2 * i * ℓ * D, PowerSeries.mk z, ?_, ?_⟩ <;> ext n
  · rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, hz, FunLike.coe_smul,
      ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_Gamma1_map ℓ),
      PowerSeries.coeff_smul, smul_eq_mul]
  · rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, hred, PowerSeries.coeff_one]

end TauCeti.EisensteinSeries
