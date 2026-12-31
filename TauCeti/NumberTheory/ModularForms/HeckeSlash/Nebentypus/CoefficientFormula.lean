/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Composite
import TauCeti.NumberTheory.Divisors

/-!
# Fourier coefficients of composite Hecke operators

For every nonzero index `n`, each Fourier coefficient of the action of the composite Hecke-ring
element `T_n` on `M_k(N, χ)` has the classical divisor-sum formula

`a_m(T_n F) = ∑ d ∣ gcd(m,n), χ(d) d^{k−1} a_{mn/d²}(F)`.

The character is written through `MulChar.ofUnitHom`, Mathlib's zero-extension of a unit
homomorphism to a Dirichlet character. A divisor sharing a factor with the level contributes
nothing: its scalar generator `S_d` vanishes (`heckeTScalarGamma0_of_not_coprime`) and so does
`χ(d)`. The sum therefore runs over *all* divisors of `gcd(m, n)`, and no hypothesis relates `n`
to the level.

The constant term is included: `gcd(0, n) = n`, so the formula says
`a_0(T_n F) = (∑ d ∣ n, χ(d) d^{k−1}) a_0(F)`. The positive coefficients come from the product
`T_m T_n` in the Hecke ring, and the constant term from the recurrence at prime powers and
multiplicativity in `n`.

## Main results

* `HeckeRing.GL2.qExpansion_coeff_heckeRingHomCharSpace_heckeTCompositeGamma0`: the divisor-sum
  formula on `M_k(N, χ)`.
* `HeckeRing.GL2.qExpansion_coeff_heckeRingHomCuspCharSpace_heckeTCompositeGamma0`: its
  cusp-form specialization.

## Provenance

The statement is the coefficient formula `fourierCoeff_heckeT_n_period_one` from the AINTLIB
`LeanModularForms` project (Chris Birkbeck, Apache-2.0,
<https://github.com/CBirkbeck/AINTLIB> at commit
`2baa76f742bdb4fb8ee323fabba41203bd390e08`), file
`LeanModularForms/HeckeRIngs/GL2/FourierHecke.lean`.

## References

* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005],
  Proposition 5.3.1.
* [T. Miyake, *Modular forms*][miyake1989], §4.5.
-/

public section

open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup TauCeti

open scoped MatrixGroups

namespace HeckeRing.GL2

variable {N : ℕ} [NeZero N] {k : ℤ} {χ : (ZMod N)ˣ →* ℂˣ}

/-- The first Fourier coefficient of `S_c T_r F`: the scalar generator contributes
`χ(c) c^{k−2}`, and the first coefficient of `T_r F` is `a_r(F)`. When `c` shares a factor with
the level both sides vanish, `S_c` being zero and `χ` its zero extension. -/
private theorem qExpansion_coeff_one_heckeRingHomCharSpace_heckeTScalarGamma0_mul {c r : ℕ}
    (hc : 0 < c) (hr : r ≠ 0) (F : modFormCharSpace k χ) :
    (qExpansion 1 (heckeRingHomCharSpace k χ
        (heckeTScalarGamma0 N c * heckeTCompositeGamma0 N r) F :
        ModularForm ((Gamma1 N).map (mapGL ℝ)) k)).coeff 1 =
      (MulChar.ofUnitHom χ : DirichletCharacter ℂ N) c * (c : ℂ) ^ (k - 2) *
        (qExpansion 1 (F : ModularForm ((Gamma1 N).map (mapGL ℝ)) k)).coeff r := by
  by_cases hcN : Nat.Coprime c N
  · rw [map_mul, mul_apply_eq_comp, heckeRingHomCharSpace_heckeTScalarGamma0 k χ c hc hcN,
      LinearMap.smul_apply, one_apply_eq_self, Submodule.coe_smul, FunLike.coe_smul,
      ModularForm.qExpansion_smul one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map _),
      PowerSeries.coeff_smul, qExpansion_coeff_one_heckeRingHomCharSpace_heckeTCompositeGamma0 hr,
      smul_eq_mul, ← ZMod.coe_unitOfCoprime c hcN, MulChar.ofUnitHom_coe]
  · have hunit : ¬ IsUnit (c : ZMod N) := fun h ↦ hcN ((ZMod.isUnit_iff_coprime c N).mp h)
    rw [heckeTScalarGamma0_of_not_coprime N hcN, zero_mul, map_zero, LinearMap.zero_apply,
      ZeroMemClass.coe_zero, ← TauCeti.ModularForm.qExpansionLinearMap_apply one_pos
        (TauCeti.one_mem_strictPeriods_Gamma1_map _), map_zero, map_zero,
      MulChar.map_nonunit _ hunit, zero_mul, zero_mul]

/-- The divisor-sum formula at positive indices. -/
private theorem qExpansion_coeff_heckeRingHomCharSpace_heckeTCompositeGamma0_of_ne_zero {n : ℕ}
    (hn : n ≠ 0) (F : modFormCharSpace k χ) {m : ℕ} (hm : m ≠ 0) :
    (qExpansion 1 (heckeRingHomCharSpace k χ (heckeTCompositeGamma0 N n) F :
        ModularForm ((Gamma1 N).map (mapGL ℝ)) k)).coeff m =
      ∑ d ∈ (Nat.gcd m n).divisors,
        (MulChar.ofUnitHom χ : DirichletCharacter ℂ N) d * (d : ℂ) ^ (k - 1) *
          (qExpansion 1 (F : ModularForm ((Gamma1 N).map (mapGL ℝ)) k)).coeff
            (m * n / d ^ 2) := by
  rw [← qExpansion_coeff_one_heckeRingHomCharSpace_heckeTCompositeGamma0 hm,
    ← mul_apply_eq_comp, ← map_mul, heckeTCompositeGamma0_mul_eq_sum_divisors_gcd N hm hn,
    ← TauCeti.ModularForm.qExpansionLinearMap_apply one_pos
      (TauCeti.one_mem_strictPeriods_Gamma1_map _)]
  simp only [map_sum, LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum,
    natCast_zsmul, map_nsmul]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_dvd : d ∣ Nat.gcd m n := Nat.dvd_of_mem_divisors hd
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have hr : m * n / d ^ 2 ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (by positivity)
    (pow_two d ▸ Nat.mul_dvd_mul (Nat.dvd_gcd_iff.mp hd_dvd).1 (Nat.dvd_gcd_iff.mp hd_dvd).2))
    (by positivity)).ne'
  have hk : k - 1 = k - 2 + 1 := by ring
  simp only [Submodule.coe_smul_of_tower, map_nsmul, TauCeti.ModularForm.qExpansionLinearMap_apply,
    qExpansion_coeff_one_heckeRingHomCharSpace_heckeTScalarGamma0_mul hd_pos hr]
  rw [hk, zpow_add_one₀ (Nat.cast_ne_zero.mpr hd_pos.ne'), nsmul_eq_mul]
  ring

/-- The constant term of `T_p F` at a prime `p`. -/
private theorem qExpansion_coeff_zero_heckeRingHomCharSpace_heckeTGeneratorGamma0 {p : ℕ}
    (hp : p.Prime) (F : modFormCharSpace k χ) :
    (qExpansion 1 (heckeRingHomCharSpace k χ (heckeTGeneratorGamma0 N p) F :
        ModularForm ((Gamma1 N).map (mapGL ℝ)) k)).coeff 0 =
      (1 + (MulChar.ofUnitHom χ : DirichletCharacter ℂ N) p * (p : ℂ) ^ (k - 1)) *
        (qExpansion 1 (F : ModularForm ((Gamma1 N).map (mapGL ℝ)) k)).coeff 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  by_cases hpN : p.Coprime N
  · rw [coe_heckeRingHomCharSpace_heckeTGeneratorGamma0 k χ hp F, heckeTNat_def,
      qExpansion_coeff_heckeSlashGamma1ModularFormEnd_diagCosetGamma1_of_mem_modFormCharSpace k hp
        hpN χ F.property, ite_eq_left (dvd_zero p), ← ZMod.coe_unitOfCoprime p hpN,
      MulChar.ofUnitHom_coe, mul_zero, Nat.zero_div]
    ring
  · have hdvd : p ∣ N := by_contra fun h ↦ hpN (hp.coprime_iff_not_dvd.mpr h)
    have h := qExpansion_coeff_heckeRingHomCharSpace_heckeTGeneratorRecGamma0_of_dvd_level hp hdvd
      F 0 1
    rw [heckeTGeneratorRecGamma0_one, mul_zero] at h
    rw [h, MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime p N).mp hpN), zero_mul, add_zero,
      one_mul]

/-- The constant term of `T_{p^r} F` at a prime `p`. -/
private theorem qExpansion_coeff_zero_heckeRingHomCharSpace_heckeTGeneratorRecGamma0 {p : ℕ}
    (hp : p.Prime) (F : modFormCharSpace k χ) (r : ℕ) :
    (qExpansion 1 (heckeRingHomCharSpace k χ (heckeTGeneratorRecGamma0 N p r) F :
        ModularForm ((Gamma1 N).map (mapGL ℝ)) k)).coeff 0 =
      (∑ i ∈ Finset.range (r + 1),
        ((MulChar.ofUnitHom χ : DirichletCharacter ℂ N) p * (p : ℂ) ^ (k - 1)) ^ i) *
        (qExpansion 1 (F : ModularForm ((Gamma1 N).map (mapGL ℝ)) k)).coeff 0 := by
  by_cases hpN : p.Coprime N
  · induction r using Nat.twoStepInduction with
    | zero => simp
    | one =>
      rw [heckeTGeneratorRecGamma0_one,
        qExpansion_coeff_zero_heckeRingHomCharSpace_heckeTGeneratorGamma0 hp]
      simp [Finset.sum_range_succ]
    | more r h0 h1 =>
      rw [heckeRingHomCharSpace_heckeTGeneratorRecGamma0_succ_succ_apply k χ hpN,
        ← TauCeti.ModularForm.qExpansionLinearMap_apply one_pos
          (TauCeti.one_mem_strictPeriods_Gamma1_map _), Submodule.coe_sub, Submodule.coe_smul,
        map_sub, map_smul]
      simp only [map_sub, map_smul, TauCeti.ModularForm.qExpansionLinearMap_apply]
      rw [qExpansion_coeff_zero_heckeRingHomCharSpace_heckeTGeneratorGamma0 hp, h0, h1,
        ← MulChar.ofUnitHom_coe, ZMod.coe_unitOfCoprime]
      simp only [Finset.sum_range_succ, smul_eq_mul]
      ring
  · have hdvd : p ∣ N := by_contra fun h ↦ hpN (hp.coprime_iff_not_dvd.mpr h)
    rw [qExpansion_coeff_heckeRingHomCharSpace_heckeTGeneratorRecGamma0_of_dvd_level hp hdvd,
      mul_zero, MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime p N).mp hpN)]
    simp [Finset.sum_range_succ']

/-- The constant term of `T_n F`. -/
private theorem qExpansion_coeff_zero_heckeRingHomCharSpace_heckeTCompositeGamma0 {n : ℕ}
    (hn : n ≠ 0) (F : modFormCharSpace k χ) :
    (qExpansion 1 (heckeRingHomCharSpace k χ (heckeTCompositeGamma0 N n) F :
        ModularForm ((Gamma1 N).map (mapGL ℝ)) k)).coeff 0 =
      (∑ d ∈ n.divisors, (MulChar.ofUnitHom χ : DirichletCharacter ℂ N) d * (d : ℂ) ^ (k - 1)) *
        (qExpansion 1 (F : ModularForm ((Gamma1 N).map (mapGL ℝ)) k)).coeff 0 := by
  induction n using Nat.recOnPosPrimePosCoprime generalizing F with
  | zero => exact absurd rfl hn
  | one => simp
  | prime_pow p r hp _ =>
    rw [heckeTCompositeGamma0_prime_pow N hp,
      qExpansion_coeff_zero_heckeRingHomCharSpace_heckeTGeneratorRecGamma0 hp,
      Nat.sum_divisors_prime_pow hp]
    simp only [Nat.cast_pow, map_pow, mul_pow]
    simp only [← zpow_natCast, ← zpow_mul, mul_comm (k - 1)]
  | coprime a b ha hb hab iha ihb =>
    rw [heckeTCompositeGamma0_mul_of_coprime N hab, map_mul, mul_apply_eq_comp,
      iha (by omega), ihb (by omega), ← mul_assoc]
    simp only [hab.sum_divisors_mul_eq_sum_sum, Finset.sum_mul_sum, Nat.cast_mul, map_mul,
      mul_zpow, mul_mul_mul_comm]

/-- **The divisor-sum formula for the composite Hecke action on `M_k(N, χ)`.** If `n` is
nonzero, then for every `m`

`a_m(T_n F) = ∑ d ∣ gcd(m,n), χ(d) d^{k−1} a_{mn/d²}(F)`.

Here `χ(d)` is Mathlib's zero-extension `MulChar.ofUnitHom χ`, which vanishes at a divisor
sharing a factor with `N`; such divisors contribute nothing to the sum. -/
theorem qExpansion_coeff_heckeRingHomCharSpace_heckeTCompositeGamma0 {n : ℕ}
    (hn : n ≠ 0) (F : modFormCharSpace k χ) (m : ℕ) :
    (qExpansion 1 (heckeRingHomCharSpace k χ (heckeTCompositeGamma0 N n) F :
        ModularForm ((Gamma1 N).map (mapGL ℝ)) k)).coeff m =
      ∑ d ∈ (Nat.gcd m n).divisors,
        (MulChar.ofUnitHom χ : DirichletCharacter ℂ N) d * (d : ℂ) ^ (k - 1) *
          (qExpansion 1 (F : ModularForm ((Gamma1 N).map (mapGL ℝ)) k)).coeff
            (m * n / d ^ 2) := by
  obtain rfl | hm := eq_or_ne m 0
  · simp only [qExpansion_coeff_zero_heckeRingHomCharSpace_heckeTCompositeGamma0 hn,
      Finset.sum_mul, Nat.gcd_zero_left, zero_mul, Nat.zero_div]
  · exact qExpansion_coeff_heckeRingHomCharSpace_heckeTCompositeGamma0_of_ne_zero hn F hm

/-- **The divisor-sum formula on `S_k(N, χ)`.** This is the modular-form formula transported
along the inclusion `cuspToModFormCharSpace`. -/
theorem qExpansion_coeff_heckeRingHomCuspCharSpace_heckeTCompositeGamma0 {n : ℕ}
    (hn : n ≠ 0) (F : cuspFormCharSpace k χ) (m : ℕ) :
    (qExpansion 1 (heckeRingHomCuspCharSpace k χ (heckeTCompositeGamma0 N n) F :
        CuspForm ((Gamma1 N).map (mapGL ℝ)) k)).coeff m =
      ∑ d ∈ (Nat.gcd m n).divisors,
        (MulChar.ofUnitHom χ : DirichletCharacter ℂ N) d * (d : ℂ) ^ (k - 1) *
          (qExpansion 1 (F : CuspForm ((Gamma1 N).map (mapGL ℝ)) k)).coeff
            (m * n / d ^ 2) := by
  have h := qExpansion_coeff_heckeRingHomCharSpace_heckeTCompositeGamma0 hn
    (cuspToModFormCharSpace k χ F) m
  rw [heckeRingHomCharSpace_apply,
    ← cuspToModFormCharSpace_twistedHeckeSlashCuspFormCharLinearMap,
    ← heckeRingHomCuspCharSpace_apply] at h
  simpa only [coe_cuspToModFormCharSpace, ModularFormClass.coe_modularForm] using h

end HeckeRing.GL2
