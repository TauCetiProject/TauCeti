/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.RingHoms
public import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion

import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# The Deligne Eisenstein congruence on `q`-expansions

For positive even weight `k` divisible by `p - 1`, the von Staudt–Clausen theorem gives
valuation `-1` for `B_k`. The Eisenstein multiplier `-2k/B_k` therefore has valuation
`v_p(2k) + 1`. The integral `q`-expansion of the Eisenstein series reduces to `1`.

## Main results

* `TauCeti.ModularForm.padicValRat_eisensteinMultiplier_of_dvd`: the exact valuation
  for positive even weights divisible by `p - 1`.
* `TauCeti.ModularForm.padicValRat_eisensteinMultiplier_eq_one`: the odd-prime weight
  `p - 1` case.
* `TauCeti.ModularForm.norm_eisensteinMultiplier_lt_one_of_dvd`: the multiplier has `p`-adic norm
  less than one at every weight divisible by `p - 1`.
* `TauCeti.ModularForm.map_eisensteinQExpansionPadic`: the rational and integral series
  agree over `ℚ_[p]`.
* `TauCeti.ModularForm.map_toZMod_eisensteinQExpansionPadic`: the integral series
  reduces to `1` when the multiplier has norm less than one.
* `TauCeti.ModularForm.exists_natCast_eq_one_and_map_intCast_eq_qExpansion_nsmul_E`: for even
  `k ≥ 3` whose multiplier has `p`-adic norm less than one, some multiple `D • E_k` with `D ≡ 1`
  modulo `p` has an integral `q`-expansion congruent to `1` modulo `p`.
* `ModularForm.qExpansion_mul_restrict_E_and_map_toZMod`: let `f` be a modular form on a
  subgroup `Γ` of the image of `SL(2, ℝ)`, with `Γ.HasDetPlusMinusOne`, `cuspFunction 1 f`
  analytic at zero, and compatible rational and integral expansions `S` and `T`. For even
  `k ≥ 3` with multiplier of `p`-adic norm less than one, multiplying `f` by the restricted
  level-one Eisenstein series gives expansions `S * eisensteinQExpansionRat k` and
  `T * eisensteinQExpansionPadic k _`.
  The new integral expansion has the same reduction modulo `p` as `T`.

## References

* N. M. Katz, *p-adic properties of modular schemes and modular forms*, §2.1, p. 98.
* Axiom Math, [*SupersingularCongruences*, `LevelOne/VonStaudtClausen.lean`](https://github.com/AxiomMath/SupersingularCongruences/blob/e2764c15b50f13b6977d681211c17d6b8fc05635/SupersingularCongruences/LevelOne/VonStaudtClausen.lean#L67-L117),
  used as a statement reference.
-/

public noncomputable section

open UpperHalfPlane ModularForm PowerSeries
open scoped ArithmeticFunction.sigma MatrixGroups

namespace TauCeti.ModularForm

variable {p : ℕ} [Fact p.Prime]

/-- For positive even weight `k` divisible by `p - 1`, the Eisenstein multiplier
`-2k/B_k` has `p`-adic valuation `v_p(2k) + 1`. -/
theorem padicValRat_eisensteinMultiplier_of_dvd {k : ℕ}
    (hk : 0 < k) (he : Even k) (hd : p - 1 ∣ k) :
    padicValRat p (eisensteinMultiplier k) = padicValRat p ((2 * k : ℕ) : ℚ) + 1 := by
  obtain ⟨r, hr⟩ := he
  rw [← two_mul] at hr
  have hb : padicValRat p (bernoulli k) = -1 := by
    rw [hr]
    exact Bernoulli.padicValRat_bernoulli (by omega) (hr ▸ hd)
  have hb₀ : bernoulli k ≠ 0 := by
    intro h
    simp [h] at hb
  rw [eisensteinMultiplier_def, padicValRat.neg, padicValRat.div (by positivity) hb₀, hb]
  push_cast
  ring

/-- At an odd prime `p`, the Eisenstein multiplier of weight `p - 1` has valuation one. -/
theorem padicValRat_eisensteinMultiplier_eq_one (hp₂ : p ≠ 2) :
    padicValRat p (eisensteinMultiplier (p - 1)) = 1 := by
  have hp : p.Prime := Fact.out
  have hp_le := hp.two_le
  have hweight : 0 < p - 1 := by omega
  have hnum : ¬ p ∣ 2 * (p - 1) :=
    hp.not_dvd_mul (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
      (Nat.not_dvd_of_pos_of_lt hweight (by omega))
  rw [padicValRat_eisensteinMultiplier_of_dvd hweight (hp.even_sub_one hp₂) dvd_rfl]
  simp only [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd hnum, Nat.cast_zero, zero_add]

/-- At a weight divisible by `p - 1`, the Eisenstein multiplier has `p`-adic norm strictly less
than one. This includes `p = 2` and the weights with no Eisenstein series: the multiplier is `4`
at weight `1`, which forces `p = 2`, and `0` at weight `0` and at the other odd weights. -/
theorem norm_eisensteinMultiplier_lt_one_of_dvd {k : ℕ} (hd : p - 1 ∣ k) :
    ‖(eisensteinMultiplier k : ℚ_[p])‖ < 1 := by
  rcases k.even_or_odd with he | ho
  swap
  · rcases (Nat.one_le_iff_ne_zero.mpr ho.pos.ne').eq_or_lt with rfl | hk
    · have h4 : eisensteinMultiplier 1 = (4 : ℤ) := by
        norm_num [eisensteinMultiplier_def, bernoulli_one]
      obtain rfl : p = 2 := by have := Nat.dvd_one.mp hd; omega
      rw [h4, Rat.cast_intCast, Padic.norm_intCast_lt_one_iff]
      norm_num
    · simp [eisensteinMultiplier_def, bernoulli_eq_zero_of_odd ho hk]
  rcases k.eq_zero_or_pos with rfl | hk
  · simp [eisensteinMultiplier_def]
  rw [← zpow_zero (p : ℝ), Padic.norm_lt_pow_iff_norm_le_pow_sub_one, zero_sub]
  apply Padic.norm_ratCast_le_zpow_neg_iff.mpr
  right
  rw [padicValRat_eisensteinMultiplier_of_dvd hk he hd, padicValRat.of_nat]
  omega

/-- View the rational Eisenstein multiplier as a `p`-adic integer when its norm is at most one. -/
def eisensteinMultiplierPadic (k : ℕ) (h : ‖(eisensteinMultiplier k : ℚ_[p])‖ ≤ 1) : ℤ_[p] :=
  ⟨(eisensteinMultiplier k : ℚ_[p]), h⟩

/-- The integral multiplier coerces to the rational multiplier in `ℚ_[p]`. -/
@[simp]
theorem coe_eisensteinMultiplierPadic {k : ℕ} (h : ‖(eisensteinMultiplier k : ℚ_[p])‖ ≤ 1) :
    (eisensteinMultiplierPadic k h : ℚ_[p]) = (eisensteinMultiplier k : ℚ_[p]) := by
  rfl

/-- The integral multiplier reduces to zero exactly when its norm is strictly less than one. -/
theorem toZMod_eisensteinMultiplierPadic_eq_zero_iff {k : ℕ}
    (h : ‖(eisensteinMultiplier k : ℚ_[p])‖ ≤ 1) :
    PadicInt.toZMod (eisensteinMultiplierPadic k h) = 0 ↔
      ‖(eisensteinMultiplier k : ℚ_[p])‖ < 1 := by
  rw [PadicInt.toZMod_eq_zero_iff_dvd, ← PadicInt.norm_lt_one_iff_dvd,
    PadicInt.norm_def, coe_eisensteinMultiplierPadic]

/-- An Eisenstein multiplier of norm strictly less than one reduces to zero modulo `p`. -/
@[simp]
theorem toZMod_eisensteinMultiplierPadic {k : ℕ}
    {hle : ‖(eisensteinMultiplier k : ℚ_[p])‖ ≤ 1}
    (h : (padicNorm p (eisensteinMultiplier k) : ℝ) < 1) :
    PadicInt.toZMod (eisensteinMultiplierPadic k hle) = 0 := by
  apply (toZMod_eisensteinMultiplierPadic_eq_zero_iff hle).mpr
  rwa [Padic.eq_padicNorm]

/-- The integral lift of the rational Eisenstein series with an integral multiplier. -/
def eisensteinQExpansionPadic (k : ℕ) (h : ‖(eisensteinMultiplier k : ℚ_[p])‖ ≤ 1) :
    ℤ_[p]⟦X⟧ :=
  1 + C (eisensteinMultiplierPadic k h) * divisorSumSeries (k - 1)

/-- The integral Eisenstein series in terms of its multiplier and divisor sums. -/
theorem eisensteinQExpansionPadic_def {k : ℕ} (h : ‖(eisensteinMultiplier k : ℚ_[p])‖ ≤ 1) :
    eisensteinQExpansionPadic k h =
      1 + C (eisensteinMultiplierPadic k h) * divisorSumSeries (k - 1) := by
  rfl

/-- The integral Eisenstein series has constant coefficient one. Its positive coefficients
multiply the corresponding divisor sums by the integral multiplier. -/
@[simp]
theorem coeff_eisensteinQExpansionPadic {k : ℕ}
    (h : ‖(eisensteinMultiplier k : ℚ_[p])‖ ≤ 1) (n : ℕ) :
    (eisensteinQExpansionPadic k h).coeff n =
      if n = 0 then 1 else eisensteinMultiplierPadic k h * σ (k - 1) n := by
  by_cases hn : n = 0 <;> simp [eisensteinQExpansionPadic_def, hn]

/-- The integral lift and the rational series agree over the `p`-adic field. -/
theorem map_eisensteinQExpansionPadic {k : ℕ} (h : ‖(eisensteinMultiplier k : ℚ_[p])‖ ≤ 1) :
    (eisensteinQExpansionPadic k h).map (algebraMap ℤ_[p] ℚ_[p]) =
      (eisensteinQExpansionRat k).map (Rat.castHom ℚ_[p]) := by
  ext n
  simp only [coeff_map, coeff_eisensteinQExpansionPadic, coeff_eisensteinQExpansionRat]
  by_cases hn : n = 0 <;> simp [hn, PadicInt.algebraMap_apply]

/-- The normalized holomorphic Eisenstein series and its integral lift are represented by
the same rational series, provided the multiplier is integral. -/
theorem exists_rat_lift_qExpansion_E_and_eisensteinQExpansionPadic {k : ℕ}
    (hk : 3 ≤ k) (he : Even k) (h : ‖(eisensteinMultiplier k : ℚ_[p])‖ ≤ 1) :
    ∃ S : ℚ⟦X⟧, S.map (Rat.castHom ℂ) = qExpansion 1 (E hk) ∧
      S.map (Rat.castHom ℚ_[p]) = (eisensteinQExpansionPadic k h).map
        (algebraMap ℤ_[p] ℚ_[p]) :=
  ⟨eisensteinQExpansionRat k, map_eisensteinQExpansionRat_eq_qExpansion_E hk he,
    (map_eisensteinQExpansionPadic h).symm⟩

/-- Coercion of an integral coefficient gives the rational coefficient in the `p`-adic field.
The rule runs before coefficient expansion. -/
@[simp↓]
theorem coe_coeff_eisensteinQExpansionPadic {k : ℕ}
    (h : ‖(eisensteinMultiplier k : ℚ_[p])‖ ≤ 1) (n : ℕ) :
    ((eisensteinQExpansionPadic k h).coeff n : ℚ_[p]) =
      ((eisensteinQExpansionRat k).coeff n : ℚ_[p]) := by
  have hm := congrArg (coeff n) (map_eisensteinQExpansionPadic h)
  simpa only [coeff_map, PadicInt.algebraMap_apply, eq_ratCast] using hm

/-- The integral Eisenstein series has constant term one. -/
@[simp]
theorem constantCoeff_eisensteinQExpansionPadic {k : ℕ}
    (h : ‖(eisensteinMultiplier k : ℚ_[p])‖ ≤ 1) :
    constantCoeff (eisensteinQExpansionPadic k h) = 1 := by
  simp [eisensteinQExpansionPadic_def]

/-- Integrality of the multiplier gives integrality of all rational coefficients. -/
theorem norm_coeff_eisensteinQExpansionRat_le_one {k : ℕ}
    (h : ‖(eisensteinMultiplier k : ℚ_[p])‖ ≤ 1) (n : ℕ) :
    ‖((eisensteinQExpansionRat k).coeff n : ℚ_[p])‖ ≤ 1 := by
  rw [← coe_coeff_eisensteinQExpansionPadic h]
  exact PadicInt.norm_le_one _

/-- Reduction of the Eisenstein series is `1` exactly when the multiplier has norm less than one. -/
theorem map_toZMod_eisensteinQExpansionPadic_eq_one_iff {k : ℕ}
    (h : ‖(eisensteinMultiplier k : ℚ_[p])‖ ≤ 1) :
    (eisensteinQExpansionPadic k h).map PadicInt.toZMod = 1 ↔
      ‖(eisensteinMultiplier k : ℚ_[p])‖ < 1 := by
  rw [← toZMod_eisensteinMultiplierPadic_eq_zero_iff h]
  refine ⟨fun hm ↦ ?_, fun hm ↦ by simp [eisensteinQExpansionPadic_def, hm]⟩
  have hc := congrArg (coeff 1) hm
  simpa only [coeff_map, coeff_eisensteinQExpansionPadic, Nat.succ_ne_zero, ite_false, map_mul,
    ArithmeticFunction.sigma_one, Nat.cast_one, mul_one, coeff_one] using hc

/-- A multiplier of norm strictly less than one gives reduction `1` for the whole series. -/
@[simp]
theorem map_toZMod_eisensteinQExpansionPadic {k : ℕ}
    {hle : ‖(eisensteinMultiplier k : ℚ_[p])‖ ≤ 1}
    (h : (padicNorm p (eisensteinMultiplier k) : ℝ) < 1) :
    (eisensteinQExpansionPadic k hle).map PadicInt.toZMod = 1 := by
  apply (map_toZMod_eisensteinQExpansionPadic_eq_one_iff hle).mpr
  rwa [Padic.eq_padicNorm]

/-- **An integral multiple of `E_k` congruent to `1` modulo `p`.** For even `k ≥ 3`, if the
Eisenstein multiplier `-2k / B_k` has positive `p`-adic valuation, for instance when `p - 1`
divides `k`, then some natural number `D ≡ 1` modulo `p` makes the `q`-expansion of `D • E_k`
integral and congruent to `1` modulo `p`. -/
theorem exists_natCast_eq_one_and_map_intCast_eq_qExpansion_nsmul_E {k : ℕ} (hk : 3 ≤ k)
    (he : Even k) (h : ‖(eisensteinMultiplier k : ℚ_[p])‖ < 1) :
    ∃ D : ℕ, (D : ZMod p) = 1 ∧ ∃ H : ℤ⟦X⟧,
      H.map (Int.castRingHom ℂ) = qExpansion 1 (D • E hk) ∧
        H.map (Int.castRingHom (ZMod p)) = 1 := by
  -- write the multiplier as `c = u / v` in lowest terms and take `D = m v` for an inverse `m` of
  -- `v` modulo `p`: the coefficients of `D • E_k` are `D` and the multiples `m u σ_{k - 1}(n)`
  set c := eisensteinMultiplier k
  -- the denominator of `c` is prime to `p`, and its numerator is divisible by `p`
  have hden : ‖((c.den : ℕ) : ℚ_[p])‖ = 1 := by
    have := (PadicInt.isUnit_iff.mp (PadicInt.isUnit_den c h.le))
    rwa [PadicInt.norm_def, PadicInt.coe_natCast] at this
  have hnum : (p : ℤ) ∣ c.num := by
    have hc : ((c.num : ℤ) : ℚ_[p]) = (c : ℚ_[p]) * ((c.den : ℕ) : ℚ_[p]) := by
      exact_mod_cast congrArg (fun x : ℚ ↦ (x : ℚ_[p])) c.mul_den_eq_num.symm
    rwa [← Padic.norm_intCast_lt_one_iff, hc, norm_mul, hden, mul_one]
  have hden0 : ((c.den : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, ← Padic.norm_natCast_lt_one_iff, hden]
    exact lt_irrefl 1
  set m : ℕ := (((c.den : ℕ) : ZMod p)⁻¹).val
  have hm : ((m * c.den : ℕ) : ZMod p) = 1 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, inv_mul_cancel₀ hden0]
  refine ⟨m * c.den, hm, PowerSeries.mk fun n ↦
    if n = 0 then ((m * c.den : ℕ) : ℤ) else m * c.num * σ (k - 1) n, ?_, ?_⟩
  · ext n
    rw [← Nat.cast_smul_eq_nsmul ℂ,
      ModularForm.qExpansion_smul one_pos (by simp),
      ← map_eisensteinQExpansionRat_eq_qExpansion_E hk he]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hc : ((m * c.den : ℕ) : ℂ) * (c : ℂ) = (m : ℂ) * (c.num : ℂ) := by
        rw [Nat.cast_mul, mul_assoc]
        exact_mod_cast congrArg (fun x : ℚ ↦ (m : ℂ) * (x : ℂ)) c.den_mul_eq_num
      simp only [coeff_map, coeff_mk, hn, ite_false, eq_intCast, Int.cast_mul, Int.cast_natCast,
        PowerSeries.coeff_smul, coeff_eisensteinQExpansionRat, smul_eq_mul, Rat.coe_castHom,
        Rat.cast_mul, Rat.cast_natCast, ← mul_assoc]
      exact (congrArg (· * ((σ (k - 1) n : ℕ) : ℂ)) hc).symm
  · ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simpa using hm
    · have : ((c.num : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hnum
      simp [hn, this]

end TauCeti.ModularForm

namespace ModularForm

variable {p : ℕ} [Fact p.Prime]

open TauCeti.ModularForm in
/-- Multiplication by a restricted level-one Eisenstein series gives compatible rational and
`p`-adic integral expansions. If the multiplier has norm less than one, the integral product
has the same reduction modulo `p` as the original expansion. -/
theorem qExpansion_mul_restrict_E_and_map_toZMod
    {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetPlusMinusOne]
    {w : ℤ} (f : ModularForm Γ w) (hΓ : Γ ≤ (Matrix.SpecialLinearGroup.mapGL ℝ).range)
    (hf₀ : AnalyticAt ℂ (cuspFunction 1 f) 0)
    {k : ℕ} (hk : 3 ≤ k) (he : Even k)
    (h : ‖(eisensteinMultiplier k : ℚ_[p])‖ < 1)
    {S : ℚ⟦X⟧} {T : ℤ_[p]⟦X⟧}
    (hS : S.map (Rat.castHom ℂ) = qExpansion 1 f)
    (hT : S.map (Rat.castHom ℚ_[p]) = T.map (algebraMap ℤ_[p] ℚ_[p])) :
    let S' := S * eisensteinQExpansionRat k
    let T' := T * eisensteinQExpansionPadic k h.le
    S'.map (Rat.castHom ℂ) = qExpansion 1 (f.mul ((E hk).restrict hΓ)) ∧
      S'.map (Rat.castHom ℚ_[p]) = T'.map (algebraMap ℤ_[p] ℚ_[p]) ∧
      T'.map PadicInt.toZMod = T.map PadicInt.toZMod := by
  dsimp only
  refine ⟨f.qExpansion_mul_restrict_E hΓ hf₀ hk he hS, ?_, ?_⟩
  · rw [map_mul, map_mul, hT, map_eisensteinQExpansionPadic h.le]
  · have hnorm : (padicNorm p (eisensteinMultiplier k) : ℝ) < 1 := by
      simpa only [Padic.eq_padicNorm] using h
    simp [map_mul, hnorm]

end ModularForm
