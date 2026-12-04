/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
public import Mathlib.NumberTheory.Padics.RingHoms
public import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Series

import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# The Deligne Eisenstein congruence on `q`-expansions

For a prime `p ≥ 5`, the normalized level-one Eisenstein series `E_{p-1}` has a
`p`-integral rational `q`-expansion with reduction `1`. The von Staudt–Clausen theorem
gives valuation `-1` for `B_{p-1}`, so the multiplier `-2(p-1)/B_{p-1}` has valuation
`1`. The comparisons with the analytic expansion and the reduction are expressed by
coefficient maps from the rational and `p`-adic integral series.

## Main results

* `TauCeti.ModularForm.map_eisensteinQExpansionRat_complex`: the rational series agrees with
  the analytic `q`-expansion in even weights at least four.
* `TauCeti.ModularForm.padicValRat_eisensteinMultiplier_sub_one`: the multiplier has
  valuation one at every odd prime.
* `TauCeti.ModularForm.map_eisensteinSubOneQExpansionPadic`: the rational and integral series
  agree over `ℚ_[p]`.
* `TauCeti.ModularForm.norm_eisensteinQExpansionRat_coeff_sub_one_le_one`: each rational
  coefficient is `p`-integral.
* `TauCeti.ModularForm.map_toZMod_eisensteinSubOneQExpansionPadic`: the integral series
  reduces to `1` in `(ZMod p)⟦X⟧`.

## References

* N. M. Katz, *p-adic properties of modular schemes and modular forms*, §2.1, p. 98.
-/

public noncomputable section

open UpperHalfPlane PowerSeries
open scoped ArithmeticFunction.sigma

namespace TauCeti.ModularForm

/-- The rational series `1 - (2k/B_k) ∑_{n ≥ 1} σ_{k-1}(n) q^n`. -/
def eisensteinQExpansionRat (k : ℕ) : ℚ⟦X⟧ :=
  1 + C (-(2 * (k : ℚ) / bernoulli k)) * divisorSumSeries (k - 1)

/-- The rational Eisenstein series has constant coefficient one and positive coefficients
`-(2k/B_k) σ_{k-1}(n)`. -/
theorem eisensteinQExpansionRat_coeff (k n : ℕ) :
    (eisensteinQExpansionRat k).coeff n =
      if n = 0 then 1 else -(2 * (k : ℚ) / bernoulli k) * σ (k - 1) n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [eisensteinQExpansionRat]
  · simp [eisensteinQExpansionRat, hn.ne']

/-- In even weight at least four, the rational Eisenstein series gives the analytic
`q`-expansion of the normalized Eisenstein series. -/
theorem map_eisensteinQExpansionRat_complex {k : ℕ} (hk : 3 ≤ k) (heven : Even k) :
    (eisensteinQExpansionRat k).map (Rat.castHom ℂ) = qExpansion 1 (ModularForm.E hk) := by
  ext n
  rw [coeff_map, eisensteinQExpansionRat_coeff, EisensteinSeries.E_qExpansion_coeff hk heven]
  split_ifs <;> simp

variable {p : ℕ} [Fact p.Prime]

/-- At an odd prime `p`, the Eisenstein multiplier `-2(p-1)/B_{p-1}` has additive
`p`-adic valuation one. -/
theorem padicValRat_eisensteinMultiplier_sub_one (hp₂ : p ≠ 2) :
    padicValRat p (-(2 * ((p - 1 : ℕ) : ℚ) / bernoulli (p - 1))) = 1 := by
  have hp : p.Prime := Fact.out
  have hp_le := hp.two_le
  have hweight : 0 < p - 1 := by omega
  obtain ⟨k, hk⟩ := hp.even_sub_one hp₂
  rw [← two_mul] at hk
  have hBernoulli : padicValRat p (bernoulli (p - 1)) = -1 := by
    rw [hk]
    exact Bernoulli.padicValRat_bernoulli (by omega) (by rw [← hk])
  have hBernoulli₀ : bernoulli (p - 1) ≠ 0 := by
    intro h
    simp [h] at hBernoulli
  have hnum : ¬ p ∣ 2 * (p - 1) :=
    hp.not_dvd_mul (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
      (Nat.not_dvd_of_pos_of_lt hweight (by omega))
  rw [padicValRat.neg, padicValRat.div (by positivity) hBernoulli₀, hBernoulli,
    ← Nat.cast_two (R := ℚ), ← Nat.cast_mul, padicValRat.of_nat,
    multiplicity_eq_zero_of_not_dvd hnum]
  rfl

private theorem norm_eisensteinMultiplier_sub_one_lt_one (hp₂ : p ≠ 2) :
    ‖((-(2 * ((p - 1 : ℕ) : ℚ) / bernoulli (p - 1)) : ℚ) : ℚ_[p])‖ < 1 := by
  rw [← zpow_zero (p : ℝ), Padic.norm_lt_pow_iff_norm_le_pow_sub_one]
  change ‖((-(2 * ((p - 1 : ℕ) : ℚ) / bernoulli (p - 1)) : ℚ) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(1 : ℤ))
  exact Padic.norm_ratCast_le_zpow_neg_iff.mpr
    (Or.inr (padicValRat_eisensteinMultiplier_sub_one hp₂).ge)

private def eisensteinMultiplierPadic (hp₂ : p ≠ 2) : ℤ_[p] :=
  ⟨((-(2 * ((p - 1 : ℕ) : ℚ) / bernoulli (p - 1)) : ℚ) : ℚ_[p]),
    (norm_eisensteinMultiplier_sub_one_lt_one hp₂).le⟩

/-- The integral `p`-adic lift of the rational Eisenstein series of weight `p-1`.
For `p ≥ 5` this represents the analytic `q`-expansion. -/
def eisensteinSubOneQExpansionPadic (hp₂ : p ≠ 2) : ℤ_[p]⟦X⟧ :=
  1 + C (eisensteinMultiplierPadic hp₂) * divisorSumSeries (p - 1 - 1)

/-- The lift has the same coefficients as the rational series after embedding both into
`ℚ_[p]`. -/
theorem map_eisensteinSubOneQExpansionPadic (hp₂ : p ≠ 2) :
    (eisensteinSubOneQExpansionPadic hp₂).map (algebraMap ℤ_[p] ℚ_[p]) =
      (eisensteinQExpansionRat (p - 1)).map (Rat.castHom ℚ_[p]) := by
  have hmult : algebraMap ℤ_[p] ℚ_[p] (eisensteinMultiplierPadic hp₂) =
      Rat.castHom ℚ_[p] (-(2 * ((p - 1 : ℕ) : ℚ) / bernoulli (p - 1))) := by
    rw [PadicInt.algebraMap_apply, eq_ratCast]
    rfl
  have hsigma :
      (divisorSumSeries (p - 1 - 1)).map (algebraMap ℤ_[p] ℚ_[p]) =
        (divisorSumSeries (p - 1 - 1)).map (Rat.castHom ℚ_[p]) := by
    ext n
    simp
  simp only [eisensteinSubOneQExpansionPadic, eisensteinQExpansionRat, map_add, map_one, map_mul,
    map_C, hmult, hsigma]

/-- The rational coefficient gives the corresponding coefficient of the integral lift. -/
theorem eisensteinSubOneQExpansionPadic_coeff (hp₂ : p ≠ 2) (n : ℕ) :
    ((eisensteinSubOneQExpansionPadic hp₂).coeff n : ℚ_[p]) =
      ((eisensteinQExpansionRat (p - 1)).coeff n : ℚ_[p]) := by
  have h := congrArg (coeff n) (map_eisensteinSubOneQExpansionPadic hp₂)
  simpa only [coeff_map, PadicInt.algebraMap_apply, eq_ratCast] using h

/-- Every coefficient of the rational Eisenstein series of weight `p-1` is `p`-integral
at an odd prime `p`. -/
theorem norm_eisensteinQExpansionRat_coeff_sub_one_le_one (hp₂ : p ≠ 2) (n : ℕ) :
    ‖((eisensteinQExpansionRat (p - 1)).coeff n : ℚ_[p])‖ ≤ 1 := by
  rw [← eisensteinSubOneQExpansionPadic_coeff hp₂]
  exact PadicInt.norm_le_one _

/-- Coefficientwise reduction of the integral series modulo `p` is the constant series
`1`. -/
theorem map_toZMod_eisensteinSubOneQExpansionPadic (hp₂ : p ≠ 2) :
    (eisensteinSubOneQExpansionPadic hp₂).map PadicInt.toZMod = 1 := by
  have hzero : PadicInt.toZMod (eisensteinMultiplierPadic hp₂) = 0 :=
    (PadicInt.toZMod_eq_zero_iff_dvd _).mpr
      ((PadicInt.norm_lt_one_iff_dvd _).mp (norm_eisensteinMultiplier_sub_one_lt_one hp₂))
  simp [eisensteinSubOneQExpansionPadic, hzero]

end TauCeti.ModularForm
