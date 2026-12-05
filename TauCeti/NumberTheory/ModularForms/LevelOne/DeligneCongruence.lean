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

For a prime `p ≥ 5`, the normalized level-one Eisenstein series `E_{p-1}` has a
`p`-integral rational `q`-expansion with reduction `1`. The von Staudt–Clausen theorem
gives valuation `-1` for `B_{p-1}`, so the multiplier `-2(p-1)/B_{p-1}` has valuation
`1`. The comparisons with the analytic expansion and the reduction are expressed by
coefficient maps from the rational and `p`-adic integral series.

## Main results

* `TauCeti.ModularForm.padicValRat_eisensteinMultiplier_eq_one`: the multiplier has
  valuation one at every odd prime.
* `TauCeti.ModularForm.map_eisensteinQExpansionPadic`: the rational and integral series
  agree over `ℚ_[p]`.
* `TauCeti.ModularForm.exists_rat_lift_qExpansion_E_and_eisensteinQExpansionPadic`: for
  `p ≥ 5`, the analytic expansion and the integral lift come from a common rational series.
* `TauCeti.ModularForm.norm_coeff_eisensteinQExpansionRat_le_one`: each rational
  coefficient is `p`-integral.
* `TauCeti.ModularForm.map_toZMod_eisensteinQExpansionPadic`: the integral series
  reduces to `1` in `(ZMod p)⟦X⟧`.

## References

* N. M. Katz, *p-adic properties of modular schemes and modular forms*, §2.1, p. 98.
* Axiom Math, [*SupersingularCongruences*, `LevelOne/VonStaudtClausen.lean`](https://github.com/AxiomMath/SupersingularCongruences/blob/e2764c15b50f13b6977d681211c17d6b8fc05635/SupersingularCongruences/LevelOne/VonStaudtClausen.lean#L67-L117),
  used as a statement reference.
-/

public noncomputable section

open UpperHalfPlane ModularForm PowerSeries
open scoped ArithmeticFunction.sigma

namespace TauCeti.ModularForm

variable {p : ℕ} [Fact p.Prime]

/-- At an odd prime `p`, the Eisenstein multiplier `-2(p-1)/B_{p-1}` has additive
`p`-adic valuation one. -/
theorem padicValRat_eisensteinMultiplier_eq_one (hp₂ : p ≠ 2) :
    padicValRat p (eisensteinMultiplier (p - 1)) = 1 := by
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
  have hnumVal : padicValRat p ((2 * (p - 1) : ℕ) : ℚ) = 0 := by
    simp only [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd hnum, Nat.cast_zero]
  push_cast at hnumVal
  rw [eisensteinMultiplier_def, padicValRat.neg, padicValRat.div (by positivity) hBernoulli₀,
    hBernoulli]
  simp [hnumVal]

private theorem norm_eisensteinMultiplier_lt_one (hp₂ : p ≠ 2) :
    ‖(eisensteinMultiplier (p - 1) : ℚ_[p])‖ < 1 := by
  rw [← zpow_zero (p : ℝ), Padic.norm_lt_pow_iff_norm_le_pow_sub_one, zero_sub]
  exact Padic.norm_ratCast_le_zpow_neg_iff.mpr
    (Or.inr (padicValRat_eisensteinMultiplier_eq_one hp₂).ge)

/-- The Eisenstein multiplier of weight `p-1` as a `p`-adic integer at an odd prime. -/
def eisensteinMultiplierPadic (hp₂ : p ≠ 2) : ℤ_[p] :=
  ⟨(eisensteinMultiplier (p - 1) : ℚ_[p]), (norm_eisensteinMultiplier_lt_one hp₂).le⟩

/-- The integral multiplier coerces to the rational multiplier in `ℚ_[p]`. -/
@[simp]
theorem coe_eisensteinMultiplierPadic (hp₂ : p ≠ 2) :
    (eisensteinMultiplierPadic hp₂ : ℚ_[p]) = (eisensteinMultiplier (p - 1) : ℚ_[p]) := (rfl)

/-- The integral Eisenstein multiplier has norm strictly less than one. -/
theorem norm_eisensteinMultiplierPadic_lt_one (hp₂ : p ≠ 2) :
    ‖eisensteinMultiplierPadic hp₂‖ < 1 := by
  simpa only [PadicInt.norm_def, coe_eisensteinMultiplierPadic] using
    norm_eisensteinMultiplier_lt_one hp₂

/-- The integral Eisenstein multiplier reduces to zero modulo `p`. -/
@[simp]
theorem toZMod_eisensteinMultiplierPadic (hp₂ : p ≠ 2) :
    PadicInt.toZMod (eisensteinMultiplierPadic hp₂) = 0 :=
  (PadicInt.toZMod_eq_zero_iff_dvd _).mpr
    ((PadicInt.norm_lt_one_iff_dvd _).mp (norm_eisensteinMultiplierPadic_lt_one hp₂))

/-- The integral `p`-adic lift of the rational Eisenstein series of weight `p-1`.
For `p ≥ 5` this represents the analytic `q`-expansion. -/
def eisensteinQExpansionPadic (hp₂ : p ≠ 2) : ℤ_[p]⟦X⟧ :=
  1 + C (eisensteinMultiplierPadic hp₂) * divisorSumSeries (p - 1 - 1)

/-- The integral Eisenstein series in terms of the integral multiplier and divisor sums. -/
theorem eisensteinQExpansionPadic_def (hp₂ : p ≠ 2) :
    eisensteinQExpansionPadic hp₂ =
      1 + C (eisensteinMultiplierPadic hp₂) * divisorSumSeries (p - 1 - 1) := (rfl)

/-- The integral Eisenstein series has constant coefficient one and positive coefficients
given by the integral multiplier times the corresponding divisor sums. -/
@[simp]
theorem coeff_eisensteinQExpansionPadic (hp₂ : p ≠ 2) (n : ℕ) :
    (eisensteinQExpansionPadic hp₂).coeff n =
      if n = 0 then 1 else eisensteinMultiplierPadic hp₂ * σ (p - 1 - 1) n := by
  by_cases hn : n = 0 <;> simp [eisensteinQExpansionPadic_def, hn]

/-- The lift has the same coefficients as the rational series after embedding both into
`ℚ_[p]`. -/
theorem map_eisensteinQExpansionPadic (hp₂ : p ≠ 2) :
    (eisensteinQExpansionPadic hp₂).map (algebraMap ℤ_[p] ℚ_[p]) =
      (eisensteinQExpansionRat (p - 1)).map (Rat.castHom ℚ_[p]) := by
  ext n
  simp only [coeff_map, coeff_eisensteinQExpansionPadic, coeff_eisensteinQExpansionRat]
  by_cases hn : n = 0 <;> simp [hn, PadicInt.algebraMap_apply]

/-- For a prime `p ≥ 5`, a common rational series gives the analytic expansion of `E_{p-1}`
over `ℂ` and the integral lift after embedding it into `ℚ_[p]`. -/
theorem exists_rat_lift_qExpansion_E_and_eisensteinQExpansionPadic (hp₅ : 5 ≤ p) :
    ∃ S : ℚ⟦X⟧, S.map (Rat.castHom ℂ) = qExpansion 1 (E (k := p - 1) (by omega)) ∧
      S.map (Rat.castHom ℚ_[p]) = (eisensteinQExpansionPadic (by omega : p ≠ 2)).map
        (algebraMap ℤ_[p] ℚ_[p]) :=
  ⟨eisensteinQExpansionRat (p - 1),
    map_eisensteinQExpansionRat_eq_qExpansion_E (by omega)
      ((Fact.out : p.Prime).even_sub_one (by omega)),
    (map_eisensteinQExpansionPadic (by omega : p ≠ 2)).symm⟩

/-- The rational coefficient gives the corresponding coefficient of the integral lift.
`simp↓` rewrites the coercion before expanding the integral coefficient. -/
@[simp↓]
theorem coe_coeff_eisensteinQExpansionPadic (hp₂ : p ≠ 2) (n : ℕ) :
    ((eisensteinQExpansionPadic hp₂).coeff n : ℚ_[p]) =
      ((eisensteinQExpansionRat (p - 1)).coeff n : ℚ_[p]) := by
  have h := congrArg (coeff n) (map_eisensteinQExpansionPadic hp₂)
  simpa only [coeff_map, PadicInt.algebraMap_apply, eq_ratCast] using h

/-- The integral Eisenstein series has constant term one. -/
@[simp]
theorem constantCoeff_eisensteinQExpansionPadic (hp₂ : p ≠ 2) :
    constantCoeff (eisensteinQExpansionPadic hp₂) = 1 := by
  simp [eisensteinQExpansionPadic_def]

/-- Every coefficient of the rational Eisenstein series of weight `p-1` is `p`-integral
at an odd prime `p`. -/
theorem norm_coeff_eisensteinQExpansionRat_le_one (hp₂ : p ≠ 2) (n : ℕ) :
    ‖((eisensteinQExpansionRat (p - 1)).coeff n : ℚ_[p])‖ ≤ 1 := by
  rw [← coe_coeff_eisensteinQExpansionPadic hp₂]
  exact PadicInt.norm_le_one _

/-- Coefficientwise reduction of the integral series modulo `p` is the constant series
`1`. -/
@[simp]
theorem map_toZMod_eisensteinQExpansionPadic (hp₂ : p ≠ 2) :
    (eisensteinQExpansionPadic hp₂).map PadicInt.toZMod = 1 := by
  simp [eisensteinQExpansionPadic_def]

end TauCeti.ModularForm
