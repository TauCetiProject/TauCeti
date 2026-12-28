/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.PiLp.PhaseGrid
public import TauCeti.Analysis.Normed.Module.TypeCotype.Sum
public import TauCeti.Analysis.Normed.Module.TypeCotype.Transport
public import TauCeti.Probability.RandomSums.CoefficientLaw
import Mathlib.Data.Nat.Log
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Phase-grid lower bounds for type of finite supremum spaces

If `J ≥ 3` and `J ^ n ≤ card κ`, the phase grid gives a lower bound
`cos (π / J) * (n + 1) ^ (1 - 1 / p)` for the phase type constant at length `n + 1`
of the complex supremum space `κ → ℂ`. Taking `J = 3` gives the logarithmic lower bound
`(1 + floor (log₃ (card κ))) ^ (1 - 1 / p) / 2` for its uniform type constant.
The sequence exponent is at least one, and the random moment may be any positive finite number.
These bounds quantify the obstruction to nontrivial type furnished by supremum blocks.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.1, pp. 59–62.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure
open TauCeti.Probability
open scoped ENNReal Real

namespace TauCeti.TypeCotype

/-- A complex supremum space with at least `J ^ n` coordinates has phase type constant at
length `n + 1` at least `cos (π / J) * (n + 1) ^ (1 - 1 / p)`. -/
theorem ofReal_cos_mul_rpow_le_typeAt_pi_phaseLaw {κ : Type*} [Fintype κ]
    {J n : ℕ} (hJ : 3 ≤ J) (hκ : J ^ n ≤ Fintype.card κ)
    {p s : ℝ} (hp : 1 ≤ p) (hs : 0 < s) :
    ENNReal.ofReal (Real.cos (π / J) * (n + 1 : ℝ) ^ (1 - 1 / p)) ≤
      typeAt (κ → ℂ) phaseLaw (.ofReal p) (.ofReal s) (n + 1) := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  obtain ⟨T, hT, hanti⟩ := exists_continuousLinearMap_l1_fin_pi hJ n
  obtain ⟨S⟩ := nonempty_linearIsometry_pi_of_card_le (𝕜 := ℂ) (E := ℂ)
    (show Fintype.card (Fin (J ^ n)) ≤ Fintype.card κ by simpa using hκ)
  have hc : 0 < Real.cos (π / J) := cos_pi_div_pos (by exact_mod_cast hJ)
  have htransport := T.toLinearMap.typeAt_le (M := 1)
    (fun x ↦ hanti.le_mul_norm (map_zero T) x) (T.le_of_opNorm_le hT)
      (ν := phaseLaw) (p := .ofReal p) (s := .ofReal s) (n := n + 1)
  have hlower := ofReal_rpow_le_typeAt_piLp_one (κ := Fin (n + 1)) (𝕜 := ℂ)
    ae_norm_eq_one_phaseLaw hp₀ hs
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at hlower
  apply le_trans ?_ S.typeAt_le
  rw [ENNReal.ofReal_mul hc.le,
    ENNReal.mul_le_iff_le_inv (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_inv_of_pos hc]
  simpa only [ENNReal.coe_one, mul_one, ENNReal.ofNNReal_toNNReal] using hlower.trans htransport

/-- The uniform phase type constant of a nonzero finite complex supremum space has the
base-three logarithmic lower bound, at every positive finite random moment. -/
theorem ofReal_log_rpow_div_two_le_tau_pi_phaseLaw {κ : Type*} [Fintype κ] [Nonempty κ]
    {p s : ℝ} (hp : 1 ≤ p) (hs : 0 < s) :
    ENNReal.ofReal ((Nat.log 3 (Fintype.card κ) + 1 : ℝ) ^ (1 - 1 / p) / 2) ≤
      tau (κ → ℂ) phaseLaw (.ofReal p) (.ofReal s) := by
  have h := ofReal_cos_mul_rpow_le_typeAt_pi_phaseLaw (by rfl : 3 ≤ 3)
    (Nat.pow_log_le_self 3 (Fintype.card_ne_zero (α := κ))) hp hs
  simp only [Nat.cast_ofNat, Real.cos_pi_div_three] at h
  simpa only [one_div, inv_mul_eq_div] using
    h.trans (typeAt_le_tau (Nat.log 3 (Fintype.card κ) + 1))

end TauCeti.TypeCotype
