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

The coordinate vectors of complex `ℓ¹` in dimension `N ≥ 1` show that its phase type constant
at length `N` is at least `N ^ (1 - 1 / p)`. If `J ≥ 3` and `J ^ n ≤ card κ`, the phase grid
transports this to a lower bound `cos (π / J) * (n + 1) ^ (1 - 1 / p)` for the phase type
constant at length `n + 1` of the complex supremum space `κ → ℂ`. Taking `J = 3` gives the
logarithmic lower bound `(1 + floor (log₃ (card κ))) ^ (1 - 1 / p) / 2` for its uniform type
constant.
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

/-- Complex `ℓ¹` of nonzero dimension `N` has phase type constant at length `N` at least
`N ^ (1 - 1 / p)`, witnessed by its coordinate vectors. -/
theorem ofReal_rpow_le_typeAt_piLp_one_phaseLaw {N : ℕ} (hN : 0 < N)
    {p s : ℝ} (hp : 0 < p) (hs : 0 < s) :
    ENNReal.ofReal ((N : ℝ) ^ (1 - 1 / p)) ≤
      typeAt (PiLp 1 (fun _ : Fin N ↦ ℂ)) phaseLaw (.ofReal p) (.ofReal s) N := by
  have hlower := div_le_typeAt (ν := phaseLaw) (p := .ofReal p) (s := .ofReal s)
    (fun i : Fin N ↦ PiLp.single 1 i (1 : ℂ))
  rw [lawNorm_phaseLaw, steinhausMoment_piLp_one_single hs,
    norm_toLp_piLp_single_one hp, Fintype.card_fin] at hlower
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rwa [Real.rpow_sub hN', Real.rpow_one,
    ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hN' _)]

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
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin (J ^ n)) (β := κ) (by simpa using hκ)
  let S := (PiLp.equivₗᵢ (𝕜 := ℂ) (fun _ : κ ↦ ℂ)).toLinearIsometry.comp
    ((LinearIsometry.piLpExtendByZero ∞ ℂ ℂ e).comp
      (PiLp.equivₗᵢ (𝕜 := ℂ) (fun _ : Fin (J ^ n) ↦ ℂ)).symm.toLinearIsometry)
  have hc : 0 < Real.cos (π / J) := cos_pi_div_pos (by exact_mod_cast hJ)
  have htransport := T.toLinearMap.typeAt_le (M := 1)
    (fun x ↦ hanti.le_mul_norm (map_zero T) x) (T.le_of_opNorm_le hT)
      (ν := phaseLaw) (p := .ofReal p) (s := .ofReal s) (n := n + 1)
  have hlower := ofReal_rpow_le_typeAt_piLp_one_phaseLaw n.succ_pos hp₀ hs
  rw [Nat.cast_succ] at hlower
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
