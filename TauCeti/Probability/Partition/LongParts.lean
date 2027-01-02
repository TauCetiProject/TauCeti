/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Harmonic.Interval
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Harmonic mass of long parts of random partitions

`eventually_abs_harmonicMass_long_parts_sub_le` estimates the harmonic masses
for the long-part counts in `goodEvent 2` and `goodEvent 4`. The errors are at most
one for all long parts and two after excluding multiples of the modulus.

See Bary-Soroker, Koukoulopoulos and Kozma, *Irreducibility of random polynomials:
general measures*, [proofs of Lemmas 12.4 and 12.6](https://arxiv.org/abs/2007.14567v3),
pp. 60–61.
-/

public section

open Real Filter

namespace TauCeti

/-- Uniform estimates for long parts and for long parts avoiding a given divisor.
The threshold works simultaneously for the full range of exponents and moduli. -/
theorem eventually_abs_harmonicMass_long_parts_sub_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ α : ℝ, ε / 2 ≤ α → α ≤ 1 / 3 →
      |harmonicMass (fun k ↦ decide ((n : ℝ) ^ (1 - α) ≤ k)) ⌊n / log n⌋₊ -
        (α * log n - log (log n))| ≤ 1 ∧
      ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ (n : ℝ) ^ α →
        |harmonicMass (fun k ↦ decide ((n : ℝ) ^ (1 - 2 * α) ≤ k ∧ ¬ r ∣ k)) ⌊n / log n⌋₊ -
          (1 - (r : ℝ)⁻¹) * (2 * α * log n - log (log n))| ≤ 2 := by
  filter_upwards [eventually_gt_atTop 1, tendsto_natCast_atTop_atTop.eventually
    (isLittleO_log_rpow_atTop (half_pos hε)).eventuallyLE] with n hn hlog
  intro α hα hmax
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans hn1
  have hl := log_pos hn1
  rw [Real.norm_of_nonneg hl.le, Real.norm_of_nonneg (rpow_nonneg hn0.le _)] at hlog
  have hupper : (n : ℝ) ^ (1 - α) ≤ n / log n := by
    rw [rpow_sub hn0, rpow_one]
    exact div_le_div_of_nonneg_left hn0.le hl
      (hlog.trans (rpow_le_rpow_of_exponent_le hn1.le hα))
  have hterm (a : ℝ) : log (n / log n) - log ((n : ℝ) ^ (1 - a)) =
      a * log n - log (log n) := by
    rw [log_div hn0.ne' hl.ne', log_rpow hn0]
    ring
  constructor
  · rw [← hterm]
    exact abs_harmonicMass_Icc_sub_le (one_le_rpow hn1.le (by linarith)) hupper
  intro r hr hrn
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  rw [← hterm]
  refine (abs_harmonicMass_Icc_not_dvd_sub_le hr
    (hrn.trans (rpow_le_rpow_of_exponent_le hn1.le (by linarith)))
    ((rpow_le_rpow_of_exponent_le hn1.le (by linarith)).trans hupper)).trans ?_
  linarith [inv_le_one_of_one_le₀ hr1]

end TauCeti
