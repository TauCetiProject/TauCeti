/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Parameters
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Remainder
import TauCeti.Analysis.SpecialFunctions.Log.PowerDecay
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Rate

/-!
# Signed prime-remainder errors at the long cutoff

A lower bound on the logarithm of the second cutoff gives polynomial decay at the first
cutoff for both signed prime remainders. The decay pays for the logarithmic weight on the
modulus-one error without losing any power in the combined error budget.

The second-cutoff estimate follows `New.eventually_abs_primeRemainder_exp_le` in
`grh/src/New/Reduction/OneSidedBound.lean` of [lsernau/grh-lean] at `72fead1`; here the
weighted errors are bounded together.

[lsernau/grh-lean]: https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/New/Reduction/OneSidedBound.lean
-/

public section

open Filter Real

namespace TauCeti.OneSidedBound.Parameters

/-- At a second cutoff `y` with `log y ≥ x ^ (ε / 6) - 1`, the base-modulus and modulus-one
errors together cost at most `x⁻²`, even after multiplying the modulus-one error by a scale
`L ≤ x ^ ε + 1`. The estimate is uniform over all such second cutoffs and scales. -/
theorem eventually_abs_primeRemainder_add_mul_le_of_log_ge (P : Parameters) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ y > 0, x ^ (ε / 6) - 1 ≤ log y → ∀ L ≤ x ^ ε + 1,
      |primeRemainder P.d P.q₀ y| + L * |primeRemainder P.d 1 y| ≤ x ^ (-2 : ℝ) := by
  have hd : P.d ≠ 2 := by have := P.sixty_four_lt_d; omega
  have hc := (P.coprime_q₁_d 0).coprime_dvd_left (P.q₀_dvd_q₁ 0)
  obtain ⟨B, hB⟩ := exists_nat_gt ((3 + ε) / (ε / 6 / 2))
  have hδ : 0 < ε / 6 := by positivity
  have hr : -(ε / 6 / 2) * (B : ℝ) ≤ -(3 + ε) := by
    have h := (div_lt_iff₀ (by positivity : 0 < ε / 6 / 2)).mp hB
    linarith
  filter_upwards [eventually_ge_atTop (3 : ℝ),
    eventually_abs_le_rpow_of_log_rpow_decay hδ hr
      (eventually_abs_primeRemainder_le_log_rpow P.d P.q₀ hd hc B),
    eventually_abs_le_rpow_of_log_rpow_decay hδ hr
      (eventually_abs_primeRemainder_le_log_rpow P.d 1 hd (Nat.coprime_one_left _) B)]
    with x hx hq h₁
  intro y hy hxy L hL
  have hx₁ : 1 ≤ x := by linarith
  have hpos : 0 < x := by linarith
  have hpow := one_le_rpow hx₁ hε.le
  calc
    _ ≤ x ^ (-(3 + ε)) + (x ^ ε + 1) * x ^ (-(3 + ε)) := by
      exact add_le_add (hq y hy hxy) ((mul_le_mul_of_nonneg_right hL (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (h₁ y hy hxy) (by positivity)))
    _ = (x ^ ε + 2) * x ^ (-(3 + ε)) := by ring
    _ ≤ (3 * x ^ ε) * x ^ (-(3 + ε)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ (x * x ^ ε) * x ^ (-(3 + ε)) := by gcongr
    _ = x ^ (-2 : ℝ) := by
      have hexp : ε + -(3 + ε) = -3 := by ring
      rw [mul_assoc, ← rpow_add hpos, hexp, mul_comm, ← rpow_add_one hpos.ne']
      norm_num

end TauCeti.OneSidedBound.Parameters
