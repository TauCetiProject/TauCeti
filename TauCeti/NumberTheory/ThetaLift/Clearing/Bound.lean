/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ThetaLift.DenominatorBudget
public import TauCeti.NumberTheory.ThetaLift.LocalDefectBudget
public import TauCeti.NumberTheory.ThetaLift.TwistAllowance

/-!
# The constants of the denominator bound

The denominator bound for theta lifts charges, at each prime `ℓ`, four primewise constants:

* the local loss `loc_ℓ`, which is `TauCeti.ThetaLift.localDefectBound`;
* the twist allowance `e′_ℓ`, which is `TauCeti.ThetaLift.twistAllowance`;
* the error term `e_ℓ`, which is `TauCeti.ThetaLift.denominatorError`, built from the odd class
  bound `o_D` and the reduction group order `n_GL`;
* the multiplicity `v_ℓ(n_GL)`.

This file collects the numerical parameters of the data that these constants read
(`TauCeti.ThetaLift.ClearingParameters`). It then defines the two composite constants:

* the *clearing bound* `β_ℓ = loc_ℓ + (1 + 2t)·e′_ℓ + e_ℓ + v_ℓ(n_GL)`
  (`TauCeti.ThetaLift.ClearingParameters.clearingBound`);
* for a descent pair of rank `r_O` and rank difference `t_O`, and for real `ram` and `sel`, the
  valuation bound `β(O, ram, sel) = sel + 2t_O·ram + r_O·loc_ℓ + e_ℓ`
  (`TauCeti.ThetaLift.ClearingParameters.liftValuationBound`).

The two are related by one inequality. When `1 ≤ r_O`, `t_O ≤ t` and both `sel` and `ram` are at
most the twist allowance, the valuation bound plus `v_ℓ(n_GL)` is at most `r_O·β_ℓ`
(`TauCeti.ThetaLift.ClearingParameters.liftValuationBound_add_le_mul_clearingBound`). The global
budget for the clearing bounds is `TauCeti.ThetaLift.sum_clearing_cost_mul_log_le` in
`Clearing/Budget.lean`.

## Main definitions

* `TauCeti.ThetaLift.ClearingParameters`: the numerical parameters of the data.
* `TauCeti.ThetaLift.ClearingParameters.clearingBound`: the clearing bound `β_ℓ`.
* `TauCeti.ThetaLift.ClearingParameters.liftValuationBound`: the valuation bound
  `β(O, ram, sel)`.

## Main results

* `TauCeti.ThetaLift.ClearingParameters.clearingBound_pos`: the clearing bound is positive.
* `TauCeti.ThetaLift.ClearingParameters.liftValuationBound_add_le_mul_clearingBound`: the
  valuation bound plus `v_ℓ(n_GL)` is at most `r_O·β_ℓ`.

## Provenance

* The definitions are `New.Selmer.clearingBound` (`New/Congruences/FirstOrder/TraceRelations.lean`)
  and `New.Selmer.liftValuationBound` (`New/Congruences/FirstOrder/DenominatorBound.lean`). The
  inequality is `New.Selmer.add_denominatorError_le_mul_clearingBound` (`TraceRelations.lean`).
  All of these are in lsernau/grh-lean (https://github.com/lsernau/grh-lean, commit `72fead1`,
  Apache 2.0, Copyright 2026 Anthropic, PBC). The original takes values in `ℝ≥0` and `ℝ≥0∞`.
  Here the values are real numbers, as in the budget files.
-/

public section

namespace TauCeti.ThetaLift

/-- The numerical parameters of the data that enter the constants of the denominator bound.
The field `oddClass` is the odd class bound `o_D`: an integer whose valuations bound the lengths
of the odd classes at every prime. Its existence and size are not part of this structure. -/
structure ClearingParameters where
  /-- The number `f` of infinite places of the CM field. -/
  f : ℕ
  /-- The chain length `m`. -/
  m : ℕ
  /-- The source rank `k`. -/
  k : ℕ
  /-- The auxiliary level `M`. -/
  M : ℕ
  /-- The half-gap `h_Δ`. -/
  h : ℕ
  /-- The large weight `b`. -/
  b : ℕ
  /-- The target rank `r`. -/
  r : ℕ
  /-- The spacing parameter `t`: consecutive ranks of the chain differ by `t + 1`. -/
  t : ℕ
  /-- The odd class bound `o_D`. -/
  oddClass : ℕ
  /-- The product `n_GL` of the orders of the chosen finite general linear groups. -/
  groupOrder : ℕ

namespace ClearingParameters

variable (P : ClearingParameters)

/-- The clearing bound `β_ℓ = loc_ℓ + (1 + 2t)·e′_ℓ + e_ℓ + v_ℓ(n_GL)` at `ℓ`. It is charged per
unit of rank of a main summand. Here `loc_ℓ` is the local defect bound, `e′_ℓ` the twist
allowance, `e_ℓ` the denominator error and `n_GL` the reduction group order. -/
noncomputable def clearingBound (ℓ : ℕ) : ℝ :=
  localDefectBound P.f P.m P.k P.M P.h P.b ℓ +
    (1 + 2 * P.t) * twistAllowance P.f P.r P.groupOrder ℓ +
    denominatorError P.f P.t P.h P.oddClass P.groupOrder ℓ + P.groupOrder.factorization ℓ

/-- The clearing bound is the sum of the local defect bound, `1 + 2t` twist allowances, the
denominator error and the multiplicity of `ℓ` in the reduction group order. -/
theorem clearingBound_def (ℓ : ℕ) :
    P.clearingBound ℓ =
      localDefectBound P.f P.m P.k P.M P.h P.b ℓ +
        (1 + 2 * P.t) * twistAllowance P.f P.r P.groupOrder ℓ +
        denominatorError P.f P.t P.h P.oddClass P.groupOrder ℓ + P.groupOrder.factorization ℓ :=
  (rfl)

/-- The clearing bound is positive at every `ℓ`, since the twist allowance is. -/
theorem clearingBound_pos (ℓ : ℕ) : 0 < P.clearingBound ℓ := by
  have := twistAllowance_pos P.f P.r P.groupOrder ℓ
  have := localDefectBound_nonneg P.f P.m P.k P.M P.h P.b ℓ
  rw [clearingBound_def]
  positivity

/-- The valuation bound `β(O, ram, sel) = sel + 2t_O·ram + r_O·loc_ℓ + e_ℓ` at `ℓ`, for a descent
pair `O` of rank `r_O = rO` and rank difference `t_O = tO`. Here `ram` bounds the ramification of
the twist, `sel` the lengths of the Selmer groups, `loc_ℓ` is the local defect bound and `e_ℓ` the
denominator error. -/
noncomputable def liftValuationBound (rO tO : ℕ) (ram sel : ℝ) (ℓ : ℕ) : ℝ :=
  sel + 2 * tO * ram + rO * localDefectBound P.f P.m P.k P.M P.h P.b ℓ +
    denominatorError P.f P.t P.h P.oddClass P.groupOrder ℓ

/-- The valuation bound is `sel + 2t_O·ram + r_O·loc_ℓ + e_ℓ`. -/
theorem liftValuationBound_def (rO tO : ℕ) (ram sel : ℝ) (ℓ : ℕ) :
    P.liftValuationBound rO tO ram sel ℓ =
      sel + 2 * tO * ram + rO * localDefectBound P.f P.m P.k P.M P.h P.b ℓ +
        denominatorError P.f P.t P.h P.oddClass P.groupOrder ℓ :=
  (rfl)

/-- The inequality behind `liftValuationBound_add_le_mul_clearingBound`, for real numbers: if
`sel ≤ a`, `t_O·ram ≤ t·a`, `0 ≤ (1 + 2t)·a + e + v` and `1 ≤ r_O`, then
`sel + 2t_O·ram + r_O·L + e + v ≤ r_O·(L + (1 + 2t)·a + e + v)`. -/
private theorem add_le_mul_of_le {sel ram a L e v t tO rO : ℝ} (hsel : sel ≤ a)
    (hram : tO * ram ≤ t * a) (hrest : 0 ≤ (1 + 2 * t) * a + e + v) (hrO : 1 ≤ rO) :
    sel + 2 * tO * ram + rO * L + e + v ≤ rO * (L + (1 + 2 * t) * a + e + v) := by
  nlinarith only [hsel, hram, hrest, hrO]

/-- Let `1 ≤ r_O`, `t_O ≤ t`, and let `sel` and `ram` be at most the twist allowance `e′_ℓ`.
Then `β(O, ram, sel) + v_ℓ(n_GL) ≤ r_O·β_ℓ`. Neither `sel` nor `ram` needs to be nonnegative.
The condition `r_O ≤ r` of the original is not needed either. -/
theorem liftValuationBound_add_le_mul_clearingBound {ℓ rO tO : ℕ} (hrO : 1 ≤ rO) (htO : tO ≤ P.t)
    {ram sel : ℝ} (hsel : sel ≤ twistAllowance P.f P.r P.groupOrder ℓ)
    (hram : ram ≤ twistAllowance P.f P.r P.groupOrder ℓ) :
    P.liftValuationBound rO tO ram sel ℓ + P.groupOrder.factorization ℓ ≤
      rO * P.clearingBound ℓ := by
  have ha := twistAllowance_pos P.f P.r P.groupOrder ℓ
  rw [liftValuationBound_def, clearingBound_def]
  refine add_le_mul_of_le hsel ?_ (by positivity) (by exact_mod_cast hrO)
  calc
    (tO : ℝ) * ram ≤ tO * twistAllowance P.f P.r P.groupOrder ℓ :=
      mul_le_mul_of_nonneg_left hram (Nat.cast_nonneg _)
    _ ≤ P.t * twistAllowance P.f P.r P.groupOrder ℓ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast htO) ha.le

end ClearingParameters

end TauCeti.ThetaLift
