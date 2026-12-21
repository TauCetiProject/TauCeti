/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.PowerSeries.Expand
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.PowerSeries.Expand

/-!
# Expanding a rational power series congruent to `1` modulo `p`

Let `S` be a rational power series with a `p`-integral lift `T ∈ ℤ_[p]⟦X⟧` reducing to `1`
modulo `p`. Then `S(X ^ p)` lifts to `T(X ^ p)`, which also reduces to `1`, so every coefficient
of `S(X ^ p) - S` is divisible by `p`. This is the divisibility behind the Fricke image of the
level-`p` form `V₁ f - p ^ k · V_p f` attached to a level-one form `f` congruent to `1`
(`TauCeti/NumberTheory/ModularForms/LevelOne/FrickeCongruence.lean`).

## Main results

* `PowerSeries.norm_coeff_C_zpow_mul_expand_sub_le`: every coefficient of
  `p ^ j · (S(X ^ p) - S)` has `p`-adic norm at most `p ^ (-(j + 1))`.
-/

public section

namespace PowerSeries

variable {p : ℕ} [Fact p.Prime]

/-- If the rational power series `S` has a `p`-integral lift `T` reducing to `1`, every
coefficient of `p ^ j · (S(X ^ p) - S)` has `p`-adic norm at most `p ^ (-(j + 1))`: the difference
`S(X ^ p) - S` lifts to `T(X ^ p) - T`, which reduces to `1 - 1 = 0`. -/
theorem norm_coeff_C_zpow_mul_expand_sub_le {S : ℚ⟦X⟧} {T : ℤ_[p]⟦X⟧}
    (hT : S.map (Rat.castHom ℚ_[p]) = T.map (algebraMap ℤ_[p] ℚ_[p]))
    (h1 : T.map PadicInt.toZMod = 1) (j : ℤ) (n : ℕ) :
    ‖((C ((p : ℚ) ^ j) * (S.expand p (Fact.out : p.Prime).ne_zero - S)).coeff n : ℚ_[p])‖ ≤
      (p : ℝ) ^ (-(j + 1)) := by
  have hp0 := (Fact.out : p.Prime).ne_zero
  set D := T.expand p hp0 - T
  have hc : ((S.expand p hp0 - S).coeff n : ℚ_[p]) = (D.coeff n : ℚ_[p]) := by
    have hD : (S.expand p hp0 - S).map (Rat.castHom ℚ_[p]) = D.map (algebraMap ℤ_[p] ℚ_[p]) := by
      simp [D, hT]
    simpa [coeff_expand, apply_ite] using congrArg (coeff n) hD
  have hDn : ‖D.coeff n‖ ≤ (p : ℝ)⁻¹ := PadicInt.norm_le_inv_of_toZMod_eq_zero <| by
    simpa only [coeff_map, map_zero] using congrArg (coeff n)
      (map_expand_sub_self_eq_zero p hp0 (h1.trans (map_one (C (R := ZMod p))).symm))
  rw [coeff_C_mul]
  push_cast
  rw [hc, norm_mul, Padic.norm_p_zpow, neg_add, zpow_add₀ (Nat.cast_ne_zero.mpr hp0),
    zpow_neg_one]
  exact mul_le_mul_of_nonneg_left hDn (zpow_nonneg (Nat.cast_nonneg p) _)

end PowerSeries
