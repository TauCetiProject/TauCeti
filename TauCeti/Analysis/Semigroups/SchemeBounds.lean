/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Semigroups.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import TauCeti.Analysis.Normed.Operator.PowerError
import TauCeti.Analysis.Normed.Ring.PowerPerturbation

/-!
# Error and perturbation bounds for time-stepping schemes

A time-stepping scheme for a linear evolution on a real normed space `X` is a family
`C : ℝ≥0 → X →L[ℝ] X` of bounded operators, one step operator `C τ` for each step size `τ > 0`;
after `n` steps of size `τ` it approximates the solution at time `n τ` by `C τ ^ n`. When the
exact evolution is a strongly continuous semigroup `S`, it is the stability of the scheme on a
horizon `T`, a bound `‖C τ ^ n‖ ≤ K` for `0 < τ ≤ τ₀` and `n τ ≤ T`, that controls how the
one-step errors accumulate. This file proves two quantitative consequences of such a bound.

* `TauCeti.Semigroups.norm_pow_apply_sub_le`, the global error bound: if the one-step error along
  the orbit of `x` is at most `c τ ^ (p + 1)`, that is `‖C τ (S t x) - S τ (S t x)‖ ≤ c τ ^ (p + 1)`
  for `0 < τ ≤ τ₀` and `t ≤ T`, then `‖C τ ^ n x - S (n τ) x‖ ≤ K c T τ ^ p` for `0 < τ ≤ τ₀` and
  `n τ ≤ T`. A scheme whose local error has order `p + 1` has global error of order `p`.
* `TauCeti.Semigroups.norm_add_pow_le`, perturbation: if `‖B τ‖ ≤ L τ` for `0 < τ ≤ τ₀`, then
  `‖(C τ + B τ) ^ n‖ ≤ K e^(K L T)` for `0 < τ ≤ τ₀` and `n τ ≤ T`, so a perturbation of size
  `O(τ)` keeps the powers bounded on the same range.

The exponent `p` is real; the powers `τ ^ p` are real powers of `τ > 0`.

## References

* L. N. Trefethen, *Finite Difference and Spectral Methods for Ordinary and Partial Differential
  Equations*, 1996, §4.2, Theorems 4.2 and 4.3 (stated there without proof).
* P. D. Lax and R. D. Richtmyer, *Survey of the stability of linear finite difference equations*,
  Comm. Pure Appl. Math. 9 (1956), 267–293.
-/

public section

open scoped NNReal

namespace TauCeti.Semigroups

/-- **The global error bound for a stable scheme.** Suppose the powers of the scheme `C` are bounded
by `K` for step sizes `0 < τ ≤ τ₀` and step counts with `n τ ≤ T`, and that along the orbit of `x`
under the semigroup `S` the one-step error is at most `c τ ^ (p + 1)`:
`‖C τ (S t x) - S τ (S t x)‖ ≤ c τ ^ (p + 1)` for `0 < τ ≤ τ₀` and `t ≤ T`. Then after `n` steps
with `n τ ≤ T` the error is at most `K c T τ ^ p`. -/
theorem norm_pow_apply_sub_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : StronglyContinuousSemigroup X) (C : ℝ≥0 → X →L[ℝ] X) {T τ₀ : ℝ≥0} {K c p : ℝ} {x : X}
    (hC : ∀ τ : ℝ≥0, 0 < τ → τ ≤ τ₀ → ∀ n : ℕ, (n : ℝ≥0) * τ ≤ T → ‖C τ ^ n‖ ≤ K)
    (hx : ∀ τ : ℝ≥0, 0 < τ → τ ≤ τ₀ → ∀ t : ℝ≥0, t ≤ T →
      ‖C τ (S t x) - S τ (S t x)‖ ≤ c * (τ : ℝ) ^ (p + 1))
    {τ : ℝ≥0} (hτ : 0 < τ) (hτ₀ : τ ≤ τ₀) {n : ℕ} (hn : (n : ℝ≥0) * τ ≤ T) :
    ‖(C τ ^ n) x - S ((n : ℝ≥0) * τ) x‖ ≤ K * c * T * (τ : ℝ) ^ p := by
  have hτ' : (0 : ℝ) < τ := hτ
  have hle {k : ℕ} (hk : k < n) : (k : ℝ≥0) * τ ≤ T :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) τ.coe_nonneg) hn
  -- `K ≥ ‖C τ ^ 0‖ ≥ 0` and `c τ ^ (p + 1) ≥ 0` (the one-step error at `t = 0`).
  have hK : 0 ≤ K := (norm_nonneg _).trans (hC τ hτ hτ₀ 0 (by simp))
  have hc : 0 ≤ c := by
    have h := (norm_nonneg _).trans (hx τ hτ hτ₀ 0 bot_le)
    exact nonneg_of_mul_nonneg_left h (Real.rpow_pos_of_pos hτ' _)
  have hpow : (τ : ℝ) ^ (p + 1) = (τ : ℝ) ^ p * τ := Real.rpow_add_one hτ'.ne' p
  have hnT : (n : ℝ) * τ ≤ T := by exact_mod_cast hn
  rw [S.map_natCast_mul]
  calc ‖(C τ ^ n) x - (S τ ^ n) x‖ ≤ n * (K * (c * (τ : ℝ) ^ (p + 1))) := by
        refine ContinuousLinearMap.norm_pow_apply_sub_pow_apply_le _ _ x n
          (fun k hk ↦ hC τ hτ hτ₀ k (hle hk)) fun k hk ↦ ?_
        simpa only [S.map_natCast_mul] using hx τ hτ hτ₀ _ (hle hk)
    _ = K * c * ((n : ℝ) * τ) * (τ : ℝ) ^ p := by rw [hpow]; ring
    _ ≤ K * c * T * (τ : ℝ) ^ p := by gcongr

/-- **Stability under perturbations of size `O(τ)`.** Suppose the powers of the scheme `C` are
bounded by `K` for step sizes `0 < τ ≤ τ₀` and step counts with `n τ ≤ T`, and that
`‖B τ‖ ≤ L τ` for `0 < τ ≤ τ₀`. Then `‖(C τ + B τ) ^ n‖ ≤ K e^(K L T)` on the same range. -/
theorem norm_add_pow_le {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (C B : ℝ≥0 → X →L[ℝ] X) {T τ₀ : ℝ≥0} {K L : ℝ}
    (hC : ∀ τ : ℝ≥0, 0 < τ → τ ≤ τ₀ → ∀ n : ℕ, (n : ℝ≥0) * τ ≤ T → ‖C τ ^ n‖ ≤ K)
    (hB : ∀ τ : ℝ≥0, 0 < τ → τ ≤ τ₀ → ‖B τ‖ ≤ L * τ)
    {τ : ℝ≥0} (hτ : 0 < τ) (hτ₀ : τ ≤ τ₀) {n : ℕ} (hn : (n : ℝ≥0) * τ ≤ T) :
    ‖(C τ + B τ) ^ n‖ ≤ K * Real.exp (K * L * T) := by
  have hτ' : (0 : ℝ) < τ := hτ
  have hK : 0 ≤ K := (norm_nonneg _).trans (hC τ hτ hτ₀ 0 (by simp))
  have hL : 0 ≤ L := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hB τ hτ hτ₀)) hτ'
  have hnT : (n : ℝ) * τ ≤ T := by exact_mod_cast hn
  have hpow : ‖(C τ + B τ) ^ n‖ ≤ K * (1 + K * (L * τ)) ^ n := by
    refine norm_add_pow_le_mul_one_add_mul_pow _ _ n (fun k hk ↦ hC τ hτ hτ₀ k ?_) (hB τ hτ hτ₀)
    exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) τ.coe_nonneg) hn
  -- `1 + y ≤ e ^ y` turns the discrete growth factor into an exponential in `n τ ≤ T`.
  calc ‖(C τ + B τ) ^ n‖ ≤ K * (1 + K * (L * τ)) ^ n := hpow
    _ ≤ K * Real.exp (K * (L * τ)) ^ n := by
        gcongr
        linarith [Real.add_one_le_exp (K * (L * τ))]
    _ = K * Real.exp (K * L * ((n : ℝ) * τ)) := by
        rw [← Real.exp_natCast_mul]
        congr 2
        ring
    _ ≤ K * Real.exp (K * L * T) := by gcongr

end TauCeti.Semigroups
