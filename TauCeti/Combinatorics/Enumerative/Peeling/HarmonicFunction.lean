/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.KrikunFormula.Basic
import TauCeti.Data.Nat.Choose.Central

/-!
# The harmonic function of the peeling process and Budzinski's constants

The peeling process of the infinite random type I triangulation of a polygon, at the critical weight
`1 / (12√3)` per vertex, reveals one triangle at a time, and the perimeter of the unexplored region
is a Markov chain on the positive integers. This chain is a random walk killed at its first
nonpositive value and conditioned, by Doob's transform, with the function

`h(p) = 2p · C(2p, p) / 4 ^ p`,

which is harmonic for the killed walk. This file defines `h` (`TauCeti.Peeling.harmonicFunction`)
and gives its elementary properties and its relation to Budzinski's constants
`C_p = 2√3 · 3^p · p · C(2p, p)` (`TauCeti.markovConstant`), the weights in the Markov property of
these triangulations. Its harmonicity for the step law is proved in
`TauCeti.Combinatorics.Enumerative.Peeling.StepLaw`.

## Main statements

* `TauCeti.Peeling.harmonicFunction_eq_sum`: `h(p) = ∑_{q < p} C(2q, q) / 4 ^ q`. In particular `h`
  is strictly increasing (`TauCeti.Peeling.harmonicFunction_strictMono`).
* `TauCeti.markovConstant_eq`: `C_p = √3 · 12 ^ p · h(p)`.
* `TauCeti.markovConstant_eq_sum`: `C_p = 12√3 · 12 ^ (p - 1) · ∑_{q < p} C(2q, q) / 4 ^ q`, where
  `12√3` is the inverse of the critical weight. For `p = 0` both sides are `0`.

## References

* T. Budzinski, *The hyperbolic Brownian plane*, Probab. Theory Related Fields 171 (2018),
  503–541, (15) and Proposition 5.
-/

public section

open Finset

namespace TauCeti

namespace Peeling

/-- **The harmonic function of the peeling process**, `h(p) = 2p · C(2p, p) / 4 ^ p`, where `p` is
the perimeter of the unexplored region. It vanishes at `p = 0`. -/
noncomputable def harmonicFunction (p : ℕ) : ℝ := 2 * p * (2 * p).choose p / 4 ^ p

/-- Unfolding formula for `TauCeti.Peeling.harmonicFunction`. -/
theorem harmonicFunction_def (p : ℕ) :
    harmonicFunction p = 2 * p * (2 * p).choose p / 4 ^ p :=
  (rfl)

/-- The harmonic function vanishes at `p = 0`. -/
@[simp]
theorem harmonicFunction_zero : harmonicFunction 0 = 0 := by
  simp [harmonicFunction]

/-- The harmonic function is a partial sum of the normalized central binomial coefficients:
`h(p) = ∑_{q < p} C(2q, q) / 4 ^ q`. -/
theorem harmonicFunction_eq_sum (p : ℕ) :
    harmonicFunction p = ∑ q ∈ range p, ((2 * q).choose q : ℝ) / 4 ^ q := by
  simp only [harmonicFunction, ← Nat.centralBinom_eq_two_mul_choose,
    Nat.sum_range_centralBinom_div_four_pow]

/-- The increments of the harmonic function: `h(p + 1) = h(p) + C(2p, p) / 4 ^ p`. -/
theorem harmonicFunction_succ (p : ℕ) :
    harmonicFunction (p + 1) = harmonicFunction p + (2 * p).choose p / 4 ^ p := by
  simp only [harmonicFunction_eq_sum, sum_range_succ]

/-- The harmonic function is strictly increasing. -/
theorem harmonicFunction_strictMono : StrictMono harmonicFunction :=
  strictMono_nat_of_lt_succ fun p ↦ by
    have : (0 : ℝ) < (2 * p).choose p := by exact_mod_cast Nat.choose_pos (by omega)
    rw [harmonicFunction_succ]
    exact lt_add_of_pos_right _ (by positivity)

/-- The harmonic function is positive exactly at the positive perimeters. -/
@[simp]
theorem harmonicFunction_pos_iff {p : ℕ} : 0 < harmonicFunction p ↔ 0 < p := by
  simpa using harmonicFunction_strictMono.lt_iff_lt (a := 0) (b := p)

/-- The harmonic function vanishes only at `p = 0`. -/
@[simp]
theorem harmonicFunction_eq_zero_iff {p : ℕ} : harmonicFunction p = 0 ↔ p = 0 := by
  simpa using harmonicFunction_strictMono.injective.eq_iff (a := p) (b := 0)

/-- The harmonic function is nonnegative. -/
theorem harmonicFunction_nonneg (p : ℕ) : 0 ≤ harmonicFunction p := by
  simpa using harmonicFunction_strictMono.monotone p.zero_le

end Peeling

open Peeling

/-- **Budzinski's constants in terms of the harmonic function**: `C_p = √3 · 12 ^ p · h(p)`. For
`p = 0` both sides are `0`. -/
theorem markovConstant_eq (p : ℕ) : markovConstant p = √3 * 12 ^ p * harmonicFunction p := by
  have h12 : (12 : ℝ) ^ p = 3 ^ p * 4 ^ p := by rw [← mul_pow]; norm_num
  rw [markovConstant_def, harmonicFunction_def, h12]
  field_simp

/-- **Budzinski's constants as partial sums** (Budzinski, (15), at the critical weight
`1 / (12√3)`): `C_p = 12√3 · 12 ^ (p - 1) · ∑_{q < p} C(2q, q) / 4 ^ q`. For `p = 0` the exponent
`p - 1` is truncated to `0` and both sides are `0`. -/
theorem markovConstant_eq_sum (p : ℕ) :
    markovConstant p =
      12 * √3 * 12 ^ (p - 1) * ∑ q ∈ range p, ((2 * q).choose q : ℝ) / 4 ^ q := by
  rw [markovConstant_eq, harmonicFunction_eq_sum]
  cases p with
  | zero => simp
  | succ p =>
    rw [Nat.add_sub_cancel, pow_succ]
    ring

end TauCeti
