/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Peeling.HarmonicFunction

/-!
# Values of the harmonic function of the peeling process and of Budzinski's constants

The first values of `h(p) = 2p · C(2p, p) / 4 ^ p` are `1`, `3/2` and `15/8`, and those of
Budzinski's constants `C_p` are `12√3`, `216√3` and `3240√3`. At the critical weight
`r = 1 / (12√3)`, the ratio `C_{p+1} r / C_p` is `(1 / √3) h(p+1) / h(p)`. The factor `12 ^ p` in
`C_p = √3 · 12 ^ p · h(p)` matters: for `p ≥ 1`, `h` in place of `C` does not satisfy this
relation.
-/

public section

open Finset

namespace TauCeti.Examples.Peeling

open TauCeti.Peeling

/-- The first values of the harmonic function. -/
example : harmonicFunction 1 = 1 ∧ harmonicFunction 2 = 3 / 2 ∧ harmonicFunction 3 = 15 / 8 := by
  norm_num [harmonicFunction_def, Nat.choose]

/-- The value `h(3)` as a partial sum of the normalized central binomial coefficients. -/
example : harmonicFunction 3 = 1 + 2 / 4 + 6 / 16 := by
  norm_num [harmonicFunction_eq_sum, sum_range_succ, Nat.choose]

/-- The first of Budzinski's constants is the inverse of the critical weight `1 / (12√3)`. -/
example : markovConstant 1 = 12 * √3 := by
  simp [markovConstant_eq_sum]

/-- The second and third of Budzinski's constants. -/
example : markovConstant 2 = 216 * √3 ∧ markovConstant 3 = 3240 * √3 := by
  constructor <;> norm_num [markovConstant_def, Nat.choose] <;> ring

/-- The ratio of successive constants, multiplied by the critical weight `1 / (12√3)`, is `1 / √3`
times the ratio of successive values of the harmonic function. For `p = 0` both sides are `0`, by
division by `0`. -/
example (p : ℕ) : markovConstant (p + 1) * (12 * √3)⁻¹ / markovConstant p =
    (√3)⁻¹ * (harmonicFunction (p + 1) / harmonicFunction p) := by
  rw [markovConstant_eq, markovConstant_eq, pow_succ]
  field_simp

/-- For `p ≥ 1`, the harmonic function in place of Budzinski's constants does not satisfy the
previous relation: the left-hand side is `12` times too small. -/
example {p : ℕ} (hp : 0 < p) : harmonicFunction (p + 1) * (12 * √3)⁻¹ / harmonicFunction p ≠
    (√3)⁻¹ * (harmonicFunction (p + 1) / harmonicFunction p) := by
  have h : 0 < harmonicFunction p := harmonicFunction_pos_iff.2 hp
  have h' : 0 < harmonicFunction (p + 1) := harmonicFunction_pos_iff.2 p.succ_pos
  have hdiv : harmonicFunction (p + 1) * (12 * √3)⁻¹ / harmonicFunction p =
      (√3)⁻¹ * (harmonicFunction (p + 1) / harmonicFunction p) / 12 := by
    field_simp
  rw [hdiv]
  exact (div_lt_self (by positivity) (by norm_num)).ne

end TauCeti.Examples.Peeling
