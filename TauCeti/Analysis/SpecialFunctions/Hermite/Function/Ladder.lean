/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Basic
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic
import TauCeti.RingTheory.Polynomial.ThreeTermRecurrence

/-!
# Ladder relations for the Hermite functions

This file adds the **ladder relations** to the Hermite function object API
(`TauCeti.hermiteFunction`, `ψₙ(x) = Hₙ(x√2) exp(-x²/2) / √(n!√π)`).

The two relations expose how the position operator `x·` and the derivative `d/dx` shift the Hermite
index:

* `TauCeti.mul_hermiteFunction` — `x·ψₙ = √((n+1)/2)·ψ_{n+1} + √(n/2)·ψ_{n-1}`;
* `TauCeti.hasDerivAt_hermiteFunction` (and its `deriv` form `TauCeti.deriv_hermiteFunction`) —
  `ψₙ' = √(n/2)·ψ_{n-1} - √((n+1)/2)·ψ_{n+1}`.

Adding and subtracting them yields the annihilation/creation identities for the ladder operators
`a = (x + d/dx)/√2` and `a† = (x - d/dx)/√2`:

* `TauCeti.mul_add_deriv_hermiteFunction` — `x·ψₙ + ψₙ' = √(2n)·ψ_{n-1}` (the annihilation
  identity, `a ψₙ = √n ψ_{n-1}`);
* `TauCeti.mul_sub_deriv_hermiteFunction` — `x·ψₙ - ψₙ' = √(2(n+1))·ψ_{n+1}` (the creation
  identity, `a† ψₙ = √(n+1) ψ_{n+1}`).

All four relations are stated purely pointwise, with no integration involved; the Schwartz-space
ladder operators `TauCeti.hermiteAnnihilationCLM` and `TauCeti.hermiteCreationCLM` reuse them.

The `n = 0` boundary is covered by the `√(n/2) = 0` coefficient, which annihilates the (Nat-clamped)
`ψ_{n-1}` term, so the relations hold uniformly for all `n : ℕ`.

Summed over `k < n`, the position relation telescopes to the **Christoffel–Darboux formula**
`TauCeti.sub_mul_sum_hermiteFunction_mul`:
`(x - y) ∑_{k<n} ψₖ(x) ψₖ(y) = √(n/2) (ψₙ(x) ψ_{n-1}(y) - ψ_{n-1}(x) ψₙ(y))`.
Eliminating `ψ_{n+1}` through the creation identity writes the kernel `∑_{k≤n} ψₖ(x) ψₖ(y)` through
`ψₙ` and its derivative alone (`TauCeti.two_mul_sub_mul_sum_range_succ_hermiteFunction_mul`):
`2 (x - y) ∑_{k≤n} ψₖ(x) ψₖ(y) = (x - y) ψₙ(x) ψₙ(y) + ψₙ(x) ψₙ'(y) - ψₙ'(x) ψₙ(y)`.
Summed over `k < n` as well, the derivative relation telescopes along the diagonal
(`TauCeti.hasDerivAt_sum_hermiteFunction_add_mul`):
`d/dz ∑_{k<n} ψₖ(x + z) ψₖ(y + z) = -√(n/2) (ψ_{n-1}(x + z) ψₙ(y + z) + ψₙ(x + z) ψ_{n-1}(y + z))`.
-/

public section

namespace TauCeti

open Polynomial

/-- The Hermite normalization `√(n!·√π)` at successor index: `√((n+1)!·√π) = √(n+1)·√(n!·√π)`. -/
private lemma normFactor_succ (n : ℕ) :
    Real.sqrt (((n + 1).factorial : ℝ) * Real.sqrt Real.pi)
      = Real.sqrt (n + 1) * Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi) := by
  rw [← Real.sqrt_mul (by positivity)]
  congr 1
  rw [Nat.factorial_succ]
  push_cast
  ring

/-- `√4 = 2`, used to split the square factor out of `√(2k)`. -/
private lemma sqrt_four : Real.sqrt 4 = 2 := by
  calc
    Real.sqrt 4 = Real.sqrt (2 ^ 2 : ℝ) := by norm_num
    _ = 2 := Real.sqrt_sq (by norm_num)

/-- `2·√(k/2) = √(2k)`: the coefficient identity behind the ladder-operator normalizations.
Regroup `2·k = 4·(k/2)` so the square factor `√4 = 2` splits off `√(k/2)`. -/
private lemma two_mul_sqrt_half (k : ℝ) : 2 * Real.sqrt (k / 2) = Real.sqrt (2 * k) :=
  calc 2 * Real.sqrt (k / 2)
      = Real.sqrt 4 * Real.sqrt (k / 2) := by rw [sqrt_four]
    _ = Real.sqrt (4 * (k / 2)) := (Real.sqrt_mul (by norm_num) _).symm
    _ = Real.sqrt (2 * k) := by congr 1; ring

/-- `√(1/2)·√2 = 1`: the coefficient collapsing the `n = 0` boundary of the ladder relations, where
the `√((n+1)/2) = √(1/2)` prefactor meets the `√2` from the `x√2` argument of `H₀`. -/
private lemma sqrt_half_mul_sqrt_two : Real.sqrt (1 / 2) * Real.sqrt 2 = 1 := by
  calc
    Real.sqrt (1 / 2) * Real.sqrt 2 = Real.sqrt ((1 : ℝ) / 2 * 2) :=
      (Real.sqrt_mul (by norm_num) _).symm
    _ = Real.sqrt 1 := by norm_num
    _ = 1 := Real.sqrt_one

/-- The Gaussian-weighted derivative factor produces the lower Hermite mode:
`H'ₙ(x√2)·√2·e^{-x²/2} / √(n!√π) = √(2n)·ψ_{n-1}(x)`. This isolates the normalization bookkeeping
that the derivative ladder relation shares with nothing else: it turns the `d/dx` of the polynomial
part into a clean multiple of `ψ_{n-1}`, so `hasDerivAt_hermiteFunction` reduces to
`mul_hermiteFunction` by pure algebra. At `n = 0` both sides vanish. -/
private lemma sqrt_two_mul_aeval_derivative_hermite (n : ℕ) (x : ℝ) :
    aeval (x * Real.sqrt 2) (derivative (hermite n)) * Real.sqrt 2 * Real.exp (-(x ^ 2 / 2))
        / Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi)
      = Real.sqrt (2 * (n : ℝ)) * hermiteFunction (n - 1) x := by
  rw [Polynomial.derivative_hermite, map_mul, map_natCast]
  rcases n with _ | m
  · simp
  · simp only [Nat.add_sub_cancel]
    rw [hermiteFunction_def, normFactor_succ]
    set e := Real.exp (-((x : ℝ) ^ 2 / 2))
    set N := Real.sqrt ((m.factorial : ℝ) * Real.sqrt Real.pi)
    have hN0 : N ≠ 0 := (sqrt_factorial_mul_sqrt_pi_pos m).ne'
    have hsm1 : Real.sqrt ((m : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsq : Real.sqrt ((m : ℝ) + 1) * Real.sqrt ((m : ℝ) + 1) = (m : ℝ) + 1 :=
      Real.mul_self_sqrt (by positivity)
    have hmul2 : Real.sqrt (2 * ((m : ℝ) + 1)) = Real.sqrt 2 * Real.sqrt ((m : ℝ) + 1) :=
      Real.sqrt_mul (by norm_num) _
    push_cast
    rw [hmul2]
    field_simp
    linear_combination (-(e * aeval (x * Real.sqrt 2) (hermite m))) * hsq

/-- **Position ladder relation.** Multiplying `ψₙ` by `x` mixes the neighbouring modes:
`x·ψₙ = √((n+1)/2)·ψ_{n+1} + √(n/2)·ψ_{n-1}`. -/
@[grind =]
theorem mul_hermiteFunction (n : ℕ) (x : ℝ) :
    x * hermiteFunction n x =
      Real.sqrt (((n : ℝ) + 1) / 2) * hermiteFunction (n + 1) x
        + Real.sqrt ((n : ℝ) / 2) * hermiteFunction (n - 1) x := by
  rcases n with _ | m
  · -- `n = 0`: the `√(n/2)` term drops out and the prefactor `√(1/2)·√2` collapses to `1`
    simp only [Nat.cast_zero, zero_add, Nat.zero_sub, hermiteFunction_one, zero_div,
      Real.sqrt_zero, zero_mul, add_zero]
    linear_combination (-(x * hermiteFunction 0 x)) * sqrt_half_mul_sqrt_two
  · -- successor case: reduce to the recurrence `√2·x·Hₘ₊₁ = Hₘ₊₂ + (m+1)·Hₘ`
    -- the evaluated three-term recurrence `Polynomial.aeval_hermite_add_two`
    -- (`H_{m+2} = X·H_{m+1} - (m+1)·Hₘ`), rearranged to isolate the `(x√2)·H_{m+1}` term
    have hrec : (x * Real.sqrt 2) * aeval (x * Real.sqrt 2) (hermite (m + 1)) =
        aeval (x * Real.sqrt 2) (hermite (m + 1 + 1))
          + ((m : ℝ) + 1) * aeval (x * Real.sqrt 2) (hermite m) := by
      linear_combination -aeval_hermite_add_two (x * Real.sqrt 2) m
    simp only [Nat.add_sub_cancel]
    rw [hermiteFunction_def, hermiteFunction_def, hermiteFunction_def,
      Real.sqrt_div (by positivity), Real.sqrt_div (by positivity)]
    simp only [normFactor_succ]
    set e := Real.exp (-((x : ℝ) ^ 2 / 2))
    set N := Real.sqrt ((m.factorial : ℝ) * Real.sqrt Real.pi)
    have hN0 : N ≠ 0 := (sqrt_factorial_mul_sqrt_pi_pos m).ne'
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsm1 : Real.sqrt ((m : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have _ : Real.sqrt ((m : ℝ) + 1 + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsq : Real.sqrt (1 + (m : ℝ)) * Real.sqrt (1 + (m : ℝ)) = 1 + (m : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    field_simp
    ring_nf
    ring_nf at hrec
    push_cast
    linear_combination e * hrec - e * aeval (x * Real.sqrt 2) (hermite m) * hsq

/-- **Derivative ladder relation.** Differentiating `ψₙ` mixes the neighbouring modes:
`ψₙ' = √(n/2)·ψ_{n-1} - √((n+1)/2)·ψ_{n+1}`. -/
theorem hasDerivAt_hermiteFunction (n : ℕ) (x : ℝ) :
    HasDerivAt (hermiteFunction n)
      (Real.sqrt ((n : ℝ) / 2) * hermiteFunction (n - 1) x
        - Real.sqrt (((n : ℝ) + 1) / 2) * hermiteFunction (n + 1) x) x := by
  have hP : HasDerivAt (fun x : ℝ => aeval (x * Real.sqrt 2) (hermite n))
      (aeval (x * Real.sqrt 2) (derivative (hermite n)) * Real.sqrt 2) x := by
    have h := (Polynomial.hasDerivAt_aeval (hermite n) (x * Real.sqrt 2)).comp x
      ((hasDerivAt_id x).mul_const (Real.sqrt 2))
    simpa only [Function.comp_def, one_mul, id_eq] using h
  have hE : HasDerivAt (fun x : ℝ => Real.exp (-(x ^ 2 / 2)))
      (-x * Real.exp (-(x ^ 2 / 2))) x := by
    simpa only [mul_comm] using hasDerivAt_exp_neg_sq_div_two x
  -- The derivative value from the product rule is `√2·H'ₙ(x√2)·e/N - x·ψₙ`. The first term is the
  -- lower mode `√(2n)·ψ_{n-1}` (`sqrt_two_mul_aeval_derivative_hermite`) and `x·ψₙ` is the position
  -- relation (`mul_hermiteFunction`), so the whole collapses to the claimed combination by algebra,
  -- using `√(2n) = 2·√(n/2)` (`two_mul_sqrt_half`).
  have key :
      (aeval (x * Real.sqrt 2) (derivative (hermite n)) * Real.sqrt 2 * Real.exp (-(x ^ 2 / 2))
          + aeval (x * Real.sqrt 2) (hermite n) * (-x * Real.exp (-(x ^ 2 / 2))))
          / Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi)
        = Real.sqrt ((n : ℝ) / 2) * hermiteFunction (n - 1) x
          - Real.sqrt (((n : ℝ) + 1) / 2) * hermiteFunction (n + 1) x := by
    have henv := sqrt_two_mul_aeval_derivative_hermite n x
    have hψ := hermiteFunction_def n x
    have h2 := two_mul_sqrt_half (n : ℝ)
    linear_combination henv + x * hψ - mul_hermiteFunction n x - hermiteFunction (n - 1) x * h2
  have hfun : hermiteFunction n
      = fun x => aeval (x * Real.sqrt 2) (hermite n) * Real.exp (-(x ^ 2 / 2))
          / Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi) := by
    funext y; exact hermiteFunction_def n y
  rw [hfun]
  exact key ▸ (hP.mul hE).div_const (Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi))

/-- The `deriv` form of `hasDerivAt_hermiteFunction`. -/
@[simp, grind =]
theorem deriv_hermiteFunction (n : ℕ) (x : ℝ) :
    deriv (hermiteFunction n) x =
      Real.sqrt ((n : ℝ) / 2) * hermiteFunction (n - 1) x
        - Real.sqrt (((n : ℝ) + 1) / 2) * hermiteFunction (n + 1) x :=
  (hasDerivAt_hermiteFunction n x).deriv

/-- **Annihilation identity.** The combination `x·ψₙ + ψₙ' = √(2n)·ψ_{n-1}`; this is the ladder
operator `a = (x + d/dx)/√2` acting as `a ψₙ = √n·ψ_{n-1}`. -/
@[grind =]
theorem mul_add_deriv_hermiteFunction (n : ℕ) (x : ℝ) :
    x * hermiteFunction n x + deriv (hermiteFunction n) x
      = Real.sqrt (2 * (n : ℝ)) * hermiteFunction (n - 1) x := by
  rw [mul_hermiteFunction, deriv_hermiteFunction, ← two_mul_sqrt_half (n : ℝ)]
  ring

/-- **Creation identity.** The combination `x·ψₙ - ψₙ' = √(2(n+1))·ψ_{n+1}`; this is the ladder
operator `a† = (x - d/dx)/√2` acting as `a† ψₙ = √(n+1)·ψ_{n+1}`. -/
@[grind =]
theorem mul_sub_deriv_hermiteFunction (n : ℕ) (x : ℝ) :
    x * hermiteFunction n x - deriv (hermiteFunction n) x
      = Real.sqrt (2 * ((n : ℝ) + 1)) * hermiteFunction (n + 1) x := by
  rw [mul_hermiteFunction, deriv_hermiteFunction, ← two_mul_sqrt_half ((n : ℝ) + 1)]
  ring

/-- **The Christoffel–Darboux formula for the Hermite functions** (Anderson–Guionnet–Zeitouni,
Lemma 3.2.7): `(x - y) ∑_{k<n} ψₖ(x) ψₖ(y) = √(n / 2) (ψₙ(x) ψ_{n-1}(y) - ψ_{n-1}(x) ψₙ(y))`. -/
theorem sub_mul_sum_hermiteFunction_mul (n : ℕ) (x y : ℝ) :
    (x - y) * ∑ k ∈ Finset.range n, hermiteFunction k x * hermiteFunction k y =
      Real.sqrt ((n : ℝ) / 2) * (hermiteFunction n x * hermiteFunction (n - 1) y -
        hermiteFunction (n - 1) x * hermiteFunction n y) := by
  rcases n with _ | n
  · simp
  have h := christoffelDarboux_of_recurrence hermiteFunction (fun k ↦ Real.sqrt ((k : ℝ) / 2))
    (fun _ ↦ 0) (fun _ ↦ 1) (by simp)
    (fun k z ↦ by push_cast; linear_combination -mul_hermiteFunction k z) n x y
  simpa using h

/-- **The Christoffel–Darboux formula through one Hermite function and its derivative**:
`2 (x - y) ∑_{k≤n} ψₖ(x) ψₖ(y) = (x - y) ψₙ(x) ψₙ(y) + ψₙ(x) ψₙ'(y) - ψₙ'(x) ψₙ(y)`. The
Wronskian-type numerator is the form whose local behaviour the ordinary differential equation of
`ψₙ` controls. -/
theorem two_mul_sub_mul_sum_range_succ_hermiteFunction_mul (n : ℕ) (x y : ℝ) :
    2 * ((x - y) * ∑ k ∈ Finset.range (n + 1), hermiteFunction k x * hermiteFunction k y) =
      (x - y) * hermiteFunction n x * hermiteFunction n y +
        hermiteFunction n x * deriv (hermiteFunction n) y -
          deriv (hermiteFunction n) x * hermiteFunction n y := by
  have hc (z : ℝ) : 2 * (Real.sqrt (((n + 1 : ℕ) : ℝ) / 2) * hermiteFunction (n + 1) z) =
      z * hermiteFunction n z - deriv (hermiteFunction n) z := by
    rw [mul_sub_deriv_hermiteFunction, ← two_mul_sqrt_half, Nat.cast_add_one]
    ring
  rw [sub_mul_sum_hermiteFunction_mul, Nat.add_sub_cancel]
  linear_combination hermiteFunction n y * hc x - hermiteFunction n x * hc y

/-- **Derivative of the Hermite kernel along the diagonal.** The derivative of
`z ↦ ∑_{k<n} ψₖ(x + z) ψₖ(y + z)` telescopes by the ladder relation
`TauCeti.hasDerivAt_hermiteFunction` to
`-√(n/2) (ψₙ₋₁(x + z) ψₙ(y + z) + ψₙ(x + z) ψₙ₋₁(y + z))`. -/
theorem hasDerivAt_sum_hermiteFunction_add_mul (n : ℕ) (x y z : ℝ) :
    HasDerivAt
      (fun z => ∑ k ∈ Finset.range n, hermiteFunction k (x + z) * hermiteFunction k (y + z))
      (-(Real.sqrt ((n : ℝ) / 2) * (hermiteFunction (n - 1) (x + z) * hermiteFunction n (y + z) +
        hermiteFunction n (x + z) * hermiteFunction (n - 1) (y + z)))) z := by
  have hd (k : ℕ) := ((hasDerivAt_hermiteFunction k (x + z)).comp_const_add x z).mul
    ((hasDerivAt_hermiteFunction k (y + z)).comp_const_add y z)
  refine (HasDerivAt.fun_sum fun k _ => hd k).congr_deriv ?_
  set T : ℕ → ℝ := fun k => Real.sqrt ((k : ℝ) / 2) * (hermiteFunction (k - 1) (x + z) *
    hermiteFunction k (y + z) + hermiteFunction k (x + z) * hermiteFunction (k - 1) (y + z))
  have hT (k : ℕ) : (Real.sqrt ((k : ℝ) / 2) * hermiteFunction (k - 1) (x + z) -
      Real.sqrt (((k : ℝ) + 1) / 2) * hermiteFunction (k + 1) (x + z)) * hermiteFunction k (y + z) +
      hermiteFunction k (x + z) * (Real.sqrt ((k : ℝ) / 2) * hermiteFunction (k - 1) (y + z) -
      Real.sqrt (((k : ℝ) + 1) / 2) * hermiteFunction (k + 1) (y + z)) = T k - T (k + 1) := by
    simp only [T, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring
  rw [Finset.sum_congr rfl fun k _ => hT k, Finset.sum_range_sub']
  simp [T]

end TauCeti
