/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Legendre.Derivative
public import TauCeti.Analysis.SpecialFunctions.Jacobi.Legendre
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Legendre.Orthogonality
import TauCeti.RingTheory.Polynomial.ShiftedLegendre.Rodrigues

/-!
# The Christoffel–Darboux formula for the Legendre polynomials

Bonnet's recurrence `(n + 2) Pₙ₊₂ = (2n + 3) x Pₙ₊₁ − (n + 1) Pₙ` telescopes the weighted sum
`∑_{k ≤ n} (2k + 1) Pₖ(x) Pₖ(y)`: multiplied by `x − y` it is
`(n + 1)(Pₙ₊₁(x) Pₙ(y) − Pₙ(x) Pₙ₊₁(y))` (DLMF 14.18.6 at integer degree).
Evaluation at dual numbers gives the confluent form `y = x`,
`∑_{k ≤ n} (2k + 1) Pₖ(x)² = (n + 1)(Pₙ₊₁′(x) Pₙ(x) − Pₙ′(x) Pₙ₊₁(x))`.

As in `TauCeti.Analysis.SpecialFunctions.Legendre.GeneratingFunction`, `Pₙ(z)` is Mathlib's
shifted Legendre polynomial `P*ₙ = Polynomial.shiftedLegendre n` at `(1 − z)/2`, written out in
the statements; the theorem names use `legP` for it. Both identities are first proved for `P*ₙ`,
the first one evaluated in an arbitrary commutative ring and the confluent one in `ℤ[X]`. For
integer degree the Legendre function `P_n` on `ℂ \ (−∞, 1]` and the Ferrers function on
`(−1, 1)` are both this polynomial, so the complex form covers both.

## Main results

* `TauCeti.shiftedLegendre_christoffelDarboux`: the Christoffel–Darboux formula for `P*ₖ` at
  points `u`, `v` of any commutative ring.
* `TauCeti.shiftedLegendre_christoffelDarboux_confluent`: its confluent form, in `ℤ[X]`.
* `TauCeti.legP_christoffelDarboux`: DLMF 14.18.6 for `Pₖ` over fields where `2 ≠ 0`.
* `TauCeti.legP_christoffelDarboux_confluent`: the confluent form for `Pₖ` over
  nontrivially normed fields where `2 ≠ 0`.
* `Polynomial.integral_eval_mul_sum_legP_mul_legP`: the reproducing property
  `∫₋₁¹ q(x) ∑_{k ≤ n} (2k + 1) Pₖ(x) Pₖ(y) dx = 2 q(y)` for real polynomials `q` of degree at
  most `n`, from the Christoffel–Darboux formula and orthogonality.

## References

* NIST Digital Library of Mathematical Functions, 14.18.6, <https://dlmf.nist.gov/14.18>.

The induction is adapted from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>),
`DLMF/Legendre/Sums.lean` (`legendre_christoffel_6`), rewritten for Mathlib's
`Polynomial.shiftedLegendre`.
-/

public section

open Polynomial

namespace TauCeti

/-- **The Christoffel–Darboux formula** for the Legendre polynomials (DLMF 14.18.6 at integer
degree): over any field where `2 ≠ 0`,
`(x − y) ∑_{k ≤ n} (2k + 1) Pₖ(x) Pₖ(y) = (n + 1)(Pₙ₊₁(x) Pₙ(y) − Pₙ(x) Pₙ₊₁(y))`, with
`Pₖ(z) = P*ₖ((1 − z)/2)`. -/
theorem legP_christoffelDarboux {K : Type*} [Field K] [NeZero (2 : K)]
    (n : ℕ) (x y : K) :
    (x - y) * ∑ k ∈ Finset.range (n + 1),
        (2 * k + 1 : K) * ((shiftedLegendre k).map (Int.castRingHom K)).eval ((1 - x) / 2) *
          ((shiftedLegendre k).map (Int.castRingHom K)).eval ((1 - y) / 2) =
      (n + 1 : K) *
        (((shiftedLegendre (n + 1)).map (Int.castRingHom K)).eval ((1 - x) / 2) *
            ((shiftedLegendre n).map (Int.castRingHom K)).eval ((1 - y) / 2) -
          ((shiftedLegendre n).map (Int.castRingHom K)).eval ((1 - x) / 2) *
            ((shiftedLegendre (n + 1)).map (Int.castRingHom K)).eval ((1 - y) / 2)) := by
  have h := shiftedLegendre_christoffelDarboux n ((1 - x) / 2) ((1 - y) / 2)
  have hprefactor : 2 * ((1 - y) / 2 - (1 - x) / 2) = x - y := by
    field_simp
    ring
  rwa [hprefactor] at h

/-- **The confluent Christoffel–Darboux formula** for the Legendre polynomials (divide DLMF
14.18.6 by `x − y` for `x ≠ y`, then take `y → x`):
`∑_{k ≤ n} (2k + 1) Pₖ(x)² = (n + 1)(Pₙ₊₁′(x) Pₙ(x) − Pₙ′(x) Pₙ₊₁(x))`
over any nontrivially normed field where `2 ≠ 0`, with `Pₖ(z) = P*ₖ((1 − z)/2)`. -/
theorem legP_christoffelDarboux_confluent {K : Type*} [NontriviallyNormedField K] [NeZero (2 : K)]
    (n : ℕ) (x : K) :
    ∑ k ∈ Finset.range (n + 1),
        (2 * k + 1 : K) * ((shiftedLegendre k).map (Int.castRingHom K)).eval ((1 - x) / 2) ^ 2 =
      (n + 1 : K) *
        (deriv (fun z => ((shiftedLegendre (n + 1)).map (Int.castRingHom K)).eval ((1 - z) / 2))
            x * ((shiftedLegendre n).map (Int.castRingHom K)).eval ((1 - x) / 2) -
          deriv (fun z => ((shiftedLegendre n).map (Int.castRingHom K)).eval ((1 - z) / 2)) x *
            ((shiftedLegendre (n + 1)).map (Int.castRingHom K)).eval ((1 - x) / 2)) := by
  have h := congrArg (Polynomial.eval₂RingHom (Int.castRingHom K) ((1 - x) / 2))
    (shiftedLegendre_christoffelDarboux_confluent n)
  simp [Polynomial.wronskian, eval₂_finsetSum, eval₂_pow] at h
  simp only [eval₂_eq_eval_map] at h
  simp only [deriv_legP]
  apply (mul_left_injective₀ (NeZero.ne (2 : K)))
  field_simp
  linear_combination h

/-- **The reproducing property of the Legendre Christoffel–Darboux kernel**: for every real
polynomial `q` of degree at most `n` and every real `y`,
`∫₋₁¹ q(x) ∑_{k ≤ n} (2k + 1) Pₖ(x) Pₖ(y) dx = 2 q(y)`, with `Pₖ(z) = P*ₖ((1 − z)/2)`. -/
theorem _root_.Polynomial.integral_eval_mul_sum_legP_mul_legP (q : ℝ[X]) {n : ℕ}
    (hq : q.natDegree ≤ n) (y : ℝ) :
    ∫ x in (-1 : ℝ)..1, q.eval x * ∑ k ∈ Finset.range (n + 1),
        (2 * k + 1 : ℝ) * ((shiftedLegendre k).map (Int.castRingHom ℝ)).eval ((1 - x) / 2) *
          ((shiftedLegendre k).map (Int.castRingHom ℝ)).eval ((1 - y) / 2) =
      2 * q.eval y := by
  -- name the Legendre values `Pₖ(x)`
  obtain ⟨P, hP⟩ : ∃ P : ℕ → ℝ → ℝ,
      ∀ k x, ((shiftedLegendre k).map (Int.castRingHom ℝ)).eval ((1 - x) / 2) = P k x :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hPc (k : ℕ) : Continuous (P k) := by
    simp only [← funext (hP k)]
    exact (Polynomial.continuous _).comp (by fun_prop)
  have horth := Real.integral_legP_mul_legP
  have hlow := integral_eval_mul_legP_eq_zero
  have hcd (x : ℝ) := legP_christoffelDarboux (K := ℝ) n x y
  simp only [hP] at horth hlow hcd ⊢
  -- `q(x) = q(y) + (x - y) s(x)` with `deg s < n`
  set s := (q - C (q.eval y)) /ₘ (X - C y) with hs
  have hqs (x : ℝ) : q.eval x = q.eval y + (x - y) * s.eval x := by
    have h := congrArg (eval x)
      ((mul_divByMonic_eq_iff_isRoot (p := q - C (q.eval y)) (a := y)).2 (by simp))
    simp only [eval_mul, eval_sub, eval_X, eval_C] at h
    linarith
  have hsdeg : s.degree < n := by
    by_cases hp : q - C (q.eval y) = 0
    · simp [hs, hp]
    · exact (degree_divByMonic_lt _ _ hp (by simp)).trans_le ((degree_sub_le _ _).trans
        (max_le (degree_le_of_natDegree_le hq) (degree_C_le.trans (by exact_mod_cast n.zero_le))))
  have hP0 (x : ℝ) : P 0 x = 1 := by simp [← hP, shiftedLegendre_zero]
  have hS : ∫ x in (-1 : ℝ)..1, ∑ k ∈ Finset.range (n + 1), (2 * k + 1 : ℝ) * P k x * P k y =
      2 := by
    rw [intervalIntegral.integral_finsetSum fun k _ ↦
      (by fun_prop : Continuous _).intervalIntegrable _ _]
    have hk (k : ℕ) : ∫ x in (-1 : ℝ)..1, (2 * k + 1 : ℝ) * P k x * P k y =
        (2 * k + 1 : ℝ) * P k y * ∫ x in (-1 : ℝ)..1, P 0 x * P k x := by
      simp only [hP0, one_mul, ← intervalIntegral.integral_const_mul]
      congr 1 with x
      ring
    simp only [hk, horth]
    rw [Finset.sum_eq_single 0 (fun k _ hk ↦ by simp [Ne.symm hk]) (by simp)]
    norm_num [hP0]
  have hint (x : ℝ) : q.eval x * ∑ k ∈ Finset.range (n + 1), (2 * k + 1 : ℝ) * P k x * P k y =
      q.eval y * ∑ k ∈ Finset.range (n + 1), (2 * k + 1 : ℝ) * P k x * P k y +
        (n + 1) * (P n y * (s.eval x * P (n + 1) x) - P (n + 1) y * (s.eval x * P n x)) := by
    rw [hqs, add_mul, mul_assoc, mul_left_comm (x - y), hcd]
    ring
  simp only [hint]
  open intervalIntegral in
  rw [integral_add, integral_const_mul, integral_const_mul, integral_sub, integral_const_mul,
    integral_const_mul, hS, hlow s (hsdeg.trans (by exact_mod_cast n.lt_succ_self)), hlow s hsdeg]
  · ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

end TauCeti
