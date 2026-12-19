/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Algebra.Polynomial.Taylor
import TauCeti.Algebra.Polynomial.AlgebraMap
import TauCeti.NumberTheory.Padics.PadicInt.Basic

/-!
# Exact distances in Hensel's lemma

For a polynomial evaluated on the p-adic integers, `Polynomial.norm_aeval_sub_eq_of_lt` gives
the exact change in its value when the step is smaller than the norm of the derivative.
Using Mathlib's `hensels_lemma`, `Polynomial.hensels_lemma_with_dist` then recovers the distance
to the unique root from the residual at any point in the Hensel disc. At an integer point `a` of
an integer polynomial `F`, the Hensel hypothesis `‖F(a)‖ < ‖F′(a)‖²` is a finite check on the two
integers `F(a)` and `F′(a)` (`Polynomial.norm_aeval_intCast_lt_sq_iff`).

See B. M. M. de Weger, *Algorithms for Diophantine Equations* (1989), §2.5.
-/

public section

open Polynomial
namespace Polynomial

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommSemiring R] [Algebra R ℤ_[p]]

/-- For a step of norm strictly less than the derivative norm at `a`, the change in the value of
`F` has norm exactly the derivative norm times the step size. -/
theorem norm_aeval_sub_eq_of_lt (F : R[X]) {a b : ℤ_[p]}
    (h : ‖b - a‖ < ‖F.derivative.aeval a‖) :
    ‖F.aeval b - F.aeval a‖ = ‖F.derivative.aeval a‖ * ‖b - a‖ := by
  obtain ⟨c, hc⟩ :=
    (F.map (algebraMap R ℤ_[p])).exists_mul_sq_add_linear_part_eq_eval_add a (b - a)
  simp only [derivative_map, eval_map_algebraMap, add_sub_cancel] at hc
  have hfactor :
      F.aeval b - F.aeval a = (c * (b - a) + F.derivative.aeval a) * (b - a) := by
    rw [← hc]
    ring
  have hsmall : ‖c * (b - a)‖ < ‖F.derivative.aeval a‖ :=
    (calc
      ‖c * (b - a)‖ = ‖c‖ * ‖b - a‖ := norm_mul _ _
      _ ≤ ‖b - a‖ := mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans_lt h
  rw [hfactor, norm_mul, PadicInt.norm_add_eq_max_of_ne hsmall.ne, max_eq_right hsmall.le]

/-- Under the Hensel hypothesis at `a`, the derivative has constant norm throughout the open
Hensel disc, and the distance from each point `b` in the disc to its unique root is the norm of
the residual at `b` divided by the derivative norm at `a`. In particular, comparing this
quotient to a power of `p⁻¹` gives a precision bound even when the residual is zero. -/
theorem hensels_lemma_with_dist (F : R[X]) {a : ℤ_[p]}
    (h : ‖F.aeval a‖ < ‖F.derivative.aeval a‖ ^ 2) :
    ∃ z : ℤ_[p], F.aeval z = 0 ∧ ‖z - a‖ < ‖F.derivative.aeval a‖ ∧
      (∀ b : ℤ_[p], F.aeval b = 0 → ‖b - a‖ < ‖F.derivative.aeval a‖ → b = z) ∧
      ∀ b : ℤ_[p], ‖b - a‖ < ‖F.derivative.aeval a‖ →
        ‖F.derivative.aeval b‖ = ‖F.derivative.aeval a‖ ∧
          ‖z - b‖ = ‖F.aeval b‖ / ‖F.derivative.aeval a‖ := by
  obtain ⟨z, hz, hza, hderiv, huniq⟩ := hensels_lemma h
  refine ⟨z, hz, hza, huniq, fun b hb => ⟨?_, ?_⟩⟩
  · have hdiff : ‖F.derivative.aeval b - F.derivative.aeval a‖ < ‖F.derivative.aeval a‖ :=
      (padic_polynomial_dist F.derivative b a).trans_lt hb
    calc
      ‖F.derivative.aeval b‖ =
          ‖(F.derivative.aeval b - F.derivative.aeval a) + F.derivative.aeval a‖ := by
        rw [sub_add_cancel]
      _ = ‖F.derivative.aeval a‖ := by
        rw [PadicInt.norm_add_eq_max_of_ne hdiff.ne, max_eq_right hdiff.le]
  · have hclose : ‖b - z‖ < ‖F.derivative.aeval z‖ := by
      rw [hderiv]
      calc
        ‖b - z‖ = ‖(b - a) + (a - z)‖ := by rw [sub_add_sub_cancel]
        _ ≤ max ‖b - a‖ ‖a - z‖ := PadicInt.nonarchimedean _ _
        _ < ‖F.derivative.aeval a‖ := max_lt hb (by rwa [norm_sub_rev a z])
    have heq : ‖F.aeval b‖ = ‖F.derivative.aeval a‖ * ‖b - z‖ := by
      simpa only [hz, sub_zero, hderiv] using
        norm_aeval_sub_eq_of_lt F hclose
    have hpos : 0 < ‖F.derivative.aeval a‖ := (norm_nonneg _).trans_lt hza
    rw [norm_sub_rev z b, eq_div_iff hpos.ne', mul_comm, ← heq]

/-- **The Hensel check at an integer.** For an integer polynomial `F` and an integer `a`, the
hypothesis `‖F(a)‖ < ‖F′(a)‖²` of Hensel's lemma in `ℤ_[p]` holds exactly when `F′(a) ≠ 0` and
either `F(a) = 0` or `2 · v_p(F′(a)) < v_p(F(a))`. The case `F(a) = 0` is separate because
Mathlib's totalized `padicValInt p 0` is `0`. -/
theorem norm_aeval_intCast_lt_sq_iff (F : ℤ[X]) (a : ℤ) :
    ‖aeval (a : ℤ_[p]) F‖ < ‖aeval (a : ℤ_[p]) F.derivative‖ ^ 2 ↔
      F.derivative.eval a ≠ 0 ∧
        (F.eval a = 0 ∨ 2 * padicValInt p (F.derivative.eval a) < padicValInt p (F.eval a)) := by
  simp only [aeval_intCast_eq_algebraMap_eval, eq_intCast, Int.cast_id]
  generalize F.derivative.eval a = n
  generalize F.eval a = m
  have h := padicValRat.pow (p := p) (n : ℚ) (k := 2)
  rw [← Int.cast_pow, padicValRat.of_int, padicValRat.of_int] at h
  rw [← norm_pow, ← Int.cast_pow, PadicInt.norm_intCast_lt_norm_intCast_iff,
    pow_ne_zero_iff two_ne_zero, show padicValInt p (n ^ 2) = 2 * padicValInt p n by
      exact_mod_cast h]

end Polynomial
