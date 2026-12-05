/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Legendre.GeneratingFunction
import TauCeti.RingTheory.Polynomial.ShiftedLegendre.Rodrigues

/-!
# Orthogonality of the Legendre polynomials

The Legendre polynomial `Pₙ(x)` is Mathlib's shifted Legendre polynomial
`Polynomial.shiftedLegendre n` evaluated at `(1 - x)/2`. The Legendre polynomials are orthogonal
on `[-1, 1]` with the norms `∫₋₁¹ Pₙ(x)² dx = 2/(2n + 1)` (DLMF 14.17.6 at `m = 0`, DLMF Table
18.3.1):

  `∫₋₁¹ Pₗ(x) Pₙ(x) dx = δₗₙ · 2/(2n + 1)`.

Orthogonality comes from Rodrigues' formula `(d/dx)ⁿ (x² - 1)ⁿ = 2ⁿ n! Pₙ(x)`: integrating by parts
`n` times moves the derivatives onto the other factor, the boundary terms vanishing because
`(x² - 1)ⁿ` has zeros of order `n` at `±1`, so `Pₙ` is orthogonal to every polynomial of degree
`< n`. The norms then follow from Bonnet's recurrence `(n + 2) Pₙ₊₂ = (2n + 3) x Pₙ₊₁ - (n + 1) Pₙ`,
which gives `(2n + 5) ∫ Pₙ₊₂² = (2n + 3) ∫ Pₙ₊₁²`.

## Main results

* `Polynomial.integral_eval_mul_eval_iterate_derivative`: `n`-fold integration by parts for
  polynomials, `∫ₐᵇ p · w⁽ⁿ⁾ = (-1)ⁿ ∫ₐᵇ p⁽ⁿ⁾ · w` when `w, …, w⁽ⁿ⁻¹⁾` vanish at `a` and `b`.
* `Polynomial.integral_eval_mul_shiftedLegendre_eq_zero`: `∫₋₁¹ q(x) Pₙ(x) dx = 0` for every real
  polynomial `q` of degree `< n`.
* `Real.integral_legP_mul_legP_of_ne`, `Real.integral_legP_mul_self`: orthogonality and the norms
  `∫₋₁¹ Pₙ(x)² dx = 2/(2n + 1)`, for real values.
* `Real.integral_legP_mul_legP`: the orthogonality relation with the norms, for real values.
* `Complex.legP_ofReal`: the complex Legendre polynomial at a real point is the real one.
* `Complex.integral_legP_mul_legP`: the orthogonality relation for the complex values `Pₙ(x)`
  used in the rest of the Legendre theory.

In the theorem names, `legP` stands for `Pₙ(x)`, that is, for the evaluation
`((shiftedLegendre n).map (Int.castRingHom 𝕜)).eval ((1 - x) / 2)` with `𝕜 = ℝ` or `ℂ` displayed
in the statements; it is not a separate definition.

## Attribution

The computation of the norms from Bonnet's recurrence is adapted from lean-DLMF
(https://github.com/bjbraams/lean-DLMF), `DLMF/OrthogonalPolynomials/Integrals/HermiteNorms.lean`
(`legendre_orthogonality`), rewritten for Mathlib's `Polynomial.shiftedLegendre`; the
orthogonality there comes from the general Jacobi orthogonality, here from Rodrigues' formula.

## References

* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, §15·14.
* N. N. Lebedev, *Special Functions and Their Applications*, (4.5.1)–(4.5.2).
* DLMF, *NIST Digital Library of Mathematical Functions*, 14.17.6 and Table 18.3.1.
-/

public section

open Polynomial intervalIntegral

open scoped Nat

namespace Polynomial

/-- **Iterated integration by parts for polynomials.** If `w` and its derivatives of order `< k`
vanish at `a` and at `b`, then `∫ₐᵇ p · w⁽ᵏ⁾ = (-1)ᵏ ∫ₐᵇ p⁽ᵏ⁾ · w` for every real polynomial `p`. -/
theorem integral_eval_mul_eval_iterate_derivative {a b : ℝ} (p w : ℝ[X]) {k : ℕ}
    (ha : ∀ j < k, (derivative^[j] w).eval a = 0) (hb : ∀ j < k, (derivative^[j] w).eval b = 0) :
    ∫ x in a..b, p.eval x * (derivative^[k] w).eval x =
      (-1) ^ k * ∫ x in a..b, (derivative^[k] p).eval x * w.eval x := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    have hibp := integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
      (fun x _ => Polynomial.hasDerivAt p x)
      (fun x _ => Polynomial.hasDerivAt (derivative^[k] w) x)
      ((Polynomial.continuous (derivative p)).intervalIntegrable _ _)
      ((Polynomial.continuous (derivative (derivative^[k] w))).intervalIntegrable _ _)
    rw [Function.iterate_succ_apply', hibp, ha k k.lt_succ_self, hb k k.lt_succ_self,
      ih _ (fun j hj => ha j (hj.trans k.lt_succ_self))
        (fun j hj => hb j (hj.trans k.lt_succ_self)),
      ← Function.iterate_succ_apply, pow_succ]
    ring

/-- The Legendre polynomial `Pₙ(x)` is `(2ⁿ n!)⁻¹ (d/dx)ⁿ (x² - 1)ⁿ` (Rodrigues' formula, read as
an identity of real functions). -/
private theorem eval_shiftedLegendre_eq_iterate_derivative (n : ℕ) (x : ℝ) :
    ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval ((1 - x) / 2) =
      (2 ^ n * n ! : ℝ)⁻¹ * (derivative^[n] ((X ^ 2 - 1 : ℝ[X]) ^ n)).eval x := by
  rw [iterate_derivative_X_sq_sub_one_pow, eval_mul, eval_C, eval_comp, inv_mul_cancel_left₀
    (by positivity)]
  simp [invOf_eq_inv, div_eq_inv_mul]

/-- **Orthogonality to lower degrees.** The Legendre polynomial `Pₙ` is orthogonal on `[-1, 1]` to
every real polynomial of degree `< n`. -/
theorem integral_eval_mul_shiftedLegendre_eq_zero {n : ℕ} {q : ℝ[X]} (hq : q.natDegree < n) :
    ∫ x in (-1 : ℝ)..1,
      q.eval x * ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval ((1 - x) / 2) = 0 := by
  simp_rw [eval_shiftedLegendre_eq_iterate_derivative, mul_left_comm (q.eval _), integral_const_mul]
  rw [integral_eval_mul_eval_iterate_derivative q _
    (fun j hj => isRoot_iterate_derivative_X_sq_sub_one_pow hj (by norm_num))
    (fun j hj => isRoot_iterate_derivative_X_sq_sub_one_pow hj (by norm_num)),
    iterate_derivative_eq_zero hq]
  simp

end Polynomial

namespace Complex

/-- The complex Legendre polynomial `Pₙ(x)` at a real point `x` is the real number `Pₙ(x)`. -/
theorem legP_ofReal (n : ℕ) (x : ℝ) :
    ((shiftedLegendre n).map (Int.castRingHom ℂ)).eval ((1 - (x : ℂ)) / 2) =
      ((((shiftedLegendre n).map (Int.castRingHom ℝ)).eval ((1 - x) / 2) : ℝ) : ℂ) := by
  have hmap : (shiftedLegendre n).map (Int.castRingHom ℂ) =
      ((shiftedLegendre n).map (Int.castRingHom ℝ)).map ofRealHom := by
    rw [Polynomial.map_map]
    congr 1
  rw [hmap, eval_map, show (1 - (x : ℂ)) / 2 = ofRealHom ((1 - x) / 2) by simp,
    eval₂_at_apply, ofRealHom_eq_coe]

end Complex

namespace Real

/-- **Orthogonality of the Legendre polynomials**: `∫₋₁¹ Pₗ(x) Pₙ(x) dx = 0` for `l ≠ n`. -/
theorem integral_legP_mul_legP_of_ne {l n : ℕ} (hln : l ≠ n) :
    ∫ x in (-1 : ℝ)..1, ((shiftedLegendre l).map (Int.castRingHom ℝ)).eval ((1 - x) / 2) *
      ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval ((1 - x) / 2) = 0 := by
  wlog h : l < n generalizing l n
  · rw [← this hln.symm (by omega)]
    exact integral_congr fun x _ => mul_comm _ _
  -- `Pₗ` is a polynomial of degree `l < n`
  have hdeg : (((shiftedLegendre l).map (Int.castRingHom ℝ)).comp
      (C 2⁻¹ * (1 - X))).natDegree = l := by
    have h1 : (C (2⁻¹ : ℝ) * (1 - X)).natDegree = 1 := by compute_degree!
    rw [natDegree_comp, natDegree_map_eq_of_injective (RingHom.injective_int _),
      natDegree_shiftedLegendre, h1, mul_one]
  simpa [div_eq_inv_mul] using integral_eval_mul_shiftedLegendre_eq_zero (hdeg.trans_lt h)

/-- Bonnet's recurrence integrated against `Pⱼ` on `[-1, 1]`. -/
private theorem integral_legP_succ_succ_mul (i j : ℕ) :
    let P : ℕ → ℝ → ℝ := fun k x => ((shiftedLegendre k).map (Int.castRingHom ℝ)).eval ((1 - x) / 2)
    ((i : ℝ) + 2) * ∫ x in (-1 : ℝ)..1, P (i + 2) x * P j x =
      (2 * i + 3) * (∫ x in (-1 : ℝ)..1, x * P (i + 1) x * P j x) -
        ((i : ℝ) + 1) * ∫ x in (-1 : ℝ)..1, P i x * P j x := by
  intro P
  have hcont (k : ℕ) : Continuous (P k) := (Polynomial.continuous _).comp (by fun_prop)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (by exact (((continuous_id.mul (hcont (i + 1))).mul (hcont j)).const_mul _
      |>.intervalIntegrable _ _)) (by exact (((hcont i).mul (hcont j)).const_mul _
      |>.intervalIntegrable _ _))]
  refine integral_congr fun x _ => ?_
  -- Bonnet's recurrence for the real values
  have h := Complex.legP_succ_succ i x
  simp only [Complex.legP_ofReal] at h
  have h' : ((i : ℝ) + 2) * P (i + 2) x =
      (2 * i + 3) * x * P (i + 1) x - ((i : ℝ) + 1) * P i x := by
    exact_mod_cast h
  linear_combination P j x * h'

/-- **The norms of the Legendre polynomials**: `∫₋₁¹ Pₙ(x)² dx = 2/(2n + 1)`. -/
theorem integral_legP_mul_self (n : ℕ) :
    ∫ x in (-1 : ℝ)..1, ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval ((1 - x) / 2) *
      ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval ((1 - x) / 2) = 2 / (2 * (n : ℝ) + 1) := by
  set P : ℕ → ℝ → ℝ := fun i x => ((shiftedLegendre i).map (Int.castRingHom ℝ)).eval ((1 - x) / 2)
  suffices h : ∀ i : ℕ, (2 * (i : ℝ) + 1) * ∫ x in (-1 : ℝ)..1, P i x * P i x = 2 by
    rw [eq_div_iff (by positivity), mul_comm]
    exact h n
  intro i
  induction i using Nat.twoStepInduction with
  | zero => norm_num [P]
  | one =>
    have hP1 (x : ℝ) : P 1 x * P 1 x = x ^ 2 := by
      simp only [P, shiftedLegendre_one]
      simp
      ring
    simp_rw [hP1, integral_pow]
    norm_num
  | more i _ hi =>
    have h₁ := integral_legP_succ_succ_mul i (i + 2)
    have h₂ := integral_legP_succ_succ_mul (i + 1) (i + 1)
    simp only at h₁ h₂
    rw [integral_legP_mul_legP_of_ne (by omega : i ≠ i + 2)] at h₁
    rw [integral_legP_mul_legP_of_ne (by omega : i + 1 + 2 ≠ i + 1)] at h₂
    have hsym : ∫ x in (-1 : ℝ)..1, x * P (i + 1 + 1) x * P (i + 1) x =
        ∫ x in (-1 : ℝ)..1, x * P (i + 1) x * P (i + 2) x :=
      integral_congr fun x _ => by ring
    rw [hsym] at h₂
    push_cast at hi h₁ h₂ ⊢
    have h : ((i : ℝ) + 2) * ((2 * ((i : ℝ) + 2) + 1) *
        (∫ x in (-1 : ℝ)..1, P (i + 2) x * P (i + 2) x) - 2) = 0 := by
      linear_combination (2 * (i : ℝ) + 5) * h₁ - (2 * (i : ℝ) + 3) * h₂ + ((i : ℝ) + 2) * hi
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h (by positivity)
    · linear_combination h

/-- **Orthogonality of the Legendre polynomials** (DLMF 14.17.6 at `m = 0`, DLMF Table 18.3.1):
`∫₋₁¹ Pₗ(x) Pₙ(x) dx` is `2/(2n + 1)` for `l = n` and `0` otherwise. -/
theorem integral_legP_mul_legP (l n : ℕ) :
    ∫ x in (-1 : ℝ)..1, ((shiftedLegendre l).map (Int.castRingHom ℝ)).eval ((1 - x) / 2) *
      ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval ((1 - x) / 2) =
      if l = n then 2 / (2 * (n : ℝ) + 1) else 0 := by
  split_ifs with hln
  · rw [hln, integral_legP_mul_self]
  · exact integral_legP_mul_legP_of_ne hln

end Real

namespace Complex

/-- **Orthogonality of the Legendre polynomials** (DLMF 14.17.6 at `m = 0`, DLMF Table 18.3.1):
`∫₋₁¹ Pₗ(x) Pₙ(x) dx` is `2/(2n + 1)` for `l = n` and `0` otherwise, for the complex values
`Pₙ(x)`. -/
theorem integral_legP_mul_legP (l n : ℕ) :
    ∫ x in (-1 : ℝ)..1, ((shiftedLegendre l).map (Int.castRingHom ℂ)).eval ((1 - (x : ℂ)) / 2) *
      ((shiftedLegendre n).map (Int.castRingHom ℂ)).eval ((1 - (x : ℂ)) / 2) =
      if l = n then 2 / (2 * (n : ℂ) + 1) else 0 := by
  simp_rw [legP_ofReal, ← ofReal_mul, integral_ofReal, Real.integral_legP_mul_legP]
  split_ifs <;> push_cast <;> rfl

end Complex
