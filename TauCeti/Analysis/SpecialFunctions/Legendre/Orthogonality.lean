/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
public import TauCeti.RingTheory.Polynomial.Jacobi.Basic
import TauCeti.Analysis.SpecialFunctions.Jacobi.Legendre
import TauCeti.Analysis.SpecialFunctions.Jacobi.Orthogonality

/-!
# Orthogonality of the Legendre polynomials

The Legendre polynomial `Pₙ(x)` is Mathlib's shifted Legendre polynomial
`Polynomial.shiftedLegendre n` evaluated at `(1 - x)/2`. The Legendre polynomials are orthogonal
on `[-1, 1]` with the norms `∫₋₁¹ Pₙ(x)² dx = 2/(2n + 1)` (DLMF 14.17.6 at `m = 0`, DLMF Table
18.3.1):

  `∫₋₁¹ Pₗ(x) Pₙ(x) dx = δₗₙ · 2/(2n + 1)`.

These results specialize Jacobi orthogonality at `α = β = 0`, using
`Polynomial.jacobi_zero_zero_eq_shiftedLegendre_comp`. At these parameters the Jacobi measure is
Lebesgue measure on `(-1, 1)` and its squared norm is `2/(2n + 1)`.

On `[0, 1]`, Mathlib's shifted polynomial is `Pₙ(1 - 2x)` by
`Polynomial.shiftedLegendre_map_eq_jacobi_comp`. This change of variable reverses the
endpoints and halves the squared norm to `1/(2n + 1)`.

## Main results

* `Polynomial.integral_eval_mul_legP_eq_zero`: `∫₋₁¹ q(x) Pₙ(x) dx = 0` for every real polynomial
  `q` of degree `< n`.
* `Polynomial.integral_eval_mul_shiftedLegendre_eq_zero`: `∫₀¹ q(x) P*ₙ(x) dx = 0` for the shifted
  Legendre polynomial `P*ₙ` and every real polynomial `q` of degree `< n`.
* `TauCeti.Real.integral_legP_mul_legP_of_ne`, `TauCeti.Real.integral_legP_mul_self`: orthogonality
  and the norms `∫₋₁¹ Pₙ(x)² dx = 2/(2n + 1)`, for real values.
* `TauCeti.Real.integral_legP_mul_legP`: the orthogonality relation with the norms, for real values.
* `Polynomial.integral_jacobi_zero_zero_mul_jacobi_zero_zero`: the same relation for
  `jacobi 0 0 n` on `[-1, 1]`.
* `Polynomial.integral_shiftedLegendre_mul_shiftedLegendre`: orthogonality on `[0, 1]` with
  squared norms `1/(2n + 1)` for `shiftedLegendre n`.
* `TauCeti.Complex.integral_legP_mul_legP`: the orthogonality relation for complex values,
  used in the rest of the Legendre theory.

In the theorem names, `legP` stands for `Pₙ(x)`, that is, for the evaluation
`((shiftedLegendre n).map (Int.castRingHom 𝕜)).eval ((1 - x) / 2)` with `𝕜 = ℝ` or `ℂ` displayed
in the statements; it is not a separate definition.

## References

* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, §15·14.
* N. N. Lebedev, *Special Functions and Their Applications*, (4.5.1)–(4.5.2).
* DLMF, *NIST Digital Library of Mathematical Functions*, 14.17.6 and Table 18.3.1.
-/

public section

open Polynomial intervalIntegral

namespace Polynomial

/-- **Orthogonality to lower degrees.** The Legendre polynomial `Pₙ` is orthogonal on `[-1, 1]` to
every real polynomial of degree `< n`. -/
theorem integral_eval_mul_legP_eq_zero (q : ℝ[X]) {n : ℕ} (hq : q.degree < n) :
    ∫ x in (-1 : ℝ)..1,
      q.eval x * ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval ((1 - x) / 2) = 0 := by
  rw [integral_of_le (by norm_num), MeasureTheory.integral_Ioc_eq_integral_Ioo]
  simpa [jacobi_zero_zero_eq_shiftedLegendre_comp, eval_comp, div_eq_mul_inv, mul_comm] using
    integral_eval_mul_jacobi_jacobiMeasure_of_degree_lt (α := 0) (β := 0)
      (by norm_num) (by norm_num) hq

/-- **Orthogonality to lower degrees on `[0, 1]`.** The shifted Legendre polynomial of degree `n` is
orthogonal on `[0, 1]` to every real polynomial of degree `< n`. -/
theorem integral_eval_mul_shiftedLegendre_eq_zero (q : ℝ[X]) {n : ℕ} (hq : q.degree < n) :
    ∫ x in (0 : ℝ)..1, q.eval x * ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval x = 0 := by
  -- Substitute `t = (1 - x) / 2` in the orthogonality of the Legendre polynomials on `[-1, 1]`.
  have hdeg : (q.comp (C (1 / 2 : ℝ) - C (1 / 2) * X)).degree < n := by
    rcases eq_or_ne q 0 with rfl | h0
    · simp
    have hL : (C (1 / 2 : ℝ) - C (1 / 2) * X).natDegree ≤ 1 := by compute_degree
    have h1 := natDegree_comp_le (p := q) (q := C (1 / 2 : ℝ) - C (1 / 2) * X)
    have h2 := (natDegree_lt_iff_degree_lt h0).2 hq
    refine degree_le_natDegree.trans_lt ?_
    exact_mod_cast h1.trans_lt (by nlinarith)
  set f : ℝ → ℝ := fun t ↦ q.eval t * ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval t
  have h : ∫ x in (-1 : ℝ)..1, f (1 / 2 - 1 / 2 * x) = 0 := by
    rw [← integral_eval_mul_legP_eq_zero _ hdeg]
    refine integral_congr fun x _ ↦ ?_
    simp only [f, eval_comp, eval_sub, eval_C, eval_mul, eval_X]
    rw [show (1 - x) / 2 = 1 / 2 - 1 / 2 * x by ring]
  have hsub := integral_comp_sub_mul (a := -1) (b := 1) f (by norm_num : (1 / 2 : ℝ) ≠ 0) (1 / 2)
  rw [h] at hsub
  norm_num at hsub
  exact hsub

end Polynomial

namespace TauCeti.Real

/-- **Orthogonality of the Legendre polynomials** (DLMF 14.17.6 at `m = 0`, DLMF Table 18.3.1):
`∫₋₁¹ Pₗ(x) Pₙ(x) dx` is `2/(2n + 1)` for `l = n` and `0` otherwise. -/
theorem integral_legP_mul_legP (l n : ℕ) :
    ∫ x in (-1 : ℝ)..1, ((shiftedLegendre l).map (Int.castRingHom ℝ)).eval ((1 - x) / 2) *
      ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval ((1 - x) / 2) =
      if l = n then 2 / (2 * (n : ℝ) + 1) else 0 := by
  have hnorm : jacobiNormSq 0 0 n = 2 / (2 * (n : ℝ) + 1) := by
    rw [jacobiNormSq_eq_div (by positivity)]
    simp [Real.Gamma_nat_eq_factorial, Nat.factorial_ne_zero]
  rw [integral_of_le (by norm_num), MeasureTheory.integral_Ioc_eq_integral_Ioo]
  simpa [jacobi_zero_zero_eq_shiftedLegendre_comp, eval_comp, div_eq_mul_inv, mul_comm,
    hnorm] using
    integral_jacobi_mul_jacobi_jacobiMeasure (α := 0) (β := 0) (by norm_num) (by norm_num) l n

/-- **Orthogonality of the Legendre polynomials**: `∫₋₁¹ Pₗ(x) Pₙ(x) dx = 0` for `l ≠ n`. -/
theorem integral_legP_mul_legP_of_ne {l n : ℕ} (hln : l ≠ n) :
    ∫ x in (-1 : ℝ)..1, ((shiftedLegendre l).map (Int.castRingHom ℝ)).eval ((1 - x) / 2) *
      ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval ((1 - x) / 2) = 0 := by
  simp [integral_legP_mul_legP, hln]

/-- **The norms of the Legendre polynomials**: `∫₋₁¹ Pₙ(x)² dx = 2/(2n + 1)`. -/
theorem integral_legP_mul_self (n : ℕ) :
    ∫ x in (-1 : ℝ)..1, ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval ((1 - x) / 2) *
      ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval ((1 - x) / 2) = 2 / (2 * (n : ℝ) + 1) := by
  simp [integral_legP_mul_legP]

end TauCeti.Real

namespace Polynomial

/-- The Jacobi polynomials with `α = β = 0` are orthogonal on `[-1, 1]` with squared norms
`2/(2n + 1)` (DLMF 14.17.6 at order zero). -/
theorem integral_jacobi_zero_zero_mul_jacobi_zero_zero (m n : ℕ) :
    ∫ x in (-1 : ℝ)..1, (jacobi (0 : ℝ) 0 m).eval x * (jacobi (0 : ℝ) 0 n).eval x =
      if m = n then 2 / (2 * (n : ℝ) + 1) else 0 := by
  simpa [jacobi_zero_zero_eq_shiftedLegendre_comp, eval_comp, div_eq_inv_mul] using
    TauCeti.Real.integral_legP_mul_legP m n

/-- The shifted Legendre polynomials are orthogonal on `[0, 1]` with squared norms
`1/(2n + 1)` (DLMF Table 18.3.1). -/
theorem integral_shiftedLegendre_mul_shiftedLegendre (m n : ℕ) :
    ∫ x in (0 : ℝ)..1, aeval x (shiftedLegendre m) * aeval x (shiftedLegendre n) =
      if m = n then 1 / (2 * (n : ℝ) + 1) else 0 := by
  simp only [← eval_map_algebraMap, RingHom.eq_intCast', shiftedLegendre_map_eq_jacobi_comp,
    eval_comp, eval_sub, eval_one, eval_mul, eval_ofNat, eval_X]
  rw [integral_comp_sub_mul
    (fun x ↦ (jacobi (0 : ℝ) 0 m).eval x * (jacobi (0 : ℝ) 0 n).eval x) two_ne_zero 1]
  norm_num [integral_jacobi_zero_zero_mul_jacobi_zero_zero, smul_eq_mul, mul_ite,
    ← mul_div_assoc]

end Polynomial

namespace TauCeti.Complex

/-- **Orthogonality of the Legendre polynomials** (DLMF 14.17.6 at `m = 0`, DLMF Table 18.3.1):
`∫₋₁¹ Pₗ(x) Pₙ(x) dx` is `2/(2n + 1)` for `l = n` and `0` otherwise, for the complex values
`Pₙ(x)`. -/
theorem integral_legP_mul_legP (l n : ℕ) :
    ∫ x in (-1 : ℝ)..1, ((shiftedLegendre l).map (Int.castRingHom ℂ)).eval ((1 - (x : ℂ)) / 2) *
      ((shiftedLegendre n).map (Int.castRingHom ℂ)).eval ((1 - (x : ℂ)) / 2) =
      if l = n then 2 / (2 * (n : ℂ) + 1) else 0 := by
  have hcast (p : ℤ[X]) (x : ℝ) :
      (p.map (Int.castRingHom ℂ)).eval ((1 - (x : ℂ)) / 2) =
        (((p.map (Int.castRingHom ℝ)).eval ((1 - x) / 2) : ℝ) : ℂ) := by
    simpa [map_map, RingHom.eq_intCast'] using
      (eval_map_apply _root_.Complex.ofRealHom (p := p.map (Int.castRingHom ℝ)) ((1 - x) / 2))
  simp_rw [hcast, ← _root_.Complex.ofReal_mul, integral_ofReal, Real.integral_legP_mul_legP]
  split_ifs <;> simp

end TauCeti.Complex
