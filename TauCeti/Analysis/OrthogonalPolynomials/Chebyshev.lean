/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
public import TauCeti.Analysis.OrthogonalPolynomials.GaussQuadrature
public import TauCeti.Analysis.Polynomial.RootMeasure
import TauCeti.Analysis.OrthogonalPolynomials.Jacobi
import TauCeti.Analysis.SpecialFunctions.Jacobi.Chebyshev
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Arcsine.Zeros
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Measure
import TauCeti.NumericalAnalysis.Quadrature.Interpolatory

/-!
# The Chebyshev polynomials as an orthogonal system, and Chebyshev–Gauss quadrature

The Chebyshev measure `Polynomial.Chebyshev.measureT`, of density `1 / √(1 - x²)` on `(-1, 1)`,
is an orthogonality measure, and the Chebyshev polynomials `Tₙ` are an orthogonal system for it.
This places Chebyshev–Gauss quadrature inside the general theory of
`TauCeti.OrthogonalPolynomials`: the nodes `zeros measureT n` are the zeros of `Tₙ`, and every
Christoffel number of the `n`-point rule is `π / n`. Equivalently, the `n`-point Gauss measure of
`measureT` is `π` times the root-counting measure `Polynomial.rootMeasure` of `Tₙ`: for the
Chebyshev weight, Gauss quadrature gives every zero the same weight.

## Main results

* `TauCeti.OrthogonalPolynomials.isOrthogonalityMeasure_measureT`: `measureT` is an
  orthogonality measure.
* `TauCeti.OrthogonalPolynomials.isOrthogonal_T`: the Chebyshev polynomials `Tₙ` are an orthogonal
  system for it.
* `TauCeti.OrthogonalPolynomials.monic_measureT`: the monic orthogonal polynomials of `measureT`
  are `Tₙ / 2ⁿ⁻¹`.
* `TauCeti.OrthogonalPolynomials.roots_T_real_eq_map_zeros`: the zeros of `Tₙ` are the indexed
  zeros `zeros measureT n i` of the general theory.
* `TauCeti.OrthogonalPolynomials.christoffelNumber_measureT`: the Christoffel numbers of
  `measureT` are all `π / n`.
* `TauCeti.OrthogonalPolynomials.gaussMeasure_measureT`: the `n`-point Gauss measure of
  `measureT` is `π • rootMeasure (T ℝ n)`.

## Implementation notes

Gauss quadrature in the general theory
(`TauCeti.OrthogonalPolynomials.IsOrthogonalityMeasure.integral_eq_sum_christoffelNumber`) and
Chebyshev–Gauss quadrature (`Polynomial.Chebyshev.integral_eval_rootMeasure_T`, the root-measure
form of Mathlib's `Polynomial.Chebyshev.integral_eq_sumZeroes`) are both exact, at the same `n`
distinct nodes, for every polynomial of degree less than `n`. Such weights are unique
(`TauCeti.interpWeight_eq_of_forall_integral_eq_sum`), so the Christoffel numbers are the
Chebyshev weights `π / n`.

## References

* *NIST Digital Library of Mathematical Functions*, §3.5(v) (the Gauss–Chebyshev formula) and
  18.2.37 (the Christoffel numbers).
* G. Szegő, *Orthogonal Polynomials*, AMS Colloquium Publications 23, 4th ed., 1975, §3.4
  (mechanical quadrature).
-/

public section

open MeasureTheory Polynomial Real Finset
open Polynomial.Chebyshev (T measureT T_ne_zero natDegree_T leadingCoeff_T
  integral_eval_rootMeasure_T)

namespace TauCeti.OrthogonalPolynomials

/-- The Chebyshev measure `dx / √(1 - x²)` on `(-1, 1)` is an orthogonality measure. -/
theorem isOrthogonalityMeasure_measureT : IsOrthogonalityMeasure measureT :=
  jacobiMeasure_neg_half_neg_half_eq_measureT ▸
    isOrthogonalityMeasure_jacobiMeasure (by norm_num) (by norm_num)

/-- The Chebyshev polynomials `Tₙ` are an orthogonal system for the Chebyshev measure. -/
theorem isOrthogonal_T : IsOrthogonal measureT fun n : ℕ ↦ T ℝ n where
  natDegree_eq n := by rw [natDegree_T, Int.natAbs_natCast]
  ne_zero n := T_ne_zero ℝ n
  pairing_eq_zero m n hmn := by
    simp [pairing_def, integral_eval_T_real_mul_eval_T_real_measureT_eq_ite, hmn]

/-- **The monic Chebyshev polynomials.** The monic orthogonal polynomials of the Chebyshev measure
are `monic measureT n = Tₙ / 2ⁿ⁻¹`; for `n = 0` both sides are `1`. -/
theorem monic_measureT (n : ℕ) : monic measureT n = C ((2 : ℝ) ^ (n - 1))⁻¹ * T ℝ n := by
  have hμ := isOrthogonalityMeasure_measureT
  have h := isOrthogonal_T.eq_C_leadingCoeff_mul_monic hμ.integrable_pow
    (hμ.natCast_le_encard_support n)
  simp only [leadingCoeff_T, Int.natAbs_natCast] at h
  rw [h, ← mul_assoc, ← C_mul, inv_mul_cancel₀ (by positivity), C_1, one_mul]

/-- The zeros of `Tₙ`, with multiplicity, are the indexed zeros `zeros measureT n i` of the
monic orthogonal polynomials of the Chebyshev measure. -/
theorem roots_T_real_eq_map_zeros (n : ℕ) :
    (T ℝ n).roots = univ.val.map (zeros measureT n) :=
  isOrthogonal_T.roots_eq_map_zeros isOrthogonalityMeasure_measureT n

/-- Chebyshev–Gauss quadrature at the indexed zeros: for `n ≠ 0`, the rule with the equal weights
`π / n` at the nodes `zeros measureT n j` integrates every polynomial of degree less than `2 n`
exactly. -/
private theorem integral_eval_measureT_eq_sum {n : ℕ} (hn : n ≠ 0) {q : ℝ[X]}
    (hq : q.natDegree < 2 * n) :
    ∫ x, q.eval x ∂measureT = ∑ j, π / n * q.eval (zeros measureT n j) := by
  have h := integral_eval_rootMeasure_T hn (P := q)
    ((degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hq)).trans_eq (by norm_cast))
  rw [integral_rootMeasure, roots_T_real_eq_map_zeros, eq_inv_mul_iff_mul_eq₀ pi_ne_zero] at h
  simp only [Multiset.card_map, card_val, card_univ, Fintype.card_fin, Multiset.map_map,
    Function.comp_def, sum_map_val] at h
  rw [← h, ← mul_sum]
  ring

/-- **The Christoffel numbers of the Chebyshev measure** (DLMF 3.5.23): every Christoffel number of
the `n`-point Gauss quadrature rule for `measureT` is `π / n`. -/
@[simp]
theorem christoffelNumber_measureT (n : ℕ) (i : Fin n) :
    christoffelNumber measureT n i = π / n := by
  have hμ := isOrthogonalityMeasure_measureT
  have hdeg {q : ℝ[X]} (hq : q.natDegree < Fintype.card (Fin n)) : q.natDegree < 2 * n := by
    rw [Fintype.card_fin] at hq
    omega
  -- both rules are exact below degree `n` at the same nodes, so they have the same weights
  rw [← interpWeight_eq_of_forall_integral_eq_sum (hμ.zeros_injective n)
      (fun q hq ↦ hμ.integral_eq_sum_christoffelNumber (hdeg hq)),
    interpWeight_eq_of_forall_integral_eq_sum (hμ.zeros_injective n)
      (fun q hq ↦ integral_eval_measureT_eq_sum i.pos.ne' (hdeg hq))]

/-- **Chebyshev–Gauss quadrature as a Gauss measure.** The `n`-point Gauss measure of the
Chebyshev measure is `π` times the root-counting measure of `Tₙ`: the Gauss nodes are the zeros of
`Tₙ`, and they carry equal weights. For `n = 0` both sides are `0`. -/
theorem gaussMeasure_measureT (n : ℕ) :
    gaussMeasure measureT n = ENNReal.ofReal π • (T ℝ n).rootMeasure := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [gaussMeasure_def, (rootMeasure_eq_zero_iff 1).2 roots_one]
  simp only [gaussMeasure_def, christoffelNumber_measureT, rootMeasure_eq_inv_card_smul,
    roots_T_real_eq_map_zeros, Multiset.card_map, card_val, card_univ, Fintype.card_fin,
    Multiset.map_map, Function.comp_def, sum_map_val, smul_sum, smul_smul]
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, div_eq_mul_inv]

end TauCeti.OrthogonalPolynomials
