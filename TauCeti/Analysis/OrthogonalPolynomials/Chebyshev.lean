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

The Christoffel number at a zero `x_i` is read off from the polynomial `ℓ_i = p_n /ₘ (X - x_i)`,
which vanishes at the other zeros: the general Gauss rule
(`TauCeti.OrthogonalPolynomials.IsOrthogonalityMeasure.integral_eq_sum_christoffelNumber`)
integrates it to `w_i ℓ_i(x_i)`, and Chebyshev–Gauss quadrature
(`Polynomial.Chebyshev.integral_eval_rootMeasure_T`, from Mathlib's
`Polynomial.Chebyshev.integral_eq_sumZeroes`) integrates it to `(π / n) ℓ_i(x_i)`.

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
    (T ℝ n).roots = univ.val.map (zeros measureT n) := by
  have h := roots_multiset_prod_X_sub_C (univ.val.map (zeros measureT n))
  rw [Multiset.map_map] at h
  rw [← roots_C_mul (T ℝ n) (inv_ne_zero (pow_ne_zero (n - 1) (two_ne_zero' ℝ))),
    ← monic_measureT, isOrthogonalityMeasure_measureT.monic_eq_prod_zeros, prod_eq_multiset_prod]
  exact h

/-- **The Christoffel numbers of the Chebyshev measure** (DLMF 3.5.23): every Christoffel number of
the `n`-point Gauss quadrature rule for `measureT` is `π / n`. -/
theorem christoffelNumber_measureT (n : ℕ) (i : Fin n) :
    christoffelNumber measureT n i = π / n := by
  have hμ := isOrthogonalityMeasure_measureT
  have hn : n ≠ 0 := i.pos.ne'
  set ℓ := monic measureT n /ₘ (X - C (zeros measureT n i))
  have hℓ := hμ.eval_monic_divByMonic_zeros_ne_zero n i
  have hdeg : ℓ.natDegree < 2 * n := by
    rw [natDegree_divByMonic _ (monic_X_sub_C _), natDegree_monic, natDegree_X_sub_C]
    omega
  -- `ℓ` vanishes at every node but `zeros measureT n i`
  have hsum : ∀ f : Fin n → ℝ, ∑ j, f j * ℓ.eval (zeros measureT n j) =
      f i * ℓ.eval (zeros measureT n i) := fun f ↦ sum_eq_single i
    (fun j _ hji ↦ by rw [hμ.eval_monic_divByMonic_zeros_of_ne n hji, mul_zero]) (by simp)
  -- Gauss quadrature in the general theory, and Chebyshev–Gauss quadrature, integrate `ℓ`
  have hgauss := hμ.integral_eq_sum_christoffelNumber hdeg
  have hcheb := integral_eval_rootMeasure_T hn (P := ℓ)
    ((degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hdeg)).trans_eq (by norm_cast))
  rw [integral_rootMeasure, roots_T_real_eq_map_zeros, Multiset.card_map, card_val, card_univ,
    Fintype.card_fin, Multiset.map_map, ← sum_eq_multiset_sum,
    eq_inv_mul_iff_mul_eq₀ pi_ne_zero, hgauss] at hcheb
  simp only [Function.comp_apply] at hcheb
  rw [hsum, show ∑ j, ℓ.eval (zeros measureT n j) = ℓ.eval (zeros measureT n i) by
    simpa using hsum fun _ ↦ 1] at hcheb
  exact mul_right_cancel₀ hℓ (by rw [← hcheb]; ring)

/-- **Chebyshev–Gauss quadrature as a Gauss measure.** The `n`-point Gauss measure of the
Chebyshev measure is `π` times the root-counting measure of `Tₙ`: the Gauss nodes are the zeros of
`Tₙ`, and they carry equal weights. For `n = 0` both sides are `0`. -/
theorem gaussMeasure_measureT (n : ℕ) :
    gaussMeasure measureT n = ENNReal.ofReal π • (T ℝ n).rootMeasure := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [gaussMeasure_def, (rootMeasure_eq_zero_iff 1).2 roots_one]
  rw [gaussMeasure_def, rootMeasure_eq_inv_card_smul, roots_T_real_eq_map_zeros, Multiset.card_map,
    card_val, card_univ, Fintype.card_fin, Multiset.map_map, smul_smul, ← sum_eq_multiset_sum,
    smul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [christoffelNumber_measureT, ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_natCast, div_eq_mul_inv, Function.comp_apply]

end TauCeti.OrthogonalPolynomials
