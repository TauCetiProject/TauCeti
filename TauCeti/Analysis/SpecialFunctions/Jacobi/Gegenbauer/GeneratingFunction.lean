/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.RingTheory.Polynomial.Jacobi.Gegenbauer.GeneratingFunction
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# The generating function of the Gegenbauer polynomials

For every real `λ`, and for `|t| ≤ 1` and `|z| < 1`,

`∑_l C_l^{(λ)}(t) zˡ = (1 - 2tz + z²)^{-λ}`.

By `Polynomial.eval_gegenbauer_eq_sum_antidiagonal`, when `2t = w + w'` and `w w' = 1`, the
series is the product of two binomial series. For complex
numbers with `|wz| < 1` and `|w'z| < 1` both binomial series converge absolutely at `z`, and their
Cauchy product is the series above. For real `t` with `|t| ≤ 1` one takes `|w| = |w'| = 1`.

## Main results

* `Polynomial.hasSum_gegenbauer_cpow`: the generating function for complex `λ`, `t` and `z`.
* `Polynomial.hasSum_gegenbauer`: the generating function on the real disc.

## References

* NIST *Digital Library of Mathematical Functions*, formulas 18.5.11 and 18.12.4.
* N. Ja. Vilenkin, A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2,
  §9.3.7 (1).

The factorization and the Cauchy product of the two binomial series generalize, from the exponent
`-1/2` to `-λ`, an argument for the Legendre polynomials (now in
`TauCeti/Analysis/SpecialFunctions/Legendre/GeneratingFunction.lean` as the case `λ = 1/2`), adapted
from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/Legendre/GeneratingPolynomials.lean`.
-/

public section

open Finset

namespace Polynomial

/-- **Generating function of the Gegenbauer polynomials, complex form**: if `w + w' = 2t` and
`w w' = 1`, then `∑_l C_l^{(λ)}(t) zˡ = (1 - 2tz + z²)^{-λ}`, with the principal power, for
`|wz| < 1` and `|w'z| < 1`. -/
theorem hasSum_gegenbauer_cpow (lam : ℂ) {t w w' z : ℂ} (ht : w + w' = 2 * t) (hw : w * w' = 1)
    (h : ‖w * z‖ < 1) (h' : ‖w' * z‖ < 1) :
    HasSum (fun l : ℕ ↦ (gegenbauer lam l).eval t * z ^ l)
      ((1 - 2 * t * z + z ^ 2) ^ (-lam)) := by
  have hs := TauCeti.hasSum_multichoose_mul_pow_cpow_neg_of_norm_lt_one (r := lam) h
  have hs' := TauCeti.hasSum_multichoose_mul_pow_cpow_neg_of_norm_lt_one (r := lam) h'
  have hre {u : ℂ} (hu : ‖u‖ < 1) : 0 < (1 - u).re :=
    TauCeti.re_pos_of_norm_sub_one_lt_one (by simpa [sub_sub_cancel_left] using hu)
  have hprod : 1 - 2 * t * z + z ^ 2 = (1 - w * z) * (1 - w' * z) := by
    linear_combination z * ht - z ^ 2 * hw
  rw [hprod, TauCeti.mul_cpow_of_re_pos (hre h) (hre h'), ← hs.tsum_eq, ← hs'.tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs.summable.norm hs'.summable.norm]
  refine (summable_norm_sum_mul_antidiagonal_of_summable_norm hs.summable.norm
    hs'.summable.norm).of_norm.hasSum.congr_fun fun l ↦ ?_
  rw [eval_gegenbauer_eq_sum_antidiagonal lam ht hw, sum_mul]
  refine sum_congr rfl fun ij hij ↦ ?_
  rw [← mem_antidiagonal.mp hij]
  ring

/-- **Generating function of the Gegenbauer polynomials on the disc** (DLMF 18.12.4): for every
real `λ`, and for `|t| ≤ 1` and `|z| < 1`, `∑_l C_l^{(λ)}(t) zˡ = (1 - 2tz + z²)^{-λ}`. -/
theorem hasSum_gegenbauer (lam : ℝ) {t z : ℝ} (ht : |t| ≤ 1) (hz : |z| < 1) :
    HasSum (fun l : ℕ ↦ (gegenbauer lam l).eval t * z ^ l)
      ((1 - 2 * t * z + z ^ 2) ^ (-lam)) := by
  -- `w = t + i √(1 - t²)` has modulus `1` and real part `t`.
  set w : ℂ := ⟨t, √(1 - t ^ 2)⟩
  have hnorm : ‖w‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, ← pow_two, ← pow_two, Real.sq_sqrt_one_sub_sq ht,
      add_sub_cancel, Real.sqrt_one]
  have hlt {u : ℂ} (hu : ‖u‖ = 1) : ‖u * z‖ < 1 := by
    rwa [norm_mul, hu, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hbase : 0 ≤ 1 - 2 * t * z + z ^ 2 := by
    nlinarith [sq_nonneg (t - z), (sq_le_one_iff_abs_le_one t).mpr ht]
  have h := hasSum_gegenbauer_cpow (lam : ℂ) (t := t) (w := w) (w' := star w) (z := z)
    (by simp [Complex.add_conj, w]) (by simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm])
    (hlt hnorm) (hlt (by rw [norm_star, hnorm]))
  rw [← Complex.hasSum_ofReal, Complex.ofReal_cpow hbase]
  push_cast
  refine h.congr_fun fun l ↦ ?_
  simpa using congrArg (· * (z : ℂ) ^ l)
    (eval_map_apply Complex.ofRealHom (p := gegenbauer lam l) t).symm

end Polynomial
