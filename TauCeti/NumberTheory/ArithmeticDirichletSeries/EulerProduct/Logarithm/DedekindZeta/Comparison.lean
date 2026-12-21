/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.BoundedCoefficients
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.DedekindZeta.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.Basic

/-!
# Euler products compared with the Dedekind zeta function

On the half-plane of absolute convergence, the logarithm of the modulus of an Euler product
with local coefficients of modulus at most one is bounded in absolute value by the logarithm
of the Dedekind zeta function on the real axis; with
`TauCeti.log_dedekindZeta_re_le_two_rpow_mul_finrank` this gives exponential decay in the real
part, in particular for unitary ideal L-series.

## Main results

* `TauCeti.abs_log_norm_primeEulerProduct_le_log_dedekindZeta_re`: `|log ‖P(a, s)‖| ≤ log ζ_K(Re s)`
  for `‖a‖ ≤ 1` and `Re s > 1`.
* `TauCeti.UnitaryIdealWeight.abs_log_norm_LSeries_le_log_dedekindZeta_re`: the same for unitary
  ideal L-series.

## Provenance

The comparison follows `New.abs_log_mass_ratio_sub_le` in
`grh/src/Lib/SiegelWeil/OneVector/SiegelClassSum.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at `72fead1` (Apache 2.0).
-/

public section

open Complex IsDedekindDomain NumberField

namespace TauCeti

variable {K : Type*} [Field K] [NumberField K]

/-- The Dedekind zeta function bounds the absolute logarithm of the modulus of any Euler
product with coefficients of modulus at most one, on the half-plane `Re s > 1`. -/
theorem abs_log_norm_primeEulerProduct_le_log_dedekindZeta_re
    {a : HeightOneSpectrum (𝓞 K) → ℂ} (ha : ∀ P, ‖a P‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    |Real.log ‖primeEulerProduct a s‖| ≤ Real.log (dedekindZeta K s.re).re := by
  have hsum := Complex.hasSum_re (summable_neg_log_one_sub_div_absNorm_cpow ha hs).hasSum
  have hB := summable_neg_log_one_sub_absNorm_rpow (K := K) hs
  have hlocal (P : HeightOneSpectrum (𝓞 K)) :
      |(-log (1 - a P / (Ideal.absNorm P.asIdeal : ℂ) ^ s)).re| ≤
        -Real.log (1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-s.re)) := by
    have hz := norm_div_absNorm_cpow_le_rpow_neg (𝔭 := P) (s := s)
      ((ha P).trans_eq (Real.rpow_zero _).symm) (add_zero _).le
    have hr := P.absNorm_rpow_neg_le_half hs.le
    refine (abs_re_le_norm _).trans ?_
    rw [norm_neg]
    exact (norm_log_one_sub_le_neg_log_one_sub_norm (hz.trans_lt (by linarith))).trans
      (neg_le_neg (Real.log_le_log (by linarith) (by linarith)))
  rw [primeEulerProduct_eq_exp ha hs, norm_exp, Real.log_exp,
    log_dedekindZeta_re_eq_tsum_neg_log_one_sub hs, ← hsum.tsum_eq]
  refine abs_le.mpr ⟨?_, ?_⟩
  · rw [← tsum_neg]
    exact hB.neg.tsum_le_tsum (fun P ↦ (abs_le.mp (hlocal P)).1) hsum.summable
  · exact hsum.summable.tsum_le_tsum (fun P ↦ (abs_le.mp (hlocal P)).2) hB

namespace UnitaryIdealWeight

/-- The logarithm of the modulus of a unitary ideal L-series is bounded in absolute value by
`log ζ_K(Re s)` on `Re s > 1`. -/
theorem abs_log_norm_LSeries_le_log_dedekindZeta_re (χ : UnitaryIdealWeight K) {s : ℂ}
    (hs : 1 < s.re) :
    |Real.log ‖LSeries (normCoeff K χ.toIdealArithmeticFunction) s‖| ≤
      Real.log (dedekindZeta K s.re).re := by
  have hχ (P : HeightOneSpectrum (𝓞 K)) : ‖χ.val P.asIdeal‖ ≤ 1 := χ.norm_le_one _
  have hsum := summable_idealTerm_of_unitary_of_one_lt_re χ hs
  rw [χ.toIdealArithmeticFunction_eq_val] at hsum ⊢
  rw [← χ.val.exp_tsum_neg_log_one_sub_eq_LSeries hsum, ← primeEulerProduct_eq_exp hχ hs]
  exact abs_log_norm_primeEulerProduct_le_log_dedekindZeta_re hχ hs

end UnitaryIdealWeight

end TauCeti
