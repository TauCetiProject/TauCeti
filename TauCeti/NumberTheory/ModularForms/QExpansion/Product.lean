/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
import TauCeti.Analysis.Complex.Taylor.InfiniteProd

/-!
# `q`-expansions of infinite products of monomial factors

Let `K` be a subring of `ℂ`, let `c n ∈ K` be bounded and let `n ≤ e n`. The infinite product
`P(x) = ∏_{n ≥ 0} (1 - c n * x ^ e n)` is analytic at `0` with Taylor coefficients in `K`
(`TauCeti.analyticAt_tprod_one_sub_mul_pow`,
`TauCeti.iteratedDeriv_tprod_one_sub_mul_pow_div_factorial_mem`). Pulled back along the
`q`-parameter `q = exp (2πiτ / h)`, `P` therefore has an analytic cusp function, and its
`q`-expansion has its coefficients in `K`.

Products of this shape are the `q`-expansions of eta products and Siegel functions, with `c n`
roots of unity. This is how one shows that such a product has Fourier coefficients in a
cyclotomic field, or in its ring of integers.

## Main results

* `TauCeti.UpperHalfPlane.analyticAt_cuspFunction_tprod_one_sub_mul_qParam_pow`: the function
  `τ ↦ P(q)` on the upper half-plane has an analytic cusp function.
* `TauCeti.UpperHalfPlane.qExpansion_tprod_one_sub_mul_qParam_pow_coeff_mem`: its `q`-expansion
  has its coefficients in `K`.
* `TauCeti.UpperHalfPlane.map_qExpansion_tprod_one_sub_mul_qParam_pow`: a coefficient map
  replaces the coefficients of the factors, provided both sequences are bounded.
-/

public section

open UpperHalfPlane

namespace TauCeti

variable {K : Subring ℂ} {c : ℕ → ℂ} {e : ℕ → ℕ} {B : ℝ}

namespace UpperHalfPlane

local notation "𝕢" => Function.Periodic.qParam

variable {h : ℝ}

/-- **The product `∏ (1 - c n * q ^ e n)` in the `q`-parameter has an analytic cusp function**,
when `c` is bounded and `n ≤ e n`. -/
theorem analyticAt_cuspFunction_tprod_one_sub_mul_qParam_pow (h : ℝ)
    (hc : ∀ n, ‖c n‖ ≤ B) (he : ∀ n, n ≤ e n) :
    AnalyticAt ℂ (cuspFunction h fun τ : ℍ ↦ ∏' n, (1 - c n * 𝕢 h τ ^ e n)) 0 :=
  analyticAt_cuspFunction_comp_qParam h (analyticAt_tprod_one_sub_mul_pow hc he)

/-- **The `q`-expansion of `∏ (1 - c n * q ^ e n)` has its coefficients in `K`** when every
`c n` lies in the subring `K` of `ℂ`, `c` is bounded and `n ≤ e n`. -/
theorem qExpansion_tprod_one_sub_mul_qParam_pow_coeff_mem (hh : 0 < h)
    (hcK : ∀ n, c n ∈ K) (hc : ∀ n, ‖c n‖ ≤ B) (he : ∀ n, n ≤ e n) (k : ℕ) :
    (qExpansion h fun τ : ℍ ↦ ∏' n, (1 - c n * 𝕢 h τ ^ e n)).coeff k ∈ K := by
  have hP := analyticAt_tprod_one_sub_mul_pow hc he
  rw [qExpansion_comp_qParam hh hP, hP.coeff_taylorSeries_eq_iteratedDeriv_div]
  exact iteratedDeriv_tprod_one_sub_mul_pow_div_factorial_mem hcK hc he k

/-- Applying a complex field embedding to the coefficients of a monomial product's
`q`-expansion replaces the factor coefficients by their images. No continuity of the embedding
is required: each Taylor coefficient is determined by a finite partial product. -/
theorem map_qExpansion_tprod_one_sub_mul_qParam_pow {σ : ℂ →+* ℂ} (hh : 0 < h)
    (hc : ∀ n, ‖c n‖ ≤ B) {B' : ℝ} (hc' : ∀ n, ‖σ (c n)‖ ≤ B')
    (he : ∀ n, n ≤ e n) :
    PowerSeries.map σ (qExpansion h fun τ : ℍ ↦ ∏' n, (1 - c n * 𝕢 h τ ^ e n)) =
      qExpansion h (fun τ : ℍ ↦ ∏' n, (1 - σ (c n) * 𝕢 h τ ^ e n)) := by
  have hP := analyticAt_tprod_one_sub_mul_pow hc he
  have hP' := analyticAt_tprod_one_sub_mul_pow hc' he
  ext k
  rw [PowerSeries.coeff_map, qExpansion_comp_qParam hh hP, qExpansion_comp_qParam hh hP',
    hP.coeff_taylorSeries_eq_iteratedDeriv_div, hP'.coeff_taylorSeries_eq_iteratedDeriv_div]
  exact map_iteratedDeriv_tprod_one_sub_mul_pow_div_factorial hc hc' he k

end UpperHalfPlane

end TauCeti
