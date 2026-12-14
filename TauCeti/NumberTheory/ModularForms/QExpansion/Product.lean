/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import TauCeti.Analysis.Analytic.TaylorSeries
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Complex.Taylor.Basic

/-!
# Taylor coefficients of infinite products of monomial factors

Let `K` be a subfield of `ℂ`, let `c n ∈ K` be bounded and let `n ≤ e n`. The infinite product

  `P(x) = ∏_{n ≥ 0} (1 - c n * x ^ e n)`

converges near `0` and is analytic there, and its Taylor coefficients at `0` lie in `K`. Indeed
the partial products are polynomials with coefficients in `K`, they converge locally uniformly
near `0`, and the coefficient of `xᵏ` of the partial products stops changing once the factors
have degree greater than `k`. So this eventual coefficient is the Taylor coefficient of `P`
(`TendstoLocallyUniformlyOn.taylorSeries_eq_of_eventually_coeff_eq`). No closedness of `K` is
needed: each Taylor coefficient of `P` is a coefficient of one partial product.

Products of this shape are the `q`-expansions of eta products and Siegel functions, with `x` the
`q`-parameter `q = exp (2πiτ / h)` and `c n` roots of unity. Pulled back along the `q`-parameter,
`P` has an analytic cusp function, and its `q`-expansion has its coefficients in `K`. This is how
one shows that such a product has Fourier coefficients in a cyclotomic field.

## Main results

* `TauCeti.analyticAt_tprod_one_sub_mul_pow`: `P` is analytic at `0`.
* `TauCeti.iteratedDeriv_tprod_one_sub_mul_pow_div_factorial_mem`: the Taylor coefficients of `P`
  at `0` lie in `K`.
* `TauCeti.UpperHalfPlane.analyticAt_cuspFunction_tprod_one_sub_mul_qParam_pow`,
  `TauCeti.UpperHalfPlane.qExpansion_tprod_one_sub_mul_qParam_pow_coeff_mem`: the same for the
  function `τ ↦ P(q)` on the upper half-plane and its `q`-expansion.
-/

public section

open Filter Polynomial Topology UpperHalfPlane
open scoped Nat

namespace TauCeti

variable {K : Subfield ℂ} {c : ℕ → ℂ} {e : ℕ → ℕ} {B : ℝ}

/-- The partial products `∏_{i < M} (1 - c i * X ^ e i)` as polynomials over `K`. -/
private noncomputable def partialProd (hcK : ∀ n, c n ∈ K) (e : ℕ → ℕ) (M : ℕ) : K[X] :=
  ∏ i ∈ Finset.range M, (1 - C ⟨c i, hcK i⟩ * X ^ e i)

private theorem eval_map_partialProd (hcK : ∀ n, c n ∈ K) (M : ℕ) (x : ℂ) :
    ((partialProd hcK e M).map K.subtype).eval x =
      ∏ i ∈ Finset.range M, (1 - c i * x ^ e i) := by
  simp [partialProd, Polynomial.map_prod, Polynomial.eval_prod]

/-- Once the factors have degree greater than `k`, the coefficient of `Xᵏ` of the partial
products stops changing. -/
private theorem coeff_partialProd_eq (hcK : ∀ n, c n ∈ K) (he : ∀ n, n ≤ e n) {k M : ℕ}
    (hkM : k + 1 ≤ M) :
    (partialProd hcK e M).coeff k = (partialProd hcK e (k + 1)).coeff k := by
  induction M, hkM using Nat.le_induction with
  | base => rfl
  | succ M hkM ih =>
    have hlt : ¬ e M ≤ k := by have := he M; omega
    rw [← ih, partialProd, Finset.prod_range_succ, ← partialProd, mul_sub, mul_one, coeff_sub,
      mul_left_comm, coeff_C_mul, coeff_mul_X_pow']
    simp [hlt]

/-- On the disc of radius `1 / 2`, the product converges locally uniformly. -/
private theorem hasProdLocallyUniformlyOn_one_sub_mul_pow (hc : ∀ n, ‖c n‖ ≤ B)
    (he : ∀ n, n ≤ e n) :
    HasProdLocallyUniformlyOn (fun n x ↦ 1 - c n * x ^ e n)
      (fun x ↦ ∏' n, (1 - c n * x ^ e n)) (Metric.ball 0 (1 / 2)) := by
  have h := Summable.hasProdLocallyUniformlyOn_nat_one_add
    (f := fun n (x : ℂ) ↦ -(c n * x ^ e n)) (Metric.isOpen_ball (x := 0) (ε := 1 / 2))
    (summable_geometric_two.mul_left B)
    (Eventually.of_forall fun n x hx ↦ ?_) fun n ↦ by fun_prop
  · simpa only [← sub_eq_add_neg] using h
  · have hx : ‖x‖ ≤ 1 / 2 := (mem_ball_zero_iff.mp hx).le
    rw [norm_neg, norm_mul, norm_pow, one_div]
    exact mul_le_mul (hc n) ((pow_le_pow_left₀ (norm_nonneg x) (by simpa using hx) _).trans
      (pow_le_pow_of_le_one (by positivity) (by norm_num) (he n))) (by positivity)
      ((norm_nonneg _).trans (hc n))

/-- The partial products converge to the product locally uniformly on the disc of radius
`1 / 2`. -/
private theorem tendstoLocallyUniformlyOn_eval_partialProd (hcK : ∀ n, c n ∈ K)
    (hc : ∀ n, ‖c n‖ ≤ B) (he : ∀ n, n ≤ e n) :
    TendstoLocallyUniformlyOn (fun M x ↦ ((partialProd hcK e M).map K.subtype).eval x)
      (fun x ↦ ∏' n, (1 - c n * x ^ e n)) atTop (Metric.ball 0 (1 / 2)) := by
  simpa only [eval_map_partialProd] using
    (hasProdLocallyUniformlyOn_one_sub_mul_pow hc he).tendstoLocallyUniformlyOn_finsetRange

private theorem differentiableOn_tprod_one_sub_mul_pow (hc : ∀ n, ‖c n‖ ≤ B)
    (he : ∀ n, n ≤ e n) :
    DifferentiableOn ℂ (fun x ↦ ∏' n, (1 - c n * x ^ e n)) (Metric.ball 0 (1 / 2)) :=
  (hasProdLocallyUniformlyOn_one_sub_mul_pow hc he).tendstoLocallyUniformlyOn_finsetRange
    |>.differentiableOn (Eventually.of_forall fun _ ↦ by fun_prop) Metric.isOpen_ball

/-- **The product `∏ (1 - c n * x ^ e n)` is analytic at `0`** when `c` is bounded and
`n ≤ e n`. -/
theorem analyticAt_tprod_one_sub_mul_pow (hc : ∀ n, ‖c n‖ ≤ B) (he : ∀ n, n ≤ e n) :
    AnalyticAt ℂ (fun x ↦ ∏' n, (1 - c n * x ^ e n)) 0 :=
  (differentiableOn_tprod_one_sub_mul_pow hc he).analyticAt
    (Metric.ball_mem_nhds 0 (by norm_num))

/-- **The Taylor coefficients of `∏ (1 - c n * x ^ e n)` at `0` lie in `K`** when every `c n`
lies in the subfield `K` of `ℂ`, `c` is bounded and `n ≤ e n`. The `k`-th coefficient is that of
the partial product over `n ≤ k`. -/
theorem iteratedDeriv_tprod_one_sub_mul_pow_div_factorial_mem (hcK : ∀ n, c n ∈ K)
    (hc : ∀ n, ‖c n‖ ≤ B) (he : ∀ n, n ≤ e n) (k : ℕ) :
    iteratedDeriv k (fun x ↦ ∏' n, (1 - c n * x ^ e n)) 0 / k ! ∈ K := by
  have hT := (tendstoLocallyUniformlyOn_eval_partialProd hcK hc he
    ).taylorSeries_eq_of_eventually_coeff_eq
    (P := PowerSeries.mk fun k ↦ ((partialProd hcK e (k + 1)).coeff k : ℂ))
    (Eventually.of_forall fun _ ↦ (Polynomial.differentiable _).differentiableOn)
    Metric.isOpen_ball (Metric.mem_ball_self (by norm_num)) fun k ↦ by
      filter_upwards [eventually_ge_atTop (k + 1)] with M hM
      rw [((Polynomial.differentiable _).analyticAt 0).coeff_taylorSeries_eq_iteratedDeriv_div,
        Polynomial.iteratedDeriv_eval_zero, coeff_map, coeff_partialProd_eq hcK he hM,
        mul_div_cancel_left₀ _ (by exact_mod_cast k.factorial_ne_zero), PowerSeries.coeff_mk,
        Subfield.subtype_apply]
  rw [← (analyticAt_tprod_one_sub_mul_pow hc he).coeff_taylorSeries_eq_iteratedDeriv_div, hT,
    PowerSeries.coeff_mk]
  exact SetLike.coe_mem _

namespace UpperHalfPlane

local notation "𝕢" => Function.Periodic.qParam

variable {h : ℝ}

/-- The cusp function of `τ ↦ ∏ (1 - c n * q ^ e n)` agrees near `0` with the product. -/
private theorem cuspFunction_tprod_one_sub_mul_qParam_pow_eventuallyEq (hh : 0 < h)
    (hc : ∀ n, ‖c n‖ ≤ B) (he : ∀ n, n ≤ e n) :
    cuspFunction h (fun τ : ℍ ↦ ∏' n, (1 - c n * 𝕢 h τ ^ e n)) =ᶠ[𝓝 0]
      fun x ↦ ∏' n, (1 - c n * x ^ e n) :=
  cuspFunction_comp_qParam_eventuallyEq hh (analyticAt_tprod_one_sub_mul_pow hc he).continuousAt

/-- **The product `∏ (1 - c n * q ^ e n)` in the `q`-parameter has an analytic cusp function**,
when `c` is bounded and `n ≤ e n`. -/
theorem analyticAt_cuspFunction_tprod_one_sub_mul_qParam_pow (hh : 0 < h)
    (hc : ∀ n, ‖c n‖ ≤ B) (he : ∀ n, n ≤ e n) :
    AnalyticAt ℂ (cuspFunction h fun τ : ℍ ↦ ∏' n, (1 - c n * 𝕢 h τ ^ e n)) 0 :=
  (analyticAt_tprod_one_sub_mul_pow hc he).congr
    (cuspFunction_tprod_one_sub_mul_qParam_pow_eventuallyEq hh hc he).symm

/-- **The `q`-expansion of `∏ (1 - c n * q ^ e n)` has its coefficients in `K`** when every
`c n` lies in the subfield `K` of `ℂ`, `c` is bounded and `n ≤ e n`. -/
theorem qExpansion_tprod_one_sub_mul_qParam_pow_coeff_mem (hh : 0 < h)
    (hcK : ∀ n, c n ∈ K) (hc : ∀ n, ‖c n‖ ≤ B) (he : ∀ n, n ≤ e n) (k : ℕ) :
    (qExpansion h fun τ : ℍ ↦ ∏' n, (1 - c n * 𝕢 h τ ^ e n)).coeff k ∈ K := by
  rw [qExpansion_coeff, (cuspFunction_tprod_one_sub_mul_qParam_pow_eventuallyEq hh hc he
    ).iteratedDeriv_eq, inv_mul_eq_div]
  exact iteratedDeriv_tprod_one_sub_mul_pow_div_factorial_mem hcK hc he k

end UpperHalfPlane

end TauCeti
