/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import TauCeti.Analysis.Analytic.TaylorSeries
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Complex.Taylor.Basic

/-!
# Taylor coefficients of infinite products of monomial factors

Let `K` be a subring of `ℂ`, let `c n ∈ K` be bounded and let `n ≤ e n`. The infinite product

  `P(x) = ∏_{n ≥ 0} (1 - c n * x ^ e n)`

converges locally uniformly on the open unit disc and is analytic there, and its Taylor
coefficients at `0` lie in `K`. Indeed the partial products are polynomials with coefficients in
`K`, they converge locally uniformly on the disc, and the coefficient of `xᵏ` of the partial
products stops changing once the factors have degree greater than `k`. So this eventual
coefficient is the Taylor coefficient of `P`
(`TendstoLocallyUniformlyOn.taylorSeries_eq_of_eventually_coeff_eq`). No closedness of `K` and
no inverses are needed: each Taylor coefficient of `P` is a coefficient of one partial product.

Products of this shape are the `q`-expansions of eta products and Siegel functions, with `c n`
roots of unity; see `TauCeti/NumberTheory/ModularForms/QExpansion/Product.lean`.

## Main results

* `TauCeti.hasProdLocallyUniformlyOn_ball_one_sub_mul_pow`: the product converges locally
  uniformly on the open unit disc.
* `TauCeti.analyticOnNhd_tprod_one_sub_mul_pow`: `P` is analytic on that disc.
* `TauCeti.analyticAt_tprod_one_sub_mul_pow`: `P` is analytic at `0`.
* `TauCeti.iteratedDeriv_tprod_one_sub_mul_pow_div_factorial_eq_coeff_prod`: the Taylor
  coefficients equal the stabilized coefficients of the finite partial products.
* `TauCeti.iteratedDeriv_tprod_one_sub_mul_pow_div_factorial_mem`: the Taylor coefficients of `P`
  at `0` lie in `K`.
* `TauCeti.map_iteratedDeriv_tprod_one_sub_mul_pow_div_factorial`: a field embedding acts on
  these coefficients by acting on the coefficients of the factors, without continuity.
-/

public section

open Filter Polynomial
open scoped Nat

namespace TauCeti

variable {K : Subring ℂ} {c : ℕ → ℂ} {e : ℕ → ℕ} {B : ℝ}

/-- The partial products `∏_{i < M} (1 - c i * X ^ e i)` as polynomials over `K`. -/
private noncomputable def partialProd (hcK : ∀ n, c n ∈ K) (e : ℕ → ℕ) (M : ℕ) : K[X] :=
  ∏ i ∈ Finset.range M, (1 - C ⟨c i, hcK i⟩ * X ^ e i)

private theorem map_partialProd (hcK : ∀ n, c n ∈ K) (M : ℕ) :
    (partialProd hcK e M).map K.subtype =
      ∏ i ∈ Finset.range M, (1 - C (c i) * X ^ e i) := by
  simp [partialProd, Polynomial.map_prod]

private theorem eval_map_partialProd (hcK : ∀ n, c n ∈ K) (M : ℕ) (x : ℂ) :
    ((partialProd hcK e M).map K.subtype).eval x =
      ∏ i ∈ Finset.range M, (1 - c i * x ^ e i) := by
  rw [map_partialProd]
  simp [Polynomial.eval_prod]

/-- Once the factors have degree greater than `k`, the coefficient of `Xᵏ` of the partial
products stops changing. -/
private theorem coeff_partialProd_eq (hcK : ∀ n, c n ∈ K) (he : ∀ n, n ≤ e n) {k M : ℕ}
    (hkM : k + 1 ≤ M) :
    (partialProd hcK e M).coeff k = (partialProd hcK e (k + 1)).coeff k := by
  induction M, hkM using Nat.le_induction with
  | base => rfl
  | succ M hkM ih =>
    have hlt : ¬ e M ≤ k := by have := he M; omega
    rw [← ih]
    simp [partialProd, Finset.prod_range_succ, mul_sub, ← mul_assoc, coeff_mul_X_pow', hlt]

/-- **The product `∏ (1 - c n * x ^ e n)` converges locally uniformly on the open unit disc**
when `c` is bounded and `n ≤ e n`. Compare `TauCeti.hasProdLocallyUniformlyOn_one_sub_mul_pow`
for the `q`-Pochhammer products `∏ (1 - a * q ^ n)`. -/
theorem hasProdLocallyUniformlyOn_ball_one_sub_mul_pow (hc : ∀ n, ‖c n‖ ≤ B)
    (he : ∀ n, n ≤ e n) :
    HasProdLocallyUniformlyOn (fun n x ↦ 1 - c n * x ^ e n)
      (fun x ↦ ∏' n, (1 - c n * x ^ e n)) (Metric.ball 0 1) := by
  simp_rw [sub_eq_add_neg]
  refine hasProdLocallyUniformlyOn_of_forall_compact Metric.isOpen_ball fun S hS1 hS ↦ ?_
  obtain ⟨ρ, ⟨hρ₀, hρ₁⟩, hSρ⟩ := exists_pos_lt_subset_ball one_pos hS.isClosed hS1
  refine ((summable_geometric_of_lt_one hρ₀.le hρ₁).mul_left B).hasProdUniformlyOn_nat_one_add
    hS (.of_forall fun n x hx ↦ ?_) fun n ↦ by fun_prop
  have hx : ‖x‖ ≤ ρ := (mem_ball_zero_iff.mp (hSρ hx)).le
  rw [norm_neg, norm_mul, norm_pow]
  exact mul_le_mul (hc n) ((pow_le_pow_left₀ (norm_nonneg x) hx _).trans
    (pow_le_pow_of_le_one hρ₀.le hρ₁.le (he n))) (by positivity) ((norm_nonneg _).trans (hc n))

/-- The partial products converge to the product locally uniformly on the open unit disc. -/
private theorem tendstoLocallyUniformlyOn_eval_partialProd (hcK : ∀ n, c n ∈ K)
    (hc : ∀ n, ‖c n‖ ≤ B) (he : ∀ n, n ≤ e n) :
    TendstoLocallyUniformlyOn (fun M x ↦ ((partialProd hcK e M).map K.subtype).eval x)
      (fun x ↦ ∏' n, (1 - c n * x ^ e n)) atTop (Metric.ball 0 1) := by
  simpa only [eval_map_partialProd] using
    (hasProdLocallyUniformlyOn_ball_one_sub_mul_pow hc he).tendstoLocallyUniformlyOn_finsetRange

/-- **The product `∏ (1 - c n * x ^ e n)` is analytic on the open unit disc** when `c` is bounded
and `n ≤ e n`. -/
theorem analyticOnNhd_tprod_one_sub_mul_pow (hc : ∀ n, ‖c n‖ ≤ B) (he : ∀ n, n ≤ e n) :
    AnalyticOnNhd ℂ (fun x ↦ ∏' n, (1 - c n * x ^ e n)) (Metric.ball 0 1) :=
  (hasProdLocallyUniformlyOn_ball_one_sub_mul_pow hc he).tendstoLocallyUniformlyOn_finsetRange
    |>.differentiableOn (Eventually.of_forall fun _ ↦ by fun_prop) Metric.isOpen_ball
    |>.analyticOnNhd Metric.isOpen_ball

/-- **The product `∏ (1 - c n * x ^ e n)` is analytic at `0`** when `c` is bounded and
`n ≤ e n`. -/
theorem analyticAt_tprod_one_sub_mul_pow (hc : ∀ n, ‖c n‖ ≤ B) (he : ∀ n, n ≤ e n) :
    AnalyticAt ℂ (fun x ↦ ∏' n, (1 - c n * x ^ e n)) 0 :=
  analyticOnNhd_tprod_one_sub_mul_pow hc he 0 (Metric.mem_ball_self (by norm_num))

/-- The Taylor coefficient of the product is the stabilized coefficient of its partial
products over the coefficient subring. -/
private theorem iteratedDeriv_tprod_div_factorial_eq_partialProd (hcK : ∀ n, c n ∈ K)
    (hc : ∀ n, ‖c n‖ ≤ B) (he : ∀ n, n ≤ e n) (k : ℕ) :
    iteratedDeriv k (fun x ↦ ∏' n, (1 - c n * x ^ e n)) 0 / k ! =
      ((partialProd hcK e (k + 1)).coeff k : ℂ) := by
  have hT := (tendstoLocallyUniformlyOn_eval_partialProd hcK hc he
    ).taylorSeries_eq_of_eventually_coeff_eq
    (P := PowerSeries.mk fun k ↦ ((partialProd hcK e (k + 1)).coeff k : ℂ))
    (Eventually.of_forall fun _ ↦ (Polynomial.differentiable _).differentiableOn)
    Metric.isOpen_ball (Metric.mem_ball_self (by norm_num)) fun k ↦ by
      filter_upwards [eventually_ge_atTop (k + 1)] with M hM
      rw [((Polynomial.differentiable _).analyticAt 0).coeff_taylorSeries_eq_iteratedDeriv_div,
        Polynomial.iteratedDeriv_eval_zero, coeff_map, coeff_partialProd_eq hcK he hM,
        mul_div_cancel_left₀ _ (by exact_mod_cast k.factorial_ne_zero), PowerSeries.coeff_mk,
        Subring.coe_subtype]
  rw [← (analyticAt_tprod_one_sub_mul_pow hc he).coeff_taylorSeries_eq_iteratedDeriv_div, hT,
    PowerSeries.coeff_mk]

/-- The `k`-th Taylor coefficient of `∏ (1 - c n * x ^ e n)` at zero is the coefficient of
`Xᵏ` in the finite product over `n ≤ k`. In particular it is algebraic in these finitely many
values of `c`, even when a coefficient map is not continuous. -/
theorem iteratedDeriv_tprod_one_sub_mul_pow_div_factorial_eq_coeff_prod
    (hc : ∀ n, ‖c n‖ ≤ B) (he : ∀ n, n ≤ e n) (k : ℕ) :
    iteratedDeriv k (fun x ↦ ∏' n, (1 - c n * x ^ e n)) 0 / k ! =
      (∏ n ∈ Finset.range (k + 1), (1 - C (c n) * X ^ e n) : ℂ[X]).coeff k := by
  rw [iteratedDeriv_tprod_div_factorial_eq_partialProd (K := ⊤)
    (fun _ ↦ Subring.mem_top _) hc he, ← Subring.coe_subtype (⊤ : Subring ℂ),
    ← coeff_map, map_partialProd]

/-- **The Taylor coefficients of `∏ (1 - c n * x ^ e n)` at `0` lie in `K`** when every `c n`
lies in the subring `K` of `ℂ`, `c` is bounded and `n ≤ e n`. The `k`-th coefficient is that of
the partial product over `n ≤ k`. -/
theorem iteratedDeriv_tprod_one_sub_mul_pow_div_factorial_mem (hcK : ∀ n, c n ∈ K)
    (hc : ∀ n, ‖c n‖ ≤ B) (he : ∀ n, n ≤ e n) (k : ℕ) :
    iteratedDeriv k (fun x ↦ ∏' n, (1 - c n * x ^ e n)) 0 / k ! ∈ K := by
  rw [iteratedDeriv_tprod_div_factorial_eq_partialProd hcK hc he]
  exact SetLike.coe_mem _

/-- A field embedding applied to the Taylor coefficients of a convergent monomial product
replaces each coefficient of its factors by its image. Both coefficient sequences must be
bounded; continuity of the embedding is unnecessary. -/
theorem map_iteratedDeriv_tprod_one_sub_mul_pow_div_factorial {σ : ℂ →+* ℂ}
    (hc : ∀ n, ‖c n‖ ≤ B) {B' : ℝ} (hc' : ∀ n, ‖σ (c n)‖ ≤ B')
    (he : ∀ n, n ≤ e n) (k : ℕ) :
    σ (iteratedDeriv k (fun x ↦ ∏' n, (1 - c n * x ^ e n)) 0 / k !) =
      iteratedDeriv k (fun x ↦ ∏' n, (1 - σ (c n) * x ^ e n)) 0 / k ! := by
  rw [iteratedDeriv_tprod_one_sub_mul_pow_div_factorial_eq_coeff_prod hc he,
    iteratedDeriv_tprod_one_sub_mul_pow_div_factorial_eq_coeff_prod hc' he, ← coeff_map]
  simp [Polynomial.map_prod]

end TauCeti
