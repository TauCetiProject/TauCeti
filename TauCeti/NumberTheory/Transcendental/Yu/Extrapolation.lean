/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Transcendental.Baker.Delta
public import TauCeti.NumberTheory.Transcendental.Baker.Padic.Delta
public import TauCeti.RingTheory.PowerSeries.Exp.Padic.Polynomial
public import TauCeti.RingTheory.PowerSeries.Weierstrass.Schwarz
import Mathlib.Analysis.Normed.Algebra.Ultra
import TauCeti.RingTheory.PowerSeries.GaussNorm.FiniteSum
import TauCeti.RingTheory.PowerSeries.HasseDeriv.GaussNorm
import TauCeti.NumberTheory.Padics.Factorial
import TauCeti.NumberTheory.Padics.IntegerGrid
import TauCeti.NumberTheory.Padics.PadicInt.Basic

/-!
# Extrapolation of Yu's auxiliary functions

In the main inductive argument of Yu's `p`-adic method for linear forms in logarithms, the
auxiliary function is split, according to the Kummer classes of its exponents, into functions of
the shape

`f(z; τ₀, τ) = ∑_l a_l (D⁽τ₀⁾ P_l)(z) ∏ i, Δ(w_{l i}; τ i) exp (z x_l)`,
`x_l = ∑ i, w_{l i} ℓ i`,

where `Δ(X; k) = (X + 1) ⋯ (X + k) / k!` is Baker's binomial polynomial, `D⁽τ₀⁾` is the
`τ₀`-th Hasse derivative and the `w_{l i}` are `p`-adic integers. Up to the unit factor
`q ^ (J τ₀)`, Yu's function `f_{J,t}(z, τ)` of (2.72) is of this shape: `l` runs over the exponent
vectors `λ` of the class `t`, `a_l = p⁽ᴶ⁾(λ)`, `P_l = Δ(q⁻ᴶ X + λ₋₁; L₋₁ + 1) ^ (λ₀ + 1)`,
`w_{l i} = b_n λ_i - b_i λ_n` and `ℓ i = log (α_i ^ (p ^ κ) ζ ^ (r i)) / b_n`, so that
`x_l = ∑ i, γ_i log (α_i ^ (p ^ κ) ζ ^ (r i))` with Yu's `γ_i = λ_i - (b_i / b_n) λ_n`. Each step
of Yu's Lemma 2.3 assumes that these functions vanish on a grid of integers for all orders
`τ₀ + ∑ i, τ i ≤ T` and bounds them at every other `p`-adic integer, for the smaller orders, by
the Schwarz lemma; these upper bounds are then compared with Liouville-type lower bounds for
nonzero algebraic values. This file proves the upper bounds.

* **Transfer to the derivatives.** By the Leibniz rule, the `t`-th Hasse derivative of
  `z ↦ f(z; τ₀, τ)` at `b` is a combination of the sums
  `∑_l a_l (D⁽ᵘ⁺τ₀⁾ P_l)(b) ∏ i, Δ(w_{l i}; τ i) x_l ^ v exp (b x_l)` with `u + v = t`. The power
  `x_l ^ v` is a polynomial of degree `v` in `w_l`, and the products `∏ i, Δ(X i; k i)` with
  `∑ i, k i ≤ N` span the polynomials of total degree at most `N`
  (`Polynomial.Sequence.span_prod_aeval_X_eq_restrictTotalDegree` for
  `TauCeti.bakerDeltaSequence`). So the vanishing of `f(b; τ₀', τ')` for `τ₀' + ∑ i, τ' i ≤ T`
  makes these derivatives vanish whenever `t + τ₀ + ∑ i, τ i ≤ T`
  (`TauCeti.sum_algebraMap_prod_aeval_multichoose_mul_pow_mul_eq_zero`).
* **Schwarz lemma.** If `‖x_l‖ c < p ^ (-1 / (p - 1))`, then `z ↦ f(z; τ₀, τ)` is the value of a
  power series restricted at `c` whose Gauss norm is at most `c⁻τ₀ A`, for any bound
  `‖a_l‖ ‖[Xʲ] P_l‖ cʲ ≤ A`, because `‖Δ(w; k)‖ ≤ 1` at `p`-adic integers `w`. The Schwarz lemma
  `PowerSeries.IsRestricted.norm_evalAt_le_gaussNorm_mul_prod_pow_of_norm_le_imp` then gives
  `‖f(z; τ₀, τ)‖ ≤ c⁻τ₀ A ∏_{b ∈ g} (‖z - b‖ / c) ^ (T + 1 - τ₀ - ∑ i, τ i)` on the closed disc of
  radius `c`. In Yu's normalization the radius `c` is `p ^ θ`, where the rescaled function
  `F_{J,t}(z, τ)` of (2.81) is normal.

On Yu's grid of the integers `0 ≤ j < N` not divisible by an auxiliary integer `q` prime to `p`,
the interpolation denominator is at most `‖⌊N / q⌋!‖ ^ (q - 1)`
(`PadicInt.norm_prod_filter_not_dvd_sub_le`), and
`PowerSeries.IsRestricted.norm_evalAt_le_gaussNorm_mul_norm_factorial_pow` gives the bound in the
form of Yu's Lemma 1.2.

* **Approximate zeros.** In Yu's argument the functions `f(z; τ₀, τ)` come from the auxiliary
  functions by eliminating a logarithm (Lemma 2.2), so on the grid they are only small:
  `‖f(j; τ₀, τ)‖ ≤ ε`. The transfer to the derivatives then holds approximately
  (`TauCeti.norm_sum_algebraMap_prod_aeval_multichoose_mul_pow_mul_le`): the Hasse derivative of
  order `t` has norm at most `Ξ ^ t ε` on the grid when `‖ℓ i‖ ≤ Ξ p ^ (-1 / (p - 1))` and
  `Ξ ≥ 1`, the factor `Ξ ^ t` paying for the denominators of `x_l ^ v / v!`. The Schwarz lemma with
  approximate zeros `PowerSeries.IsRestricted.norm_evalAt_le_max_gaussNorm_mul_norm_factorial_pow`
  then bounds `f(z; τ₀, τ)` at every `p`-adic integer `z`. This is the analytic upper bound
  (2.80)–(2.85) in the proof of Yu's Lemma 2.3.

## Main results

* `TauCeti.Yu.norm_sum_mul_eval_hasseDeriv_mul_prod_aeval_multichoose_mul_exp_le`: the
  extrapolation bound on a closed disc, for an arbitrary finite set of vanishing points.
* `Yu.norm_sum_mul_eval_hasseDeriv_mul_prod_aeval_multichoose_mul_exp_le_mul_norm_factorial_pow`
  (in `TauCeti`): its explicit form on Yu's grid, at `p`-adic integers.
* `Yu.norm_sum_mul_eval_hasseDeriv_mul_prod_aeval_multichoose_mul_exp_le_max_norm_factorial_pow`
  (in `TauCeti`): the bound on Yu's grid with approximate zeros.

## References

* K. Yu, *Linear forms in p-adic logarithms. II*, Compositio Math. 74 (1990), 15–113, §2.4,
  (2.72), Lemma 2.3 and (2.80)–(2.85) in its proof, and Lemma 1.2.
-/

public section

open Finset NormedSpace Polynomial
open scoped Nat

namespace TauCeti

namespace Yu

/-- The weighted coefficients at radius `c` of `r b D⁽τ₀⁾ P`, with `‖r‖ ≤ 1`, are at most `c⁻τ₀`
times any common bound for those of `b P`. -/
private theorem norm_coeff_C_mul_hasseDeriv_mul_pow_le {K : Type*} [NormedField K]
    [IsUltrametricDist K] {c : ℝ} (hc : 0 < c) {r b : K} (hr : ‖r‖ ≤ 1) {P : K[X]} {A : ℝ}
    (hA : ∀ j, ‖b‖ * ‖P.coeff j‖ * c ^ j ≤ A) (τ₀ j : ℕ) :
    ‖(C (b * r) * hasseDeriv τ₀ P).coeff j‖ * c ^ j ≤ c⁻¹ ^ τ₀ * A := by
  have hD := PowerSeries.norm_coeff_hasseDeriv_mul_pow_le (P : PowerSeries K) hc τ₀ j
  rw [PowerSeries.hasseDeriv_coe, Polynomial.coeff_coe, Polynomial.coeff_coe] at hD
  rw [coeff_C_mul, norm_mul, norm_mul, mul_assoc]
  calc ‖b‖ * ‖r‖ * (‖(hasseDeriv τ₀ P).coeff j‖ * c ^ j)
      ≤ ‖b‖ * 1 * (c⁻¹ ^ τ₀ * (‖P.coeff (j + τ₀)‖ * c ^ (j + τ₀))) := by gcongr
    _ = c⁻¹ ^ τ₀ * (‖b‖ * ‖P.coeff (j + τ₀)‖ * c ^ (j + τ₀)) := by ring
    _ ≤ c⁻¹ ^ τ₀ * A := by gcongr; exact hA _

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [Algebra ℚ K] [NormedAlgebra ℚ_[p] K]
  [CompleteSpace K] {ι κ : Type*} [Fintype ι]

omit [Algebra ℚ K] [CompleteSpace K] in
/-- If Yu's auxiliary functions nearly vanish at a point `b`, that is `‖f(b; τ₀, τ)‖ ≤ ε` for
`τ₀ + ∑ i, τ i ≤ T`, and `‖ℓ i‖ ≤ Ξ p ^ (-1 / (p - 1))` with `Ξ ≥ 1`, then the Leibniz expansion at
`b` of the `t`-th Hasse derivative of `z ↦ f(z; τ₀, τ)` has norm at most `Ξ ^ t ε` as soon as
`t + τ₀ + ∑ i, τ i ≤ T`. The factor `Ξ ^ t` pays for the denominators `v!` of the divided
powers `x_l ^ v / v!`. -/
private theorem norm_sum_sum_eval_hasseDeriv_mul_div_mul_exp_le {s : Finset κ}
    {w : κ → ι → ℤ_[p]} {ℓ : ι → K} {Ξ : ℝ} (hΞ : 1 ≤ Ξ)
    (hℓ : ∀ i, ‖ℓ i‖ ≤ Ξ * (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹)) {a : κ → K} {P : κ → K[X]} {T : ℕ}
    {b : K} {ε : ℝ}
    (happrox : ∀ (τ₀ : ℕ) (τ : ι → ℕ), τ₀ + ∑ i, τ i ≤ T →
      ‖∑ l ∈ s, a l * (hasseDeriv τ₀ (P l)).eval b *
        algebraMap ℚ_[p] K (∏ i, aeval (w l i : ℚ_[p]) (Ring.multichoose (X + 1 : ℚ[X]) (τ i))) *
        exp (b * ∑ i, algebraMap ℚ_[p] K (w l i) * ℓ i)‖ ≤ ε)
    {τ₀ : ℕ} {τ : ι → ℕ} {t : ℕ} (ht : t + (τ₀ + ∑ i, τ i) ≤ T) :
    ‖∑ l ∈ s, ∑ uv ∈ antidiagonal t, (hasseDeriv uv.1 (C (a l * algebraMap ℚ_[p] K
        (∏ i, aeval (w l i : ℚ_[p]) (Ring.multichoose (X + 1 : ℚ[X]) (τ i)))) *
          hasseDeriv τ₀ (P l))).eval b *
        ((∑ i, algebraMap ℚ_[p] K (w l i) * ℓ i) ^ uv.2 / uv.2 !) *
        exp ((∑ i, algebraMap ℚ_[p] K (w l i) * ℓ i) * b)‖ ≤ Ξ ^ t * ε := by
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  have hε : 0 ≤ ε := (norm_nonneg _).trans (happrox 0 0 (by simp))
  have hp : (0 : ℝ) ≤ (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹) := by positivity
  rw [sum_comm]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun uv huv ↦ ?_
  rw [mem_antidiagonal] at huv
  -- the coefficients `d_l` of the order-`(uv.1 + τ₀)` system at `b`
  set d : κ → K := fun l ↦ a l * (hasseDeriv (uv.1 + τ₀) (P l)).eval b *
    exp (b * ∑ i, algebraMap ℚ_[p] K (w l i) * ℓ i) with hd_def
  have hd := norm_sum_algebraMap_prod_aeval_multichoose_mul_pow_mul_le
    (fun l i ↦ (w l i : ℚ_[p])) (mul_nonneg (zero_le_one.trans hΞ) hp) hℓ d
    (N := T - (uv.1 + τ₀)) (fun τ' hτ' ↦ by
      refine le_of_eq_of_le ?_ (happrox (uv.1 + τ₀) τ' (by omega))
      congr 1
      refine sum_congr rfl fun l _ ↦ ?_
      rw [hd_def]
      ring) τ uv.2 (by omega)
  -- the norm of `1 / v!` is at most `p ^ (v / (p - 1))`
  have hfac : ((p : ℝ) ^ (-(p - 1 : ℝ)⁻¹)) ^ uv.2 ≤ ‖(uv.2 ! : K)‖ := by
    rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap', ← Real.rpow_mul_natCast
      (Nat.cast_nonneg p)]
    convert Padic.rpow_neg_div_le_norm_factorial (p := p) uv.2 using 2
    ring
  have hfac0 : 0 < ‖(uv.2 ! : K)‖ := lt_of_lt_of_le
    (pow_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _) _) hfac
  calc _ = ‖((uv.1 + τ₀).choose uv.1 * (uv.2 ! : K)⁻¹) * ∑ l ∈ s, algebraMap ℚ_[p] K
          (∏ i, aeval (w l i : ℚ_[p]) (Ring.multichoose (X + 1 : ℚ[X]) (τ i))) *
            (∑ i, algebraMap ℚ_[p] K (w l i : ℚ_[p]) * ℓ i) ^ uv.2 * d l‖ := by
        congr 1
        rw [mul_sum]
        refine sum_congr rfl fun l _ ↦ ?_
        -- `D⁽ᵘ⁾ D⁽τ₀⁾ = (u + τ₀).choose u • D⁽ᵘ⁺τ₀⁾`
        have h := LinearMap.congr_fun (hasseDeriv_comp uv.1 τ₀) (P l)
        simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h
        rw [mul_comm (∑ i, algebraMap ℚ_[p] K (w l i) * ℓ i) b]
        simp only [← smul_eq_C_mul, map_smul, h, eval_smul, smul_eq_mul, nsmul_eq_mul,
          eval_natCast_mul, hd_def, div_eq_mul_inv]
        ring
    _ ≤ 1 * ‖(uv.2 ! : K)‖⁻¹ * ((Ξ * (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹)) ^ uv.2 * ε) := by
        rw [norm_mul, norm_mul, norm_inv]
        gcongr
        exact IsUltrametricDist.norm_natCast_le_one K _
    _ ≤ ‖(uv.2 ! : K)‖⁻¹ * (Ξ ^ uv.2 * ‖(uv.2 ! : K)‖ * ε) := by
        rw [one_mul, mul_pow]
        gcongr
    _ = Ξ ^ uv.2 * ε := by field_simp
    _ ≤ Ξ ^ t * ε := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hΞ (by omega)) hε

omit [Algebra ℚ K] [CompleteSpace K] in
/-- If Yu's auxiliary functions `f(b; τ₀, τ)` vanish at a point `b` for `τ₀ + ∑ i, τ i ≤ T`, then
the Leibniz expansion at `b` of the `t`-th Hasse derivative of `z ↦ f(z; τ₀, τ)` vanishes as soon
as `t + τ₀ + ∑ i, τ i ≤ T`. -/
private theorem sum_sum_eval_hasseDeriv_mul_div_mul_exp_eq_zero {s : Finset κ}
    {w : κ → ι → ℤ_[p]} {ℓ : ι → K} {a : κ → K} {P : κ → K[X]} {T : ℕ} {b : K}
    (hzero : ∀ (τ₀ : ℕ) (τ : ι → ℕ), τ₀ + ∑ i, τ i ≤ T →
      ∑ l ∈ s, a l * (hasseDeriv τ₀ (P l)).eval b *
        algebraMap ℚ_[p] K (∏ i, aeval (w l i : ℚ_[p]) (Ring.multichoose (X + 1 : ℚ[X]) (τ i))) *
        exp (b * ∑ i, algebraMap ℚ_[p] K (w l i) * ℓ i) = 0)
    {τ₀ : ℕ} {τ : ι → ℕ} {t : ℕ} (ht : t + (τ₀ + ∑ i, τ i) ≤ T) :
    ∑ l ∈ s, ∑ uv ∈ antidiagonal t, (hasseDeriv uv.1 (C (a l * algebraMap ℚ_[p] K
        (∏ i, aeval (w l i : ℚ_[p]) (Ring.multichoose (X + 1 : ℚ[X]) (τ i)))) *
          hasseDeriv τ₀ (P l))).eval b *
        ((∑ i, algebraMap ℚ_[p] K (w l i) * ℓ i) ^ uv.2 / uv.2 !) *
        exp ((∑ i, algebraMap ℚ_[p] K (w l i) * ℓ i) * b) = 0 := by
  -- the approximate bound with `ε = 0`, for any admissible `Ξ`
  set Ξ : ℝ := 1 + ∑ i, ‖ℓ i‖ * (p : ℝ) ^ (p - 1 : ℝ)⁻¹
  have hp : (0 : ℝ) < (p : ℝ) ^ (p - 1 : ℝ)⁻¹ :=
    Real.rpow_pos_of_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
  have hℓ (i : ι) : ‖ℓ i‖ ≤ Ξ * (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹) := by
    rw [Real.rpow_neg (Nat.cast_nonneg p), ← div_eq_mul_inv, le_div_iff₀ hp]
    exact (single_le_sum (f := fun j ↦ ‖ℓ j‖ * (p : ℝ) ^ (p - 1 : ℝ)⁻¹)
      (fun j _ ↦ by positivity) (mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  refine norm_le_zero_iff.1 ((norm_sum_sum_eval_hasseDeriv_mul_div_mul_exp_le
    (le_add_of_nonneg_right (by positivity)) hℓ (fun τ₀' τ' h ↦ ?_) ht).trans_eq (mul_zero _))
  rw [hzero τ₀' τ' h, norm_zero]

/-- On the closed disc of radius `c`, the function `z ↦ f(z; τ₀, τ)` is the value of a power series
`F` restricted at `c`, with Gauss norm at most `c⁻τ₀ A`, whose Hasse derivatives are given on the
disc by the Leibniz rule. -/
private theorem exists_isRestricted_gaussNorm_le_and_evalAt_eq {s : Finset κ} {c : ℝ} (hc : 0 < c)
    {w : κ → ι → ℤ_[p]} {ℓ : ι → K}
    (hx : ∀ l ∈ s, ‖∑ i, algebraMap ℚ_[p] K (w l i) * ℓ i‖ * c <
      (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹))
    {a : κ → K} {P : κ → K[X]} {A : ℝ} (hA₀ : 0 ≤ A)
    (hA : ∀ l ∈ s, ∀ j, ‖a l‖ * ‖(P l).coeff j‖ * c ^ j ≤ A) (τ₀ : ℕ) (τ : ι → ℕ) :
    ∃ F : PowerSeries K, F.IsRestricted c ∧ F.gaussNorm norm c ≤ c⁻¹ ^ τ₀ * A ∧
      (∀ y : K, ‖y‖ ≤ c → F.evalAt y = ∑ l ∈ s, a l * (hasseDeriv τ₀ (P l)).eval y *
        algebraMap ℚ_[p] K (∏ i, aeval (w l i : ℚ_[p]) (Ring.multichoose (X + 1 : ℚ[X]) (τ i))) *
        exp (y * ∑ i, algebraMap ℚ_[p] K (w l i) * ℓ i)) ∧
      ∀ (t : ℕ) (y : K), ‖y‖ ≤ c → (PowerSeries.hasseDeriv t F).evalAt y =
        ∑ l ∈ s, ∑ uv ∈ antidiagonal t, (hasseDeriv uv.1 (C (a l * algebraMap ℚ_[p] K
            (∏ i, aeval (w l i : ℚ_[p]) (Ring.multichoose (X + 1 : ℚ[X]) (τ i)))) *
              hasseDeriv τ₀ (P l))).eval y *
          ((∑ i, algebraMap ℚ_[p] K (w l i) * ℓ i) ^ uv.2 / uv.2 !) *
          exp ((∑ i, algebraMap ℚ_[p] K (w l i) * ℓ i) * y) := by
  classical
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  set x : κ → K := fun l ↦ ∑ i, algebraMap ℚ_[p] K (w l i) * ℓ i
  set δ : κ → K := fun l ↦
    algebraMap ℚ_[p] K (∏ i, aeval (w l i : ℚ_[p]) (Ring.multichoose (X + 1 : ℚ[X]) (τ i)))
    with hδ_def
  set Q : κ → K[X] := fun l ↦ C (a l * δ l) * hasseDeriv τ₀ (P l) with hQ_def
  have hterm (l : κ) (hl : l ∈ s) :
      (((Q l : K[X]) : PowerSeries K) * PowerSeries.rescale (x l) (PowerSeries.exp K)).IsRestricted
        c :=
    (PowerSeries.isRestricted_polynomial _).mul
      (PowerSeries.isRestricted_rescale_exp hc.le (hx l hl))
  set F : PowerSeries K :=
    ∑ l ∈ s, ((Q l : K[X]) : PowerSeries K) * PowerSeries.rescale (x l) (PowerSeries.exp K)
    with hF_def
  -- the values of the Hasse derivatives of `F`, by the Leibniz rule
  have heval (t : ℕ) {y : K} (hy : ‖y‖ ≤ c) : (PowerSeries.hasseDeriv t F).evalAt y =
      ∑ l ∈ s, ∑ uv ∈ antidiagonal t, (hasseDeriv uv.1 (Q l)).eval y *
        (x l ^ uv.2 / uv.2 !) * exp (x l * y) := by
    rw [hF_def, map_sum,
      PowerSeries.IsRestricted.evalAt_sum _ (fun l hl ↦ (hterm l hl).hasseDeriv t) hy]
    exact sum_congr rfl fun l hl ↦ PowerSeries.evalAt_hasseDeriv_coe_mul_rescale_exp (p := p) _
      ((norm_mul_le _ _).trans_lt ((mul_le_mul_of_nonneg_left hy (norm_nonneg _)).trans_lt
        (hx l hl))) t
  -- the Gauss norm is at most `c⁻τ₀ A`, since `‖Δ(w; k)‖ ≤ 1` for `p`-adic integers `w`
  have hδ (l : κ) : ‖δ l‖ ≤ 1 := by
    rw [hδ_def, norm_algebraMap', norm_prod]
    exact prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ by
      simpa using (w l i).norm_aeval_hasseDeriv_multichoose_X_add_one_pow_le (τ i) 1 0
  refine ⟨F, MvPowerSeries.IsRestricted.sum hterm, ?_, fun y hy ↦ ?_, fun t y hy ↦ heval t hy⟩
  · rw [PowerSeries.gaussNorm_eq]
    exact ciSup_le fun n ↦ PowerSeries.norm_coeff_sum_mul_pow_le s _ n (by positivity)
      fun l hl ↦ PowerSeries.norm_coeff_coe_mul_rescale_exp_mul_pow_le hc.le
        (norm_coeff_C_mul_hasseDeriv_mul_pow_le hc (hδ l) (hA l hl) τ₀) (hx l hl).le n
  · rw [← LinearMap.id_apply (R := K) F, ← PowerSeries.hasseDeriv_zero, heval 0 hy]
    refine sum_congr rfl fun l _ ↦ ?_
    simp only [Nat.antidiagonal_zero, sum_singleton, hasseDeriv_zero', hQ_def, eval_mul, eval_C,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, mul_comm (x l) y]
    ring

/-- **The extrapolation bound for Yu's auxiliary functions.** Consider, for `τ₀ ∈ ℕ` and
`τ ∈ ℕ ^ ι`, the functions

`f(z; τ₀, τ) = ∑_l a_l (D⁽τ₀⁾ P_l)(z) ∏ i, Δ(w_{l i}; τ i) exp (z x_l)`,
`x_l = ∑ i, w_{l i} ℓ i`,

where the `w_{l i}` are `p`-adic integers, `Δ(X; k) = (X + 1) ⋯ (X + k) / k!` is Baker's binomial
polynomial, `D⁽τ₀⁾` is the `τ₀`-th Hasse derivative and the polynomials `P_l` satisfy
`‖a_l‖ ‖[Xʲ] P_l‖ cʲ ≤ A`. Suppose that `‖x_l‖ c < p ^ (-1 / (p - 1))`, so that the
exponentials converge on the closed disc of radius `c`, and that `f(b; τ₀, τ) = 0` for every
point `b` of a finite set `g` and every `(τ₀, τ)` with `τ₀ + ∑ i, τ i ≤ T`. Then at every point
`z` of the disc,

`‖f(z; τ₀, τ)‖ ≤ c⁻τ₀ A ∏_{b ∈ g} (‖z - b‖ / c) ^ (T + 1 - τ₀ - ∑ i, τ i)`.

The exponent is a truncated subtraction. Points of `g` outside the disc contribute factors at
least `1`, so only the vanishing at the points of the disc matters. -/
theorem norm_sum_mul_eval_hasseDeriv_mul_prod_aeval_multichoose_mul_exp_le {s : Finset κ}
    {c : ℝ} (hc : 0 < c) {w : κ → ι → ℤ_[p]} {ℓ : ι → K}
    (hx : ∀ l ∈ s, ‖∑ i, algebraMap ℚ_[p] K (w l i) * ℓ i‖ * c <
      (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹))
    {a : κ → K} {P : κ → K[X]} {A : ℝ} (hA₀ : 0 ≤ A)
    (hA : ∀ l ∈ s, ∀ j, ‖a l‖ * ‖(P l).coeff j‖ * c ^ j ≤ A)
    {g : Finset K} {T : ℕ}
    (hzero : ∀ b ∈ g, ∀ (τ₀ : ℕ) (τ : ι → ℕ), τ₀ + ∑ i, τ i ≤ T →
      ∑ l ∈ s, a l * (hasseDeriv τ₀ (P l)).eval b *
        algebraMap ℚ_[p] K (∏ i, aeval (w l i : ℚ_[p]) (Ring.multichoose (X + 1 : ℚ[X]) (τ i))) *
        exp (b * ∑ i, algebraMap ℚ_[p] K (w l i) * ℓ i) = 0)
    (τ₀ : ℕ) (τ : ι → ℕ) {z : K} (hz : ‖z‖ ≤ c) :
    ‖∑ l ∈ s, a l * (hasseDeriv τ₀ (P l)).eval z *
        algebraMap ℚ_[p] K (∏ i, aeval (w l i : ℚ_[p]) (Ring.multichoose (X + 1 : ℚ[X]) (τ i))) *
        exp (z * ∑ i, algebraMap ℚ_[p] K (w l i) * ℓ i)‖ ≤
      c⁻¹ ^ τ₀ * A * ∏ b ∈ g, (‖z - b‖ / c) ^ (T + 1 - (τ₀ + ∑ i, τ i)) := by
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  obtain ⟨F, hF, hgauss, hFeval, hFjet⟩ :=
    exists_isRestricted_gaussNorm_le_and_evalAt_eq hc hx hA₀ hA τ₀ τ
  -- the Schwarz lemma, with multiplicity `T + 1 - τ₀ - ∑ i, τ i` at the points of `g` in the disc
  have h := hF.norm_evalAt_le_gaussNorm_mul_prod_pow_of_norm_le_imp (L := K) hc (s := g)
    (T := fun _ ↦ T + 1 - (τ₀ + ∑ i, τ i)) (fun b hb hbc t ht ↦ (hFjet t b hbc).trans
      (sum_sum_eval_hasseDeriv_mul_div_mul_exp_eq_zero (hzero b hb) (by omega))) hz
  simp only [Algebra.algebraMap_self, RingHom.id_apply, hFeval z hz] at h
  exact h.trans (by gcongr)

/-- **The extrapolation bound for Yu's auxiliary functions on Yu's grid.** In the setting of
`TauCeti.Yu.norm_sum_mul_eval_hasseDeriv_mul_prod_aeval_multichoose_mul_exp_le`, let `c ≥ 1` and
let `q` be a positive integer prime to `p`. If `f(j; τ₀, τ) = 0` at every integer `0 ≤ j < N` not
divisible by `q`, a grid of `S` points, and for every `(τ₀, τ)` with `τ₀ + ∑ i, τ i ≤ T`, then at
every `p`-adic integer `z`

`‖f(z; τ₀, τ)‖ ≤ c⁻τ₀ A (‖⌊N / q⌋!‖ ^ (q - 1) / c ^ S) ^ (T + 1 - τ₀ - ∑ i, τ i)`.

The exponents are truncated subtractions. For Yu's grid of the integers in `[1, R]` prime to a
prime `q ≠ p` take `N = R + 1`. -/
theorem norm_sum_mul_eval_hasseDeriv_mul_prod_aeval_multichoose_mul_exp_le_mul_norm_factorial_pow
    {s : Finset κ} {c : ℝ} (hc : 1 ≤ c) {w : κ → ι → ℤ_[p]} {ℓ : ι → K}
    (hx : ∀ l ∈ s, ‖∑ i, algebraMap ℚ_[p] K (w l i) * ℓ i‖ * c <
      (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹))
    {a : κ → K} {P : κ → K[X]} {A : ℝ} (hA₀ : 0 ≤ A)
    (hA : ∀ l ∈ s, ∀ j, ‖a l‖ * ‖(P l).coeff j‖ * c ^ j ≤ A) {q : ℕ} (hq : p.Coprime q)
    {N T : ℕ}
    (hzero : ∀ j < N, ¬q ∣ j → ∀ (τ₀ : ℕ) (τ : ι → ℕ), τ₀ + ∑ i, τ i ≤ T →
      ∑ l ∈ s, a l * (hasseDeriv τ₀ (P l)).eval (j : K) *
        algebraMap ℚ_[p] K (∏ i, aeval (w l i : ℚ_[p]) (Ring.multichoose (X + 1 : ℚ[X]) (τ i))) *
        exp ((j : K) * ∑ i, algebraMap ℚ_[p] K (w l i) * ℓ i) = 0)
    (τ₀ : ℕ) (τ : ι → ℕ) (z : ℤ_[p]) :
    ‖∑ l ∈ s, a l * (hasseDeriv τ₀ (P l)).eval (algebraMap ℚ_[p] K z) *
        algebraMap ℚ_[p] K (∏ i, aeval (w l i : ℚ_[p]) (Ring.multichoose (X + 1 : ℚ[X]) (τ i))) *
        exp (algebraMap ℚ_[p] K z * ∑ i, algebraMap ℚ_[p] K (w l i) * ℓ i)‖ ≤
      c⁻¹ ^ τ₀ * A * (‖((N / q)! : ℤ_[p])‖ ^ (q - 1) /
        c ^ ((range N).filter (¬q ∣ ·)).card) ^ (T + 1 - (τ₀ + ∑ i, τ i)) := by
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  obtain ⟨F, hF, hgauss, hFeval, hFjet⟩ :=
    exists_isRestricted_gaussNorm_le_and_evalAt_eq (zero_lt_one.trans_le hc) hx hA₀ hA τ₀ τ
  have h := hF.norm_evalAt_le_gaussNorm_mul_norm_factorial_pow hc hq
    (T := T + 1 - (τ₀ + ∑ i, τ i)) (fun j hj hqj t ht ↦ (hFjet t j
      ((IsUltrametricDist.norm_natCast_le_one K j).trans hc)).trans
        (sum_sum_eval_hasseDeriv_mul_div_mul_exp_eq_zero (hzero j hj hqj) (by omega))) z
  rw [hFeval _ ((PadicInt.norm_algebraMap_le_one z).trans hc)] at h
  exact h.trans (by gcongr)

/-- **The extrapolation bound for Yu's auxiliary functions with approximate zeros.** In the
setting of the exact bound on Yu's grid,
`Yu.norm_sum_mul_eval_hasseDeriv_mul_prod_aeval_multichoose_mul_exp_le_mul_norm_factorial_pow`
(in `TauCeti`), suppose only that the functions nearly vanish on Yu's grid of the `S` integers
`0 ≤ j < N` not divisible by `q`: `‖f(j; τ₀, τ)‖ ≤ ε` for every `(τ₀, τ)` with
`τ₀ + ∑ i, τ i ≤ T`. Suppose also that `‖ℓ i‖ ≤ Ξ p ^ (-1 / (p - 1))` with `Ξ ≥ 1`. Then at every
`p`-adic integer `z`, writing `M = T + 1 - τ₀ - ∑ i, τ i` for the multiplicity,

`‖f(z; τ₀, τ)‖ ≤ max (c⁻τ₀ A (‖⌊N / q⌋!‖ ^ (q - 1) / c ^ S) ^ M)`
`  (ε (c ^ (S - 1) / ‖(N - 1)!‖) ^ M (Ξ c max(N, 1)) ^ (M - 1))`.

The exponents are truncated subtractions. The near vanishing passes to the Hasse derivatives of
`z ↦ f(z; τ₀, τ)` through `TauCeti.norm_sum_algebraMap_prod_aeval_multichoose_mul_pow_mul_le`,
at the cost of a factor `Ξ` per derivative, and the Schwarz lemma with approximate zeros
`PowerSeries.IsRestricted.norm_evalAt_le_max_gaussNorm_mul_norm_factorial_pow` (Yu's Lemma 1.2)
extrapolates them. This is how Yu's proof of Lemma 2.3 proceeds, in (2.80)–(2.85): after a
logarithm has been eliminated (Yu's Lemma 2.2,
`Finset.norm_sum_mul_aeval_hasseDeriv_mul_exp_sub_sum_mul_exp_eliminate_log_le`), the functions
`f_{J,t}(s, τ)` are only small at the grid points, of norm at most `(L₋₁ + 1) ^ T ‖Θ‖ / ‖b_n‖`.
There `ℓ i = log (α_i ^ (p ^ κ) ζ ^ (r i)) / b_n`, and `Ξ = ‖b_n‖⁻¹` accounts for Yu's loss of
`ord_p b_n` per derivative in (2.83). -/
theorem norm_sum_mul_eval_hasseDeriv_mul_prod_aeval_multichoose_mul_exp_le_max_norm_factorial_pow
    {s : Finset κ} {c : ℝ} (hc : 1 ≤ c) {w : κ → ι → ℤ_[p]} {ℓ : ι → K}
    (hx : ∀ l ∈ s, ‖∑ i, algebraMap ℚ_[p] K (w l i) * ℓ i‖ * c <
      (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹))
    {Ξ : ℝ} (hΞ : 1 ≤ Ξ) (hℓ : ∀ i, ‖ℓ i‖ ≤ Ξ * (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹))
    {a : κ → K} {P : κ → K[X]} {A : ℝ} (hA₀ : 0 ≤ A)
    (hA : ∀ l ∈ s, ∀ j, ‖a l‖ * ‖(P l).coeff j‖ * c ^ j ≤ A) {q : ℕ} (hq : p.Coprime q)
    {N T : ℕ} {ε : ℝ}
    (happrox : ∀ j < N, ¬q ∣ j → ∀ (τ₀ : ℕ) (τ : ι → ℕ), τ₀ + ∑ i, τ i ≤ T →
      ‖∑ l ∈ s, a l * (hasseDeriv τ₀ (P l)).eval (j : K) *
        algebraMap ℚ_[p] K (∏ i, aeval (w l i : ℚ_[p]) (Ring.multichoose (X + 1 : ℚ[X]) (τ i))) *
        exp ((j : K) * ∑ i, algebraMap ℚ_[p] K (w l i) * ℓ i)‖ ≤ ε)
    (τ₀ : ℕ) (τ : ι → ℕ) (z : ℤ_[p]) :
    ‖∑ l ∈ s, a l * (hasseDeriv τ₀ (P l)).eval (algebraMap ℚ_[p] K z) *
        algebraMap ℚ_[p] K (∏ i, aeval (w l i : ℚ_[p]) (Ring.multichoose (X + 1 : ℚ[X]) (τ i))) *
        exp (algebraMap ℚ_[p] K z * ∑ i, algebraMap ℚ_[p] K (w l i) * ℓ i)‖ ≤
      max (c⁻¹ ^ τ₀ * A * (‖((N / q)! : ℤ_[p])‖ ^ (q - 1) /
          c ^ ((range N).filter (¬q ∣ ·)).card) ^ (T + 1 - (τ₀ + ∑ i, τ i)))
        (ε * (c ^ (((range N).filter (¬q ∣ ·)).card - 1) / ‖((N - 1)! : ℤ_[p])‖) ^
            (T + 1 - (τ₀ + ∑ i, τ i)) * (Ξ * c * max (N : ℝ) 1) ^ (T - (τ₀ + ∑ i, τ i))) := by
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  obtain ⟨F, hF, hgauss, hFeval, hFjet⟩ :=
    exists_isRestricted_gaussNorm_le_and_evalAt_eq (zero_lt_one.trans_le hc) hx hA₀ hA τ₀ τ
  have h := hF.norm_evalAt_le_max_gaussNorm_mul_norm_factorial_pow hc hq (N := N)
    (T := T + 1 - (τ₀ + ∑ i, τ i)) (ε := ε * (c ^ (((range N).filter (¬q ∣ ·)).card - 1) /
      ‖((N - 1)! : ℤ_[p])‖) ^ (T + 1 - (τ₀ + ∑ i, τ i)) *
        (Ξ * c * max (N : ℝ) 1) ^ (T - (τ₀ + ∑ i, τ i))) (fun j hj hqj k hk ↦ ?_) z
  · rw [hFeval _ ((PadicInt.norm_algebraMap_le_one z).trans hc)] at h
    exact h.trans (max_le_max (by gcongr) le_rfl)
  -- the jets of `F` on the grid, by the approximate transfer to the derivative system
  have hε : 0 ≤ ε := (norm_nonneg _).trans (happrox j hj hqj 0 0 (by simp))
  have hjet := norm_sum_sum_eval_hasseDeriv_mul_div_mul_exp_le hΞ hℓ (happrox j hj hqj)
    (τ₀ := τ₀) (τ := τ) (t := k) (by omega)
  rw [← hFjet k _ ((IsUltrametricDist.norm_natCast_le_one K j).trans hc)] at hjet
  have hR₁ : Ξ * c ≤ Ξ * c * max (N : ℝ) 1 :=
    le_mul_of_one_le_right (by positivity) (le_max_right _ _)
  have hR₂ : c * N ≤ Ξ * c * max (N : ℝ) 1 := by
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) hΞ |>.trans' (by gcongr; exact le_max_left _ _)
  calc _ ≤ Ξ ^ k * ε * c ^ k * ((c ^ (((range N).filter (¬q ∣ ·)).card - 1) /
          ‖((N - 1)! : ℤ_[p])‖) ^ (T + 1 - (τ₀ + ∑ i, τ i)) *
            (c * N) ^ (T + 1 - (τ₀ + ∑ i, τ i) - 1 - k)) := by gcongr
    _ = ε * (c ^ (((range N).filter (¬q ∣ ·)).card - 1) / ‖((N - 1)! : ℤ_[p])‖) ^
          (T + 1 - (τ₀ + ∑ i, τ i)) *
            ((Ξ * c) ^ k * (c * N) ^ (T + 1 - (τ₀ + ∑ i, τ i) - 1 - k)) := by ring
    _ ≤ ε * (c ^ (((range N).filter (¬q ∣ ·)).card - 1) / ‖((N - 1)! : ℤ_[p])‖) ^
          (T + 1 - (τ₀ + ∑ i, τ i)) * ((Ξ * c * max (N : ℝ) 1) ^ k *
            (Ξ * c * max (N : ℝ) 1) ^ (T + 1 - (τ₀ + ∑ i, τ i) - 1 - k)) := by gcongr
    _ = _ := by
        rw [← pow_add]
        congr 2
        omega

end Yu

end TauCeti
