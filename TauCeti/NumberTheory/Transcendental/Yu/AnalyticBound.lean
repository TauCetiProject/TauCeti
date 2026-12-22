/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Transcendental.Yu.Elimination
public import TauCeti.NumberTheory.Transcendental.Yu.Extrapolation
import Mathlib.Analysis.Normed.Algebra.Ultra
import Mathlib.RingTheory.Polynomial.Pochhammer
import TauCeti.Algebra.Polynomial.Taylor
import TauCeti.NumberTheory.Transcendental.Baker.Delta

/-!
# Yu's analytic upper bound for the auxiliary functions

In the main inductive argument of Yu's `p`-adic method for linear forms in logarithms, the
auxiliary function of a support class `t` at stage `J` is

`φ_{J,t}(z, τ) = ∑_λ p⁽ᴶ⁾(λ) Λ_J(z, τ) ∏ j, (α_j ^ (p ^ κ) ζ ^ r_j) ^ (λ_j z)`,
`Λ_J(z, τ) = Δ(q⁻ᴶ z + λ₋₁; L₋₁ + 1, λ₀ + 1, τ₀) ∏_{j < n} Δ(b_n λ_j - b_j λ_n; τ_j)`,

where `Δ(x; k, l, m)` is Baker's divided derivative `(1 / m!) (d / dx) ^ m (Δ(x; k) ^ l)`. Each step
of Yu's Lemma 2.3 assumes that `φ_{J,t}(s, τ)` vanishes at the integers `s` of a grid prime to the
auxiliary integer `q`, for all orders `|τ| ≤ T`, and bounds `φ_{J,t}(y, τ)` at every other `p`-adic
integer `y` (Yu 1990, (2.80)–(2.87)). This file proves that bound,
`TauCeti.Yu.norm_sum_mul_aeval_hasseDeriv_mul_exp_le_max_norm_factorial_pow`, by combining two
results already in Tau Ceti:

* Yu's Lemma 2.2,
  `Finset.norm_sum_mul_aeval_hasseDeriv_mul_exp_sub_sum_mul_exp_eliminate_log_le`: eliminating the
  logarithm of `α_n` changes `φ_{J,t}` into a function `f_{J,t}` at distance at most
  `ε = C (L₋₁ + 1) ^ T ‖Θ‖ / ‖b_n‖`, where `Θ = ∏ j, α_j ^ b_j - 1`. So `f_{J,t}` is at most `ε` on
  the grid, and `φ_{J,t}` is within `ε` of `f_{J,t}` everywhere.
* The extrapolation bound with approximate zeros,
  `Yu.norm_sum_mul_eval_hasseDeriv_mul_prod_aeval_multichoose_mul_exp_le_max_norm_factorial_pow`
  (in `TauCeti`), applied to `f_{J,t}`. Its input is a coefficient bound for the polynomials
  `P(z) = Δ(u z + λ₋₁; L₋₁ + 1) ^ (λ₀ + 1)` at radius `c ≥ 1`: since `k! Δ(X; k)` is the integer
  polynomial `(X + 1) ⋯ (X + k)`, the coefficients of `Δ(u X + m; k) ^ e` have norm at most
  `‖k!‖ ^ (-e)` when `u` and `m` are `p`-adic integers. This is Yu's normalization (2.81). The
  `τ₀`-th derivative of `P` is `u ^ τ₀` times the divided derivative in `Λ_J`, and `u = q⁻ᴶ` is a
  `p`-adic unit.

The result is the analytic half of the comparison in Yu's Lemma 2.3. The other half is a lower
bound for the nonzero algebraic values `φ_{J,t}(s, τ)`, through the polynomial evaluation bound
`IsDedekindDomain.HeightOneSpectrum.neg_log_valuation_aeval_mul_log_absNorm_le` (Yu's Lemma 1.3).

## Main results

* `TauCeti.Yu.norm_sum_mul_aeval_hasseDeriv_mul_exp_le_max_norm_factorial_pow`: if `φ_{J,t}`
  vanishes on Yu's grid, then at every `p`-adic integer `y`,
  `‖φ_{J,t}(y, τ)‖ ≤ max (extrapolation bound for f_{J,t}) ε`.

## References

* K. Yu, *Linear forms in p-adic logarithms. II*, Compositio Math. 74 (1990), 15–113, §2.4,
  (2.71)–(2.73), Lemma 2.2, and (2.80)–(2.87) in the proof of Lemma 2.3.
-/

public section

open Finset NormedSpace Polynomial
open scoped Nat

namespace TauCeti.Yu

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [Algebra ℚ K]
  [NormedAlgebra ℚ_[p] K]

/-- The polynomial `k! ^ e Δ(u X + m; k) ^ e` has `p`-adic integral coefficients when `u` and `m`
are `p`-adic integers. -/
private theorem norm_factorial_pow_mul_norm_coeff_le_one (u m : ℤ_[p]) (k e j : ℕ) :
    ‖(k ! : K)‖ ^ e * ‖(((Ring.multichoose (X + 1 : ℚ[X]) k ^ e).map (algebraMap ℚ K)).comp
      (C (algebraMap ℚ_[p] K u) * X + C (algebraMap ℚ_[p] K m))).coeff j‖ ≤ 1 := by
  set ψ : ℤ_[p] →+* K := (algebraMap ℚ_[p] K).comp (algebraMap ℤ_[p] ℚ_[p])
  have hpoly : C ((k ! : K) ^ e) * ((Ring.multichoose (X + 1 : ℚ[X]) k ^ e).map
      (algebraMap ℚ K)).comp (C (algebraMap ℚ_[p] K u) * X + C (algebraMap ℚ_[p] K m)) =
        (((ascPochhammer ℤ_[p] k).comp (C u * X + C (m + 1))) ^ e).map ψ := by
    have hk := congrArg (Polynomial.map (algebraMap ℚ K))
      (TauCeti.factorial_mul_multichoose_X_add_one k)
    simp only [Polynomial.map_mul, Polynomial.map_natCast, map_comp, ascPochhammer_map,
      Polynomial.map_add, map_X, Polynomial.map_one] at hk
    rw [Polynomial.map_pow, pow_comp, C_pow, C_eq_natCast, ← mul_pow, ← natCast_mul_comp, hk,
      Polynomial.map_pow, map_comp, ascPochhammer_map, comp_assoc]
    simp [ψ, add_comp, add_assoc, PadicInt.algebraMap_apply]
  have h := congrArg (fun P : K[X] ↦ ‖P.coeff j‖) hpoly
  simp only [coeff_C_mul, norm_mul, norm_pow, coeff_map] at h
  rw [h]
  simpa [ψ, norm_algebraMap'] using PadicInt.norm_le_one _

/-- At radius `c ≥ 1`, the weighted coefficients of `a Δ(u X + m; k) ^ e`, for `‖a‖ ≤ B` and
`e ≤ E`, are at most `B (c ^ k / ‖k!‖) ^ E`: Yu's normalization (2.81). -/
private theorem norm_mul_norm_coeff_mul_pow_le {c : ℝ} (hc : 1 ≤ c) {a : K} {B : ℝ}
    (ha : ‖a‖ ≤ B) (u m : ℤ_[p]) {k e E : ℕ} (he : e ≤ E) (j : ℕ) :
    ‖a‖ * ‖(((Ring.multichoose (X + 1 : ℚ[X]) k ^ e).map (algebraMap ℚ K)).comp
      (C (algebraMap ℚ_[p] K u) * X + C (algebraMap ℚ_[p] K m))).coeff j‖ * c ^ j ≤
        B * (c ^ k / ‖(k ! : ℤ_[p])‖) ^ E := by
  set P := ((Ring.multichoose (X + 1 : ℚ[X]) k ^ e).map (algebraMap ℚ K)).comp
    (C (algebraMap ℚ_[p] K u) * X + C (algebraMap ℚ_[p] K m))
  have hB : 0 ≤ B := (norm_nonneg _).trans ha
  have hk : 0 < ‖(k ! : ℤ_[p])‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k))
  have hkK : ‖(k ! : K)‖ = ‖(k ! : ℤ_[p])‖ := by
    rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap', PadicInt.norm_def,
      PadicInt.coe_natCast]
  have hbase : 1 ≤ c ^ k / ‖(k ! : ℤ_[p])‖ := by
    rw [le_div_iff₀ hk, one_mul]
    exact (PadicInt.norm_le_one _).trans (one_le_pow₀ hc)
  have hdeg : P.natDegree ≤ k * e := by
    refine natDegree_comp_le.trans ?_
    have h1 : (C (algebraMap ℚ_[p] K u) * X + C (algebraMap ℚ_[p] K m)).natDegree ≤ 1 :=
      natDegree_linear_le
    have h2 : ((Ring.multichoose (X + 1 : ℚ[X]) k ^ e).map (algebraMap ℚ K)).natDegree ≤ k * e := by
      refine natDegree_map_le.trans ?_
      rw [natDegree_pow, natDegree_multichoose_X_add_one, mul_comm]
    calc _ ≤ k * e * 1 := Nat.mul_le_mul h2 h1
      _ = k * e := mul_one _
  by_cases hj : j ≤ k * e
  · have hcoeff : ‖P.coeff j‖ ≤ (‖(k ! : ℤ_[p])‖ ^ e)⁻¹ := by
      have h := norm_factorial_pow_mul_norm_coeff_le_one (K := K) u m k e j
      rw [hkK] at h
      rw [← one_div, le_div_iff₀ (pow_pos hk e), mul_comm]
      exact h
    calc ‖a‖ * ‖P.coeff j‖ * c ^ j ≤ B * (‖(k ! : ℤ_[p])‖ ^ e)⁻¹ * c ^ (k * e) := by
          gcongr
      _ = B * (c ^ k / ‖(k ! : ℤ_[p])‖) ^ e := by rw [div_pow, pow_mul]; ring
      _ ≤ B * (c ^ k / ‖(k ! : ℤ_[p])‖) ^ E := by
          gcongr
  · rw [coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt (not_le.1 hj)), norm_zero, mul_zero,
      zero_mul]
    exact mul_nonneg hB (by positivity)

omit [Algebra ℚ K] in
/-- The exponents of Yu's functions with one logarithm eliminated, written with the integers
`b_n λ j - b j λ_n` and the logarithms divided by `b_n`. -/
private theorem sum_algebraMap_mul_div_eq {ι : Type*} [Fintype ι] {b : Option ι → ℤ}
    (hb : (b none : K) ≠ 0) (l : Option ι → ℤ) (L : ι → K) :
    ∑ j, algebraMap ℚ_[p] K (((b none * l (some j) - b (some j) * l none : ℤ) : ℤ_[p]) : ℚ_[p]) *
        (L j / (b none : K)) =
      ∑ j, ((l (some j) : K) - (b (some j) : K) / (b none : K) * (l none : K)) * L j := by
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [PadicInt.coe_intCast, map_intCast]
  push_cast
  field_simp

variable [CompleteSpace K] {ι κ : Type*} [Fintype ι]

omit [CompleteSpace K] in
/-- With the polynomials `P_i = Δ(u X + m i; M) ^ (e i)`, the functions of the extrapolation bound
are `u ^ τ₀` times Yu's functions `f_{J,t}(y, τ)`, in which one logarithm is eliminated. -/
private theorem sum_mul_eval_hasseDeriv_comp_mul_exp_eq (s : Finset κ) {b : Option ι → ℤ}
    (hb : (b none : K) ≠ 0) (l : κ → Option ι → ℤ) (L : ι → K) (a : κ → K) (u : ℤ_[p])
    (m : κ → ℤ_[p]) (M : ℕ) (e : κ → ℕ) (τ₀ : ℕ) (τ : ι → ℕ) (y : ℤ_[p]) :
    ∑ i ∈ s, a i * (hasseDeriv τ₀ (((Ring.multichoose (X + 1 : ℚ[X]) M ^ e i).map
          (algebraMap ℚ K)).comp
            (C (algebraMap ℚ_[p] K u) * X + C (algebraMap ℚ_[p] K (m i))))).eval
          (algebraMap ℚ_[p] K y) *
        algebraMap ℚ_[p] K (∏ j, aeval ((((b none * l i (some j) - b (some j) * l i none : ℤ) :
          ℤ_[p]) : ℚ_[p])) (Ring.multichoose (X + 1 : ℚ[X]) (τ j))) *
        exp (algebraMap ℚ_[p] K y * ∑ j, algebraMap ℚ_[p] K
          (((b none * l i (some j) - b (some j) * l i none : ℤ) : ℤ_[p]) : ℚ_[p]) *
            (L j / (b none : K))) =
      algebraMap ℚ_[p] K u ^ τ₀ * ∑ i ∈ s, a i * algebraMap ℚ_[p] K
        (aeval ((u * y + m i : ℤ_[p]) : ℚ_[p])
            (hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) M ^ e i)) *
          ∏ j, aeval ((b none * l i (some j) - b (some j) * l i none : ℤ) : ℚ_[p])
            (Ring.multichoose (X + 1 : ℚ[X]) (τ j))) *
        exp (algebraMap ℚ_[p] K y * ∑ j : ι,
          ((l i (some j) : K) - (b (some j) : K) / (b none : K) * (l i none : K)) * L j) := by
  rw [mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  have harg : algebraMap ℚ_[p] K u * algebraMap ℚ_[p] K y + algebraMap ℚ_[p] K (m i) =
      algebraMap ℚ_[p] K ((u * y + m i : ℤ_[p]) : ℚ_[p]) := by
    simp only [PadicInt.coe_add, PadicInt.coe_mul, map_add, map_mul]
  -- `P(u X + m) = (P(X + m))(u X)`, whose Hasse derivatives are given by Taylor expansion
  have hcomp (P : K[X]) : P.comp (C (algebraMap ℚ_[p] K u) * X + C (algebraMap ℚ_[p] K (m i))) =
      (taylor (algebraMap ℚ_[p] K (m i)) P).comp (C (algebraMap ℚ_[p] K u) * X) := by
    rw [taylor_apply, comp_assoc, add_comp, X_comp, C_comp]
  rw [sum_algebraMap_mul_div_eq hb, hcomp, eval_hasseDeriv_comp_C_mul_X, ← taylor_coeff,
    taylor_taylor, taylor_coeff, hasseDeriv_map, harg, eval_map_algebraMap, aeval_algebraMap_apply,
    map_mul (algebraMap ℚ_[p] K) (aeval _ _)]
  simp only [PadicInt.coe_intCast]
  ring

omit [Algebra ℚ K] in
/-- Yu's Lemma 2.2 at the points `u y + m i`: eliminating the logarithm of `β none` from `φ`
changes it by at most `C (L₁ + 1) ^ T ‖Θ‖ / ‖b_n‖` for `τ₀ ≤ T`. -/
private theorem norm_sum_mul_aeval_hasseDeriv_mul_exp_sub_le {s : Finset κ}
    {β : Option ι → K} {ζ : K} (hζ : IsOfFinOrder ζ) {N : ℕ} {r : Option ι → ℕ}
    (hα : ∀ j, ‖β j ^ N * ζ ^ r j - 1‖ < amiceRadius p 0) {b : Option ι → ℤ}
    (hb : (b none : K) ≠ 0) (hb_le : ∀ j : ι, ‖(b (some j) : K)‖ ≤ ‖(b none : K)‖)
    {l : κ → Option ι → ℤ} {a : κ → K} {C : ℝ} (hC : 0 ≤ C) (ha : ∀ i ∈ s, ‖a i‖ ≤ C)
    (u : ℤ_[p]) (m : κ → ℤ_[p]) (L₁ : ℕ) (e : κ → ℕ) {T τ₀ : ℕ} (hτ₀ : τ₀ ≤ T) (τ : ι → ℕ)
    (y : ℤ_[p]) :
    ‖∑ i ∈ s, a i * algebraMap ℚ_[p] K
        (aeval ((u * y + m i : ℤ_[p]) : ℚ_[p])
            (hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) (L₁ + 1) ^ e i)) *
          ∏ j, aeval ((b none * l i (some j) - b (some j) * l i none : ℤ) : ℚ_[p])
            (Ring.multichoose (X + 1 : ℚ[X]) (τ j))) *
        exp (algebraMap ℚ_[p] K y * ∑ j, (l i j : K) * log (β j ^ N * ζ ^ r j)) -
      ∑ i ∈ s, a i * algebraMap ℚ_[p] K
        (aeval ((u * y + m i : ℤ_[p]) : ℚ_[p])
            (hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) (L₁ + 1) ^ e i)) *
          ∏ j, aeval ((b none * l i (some j) - b (some j) * l i none : ℤ) : ℚ_[p])
            (Ring.multichoose (X + 1 : ℚ[X]) (τ j))) *
        exp (algebraMap ℚ_[p] K y * ∑ j : ι, ((l i (some j) : K) - (b (some j) : K) /
          (b none : K) * (l i none : K)) * log (β (some j) ^ N * ζ ^ r (some j)))‖ ≤
      C * (L₁ + 1) ^ T * ‖∏ j, β j ^ b j - 1‖ / ‖(b none : K)‖ := by
  have h := s.norm_sum_mul_aeval_hasseDeriv_mul_exp_sub_sum_mul_exp_eliminate_log_le hζ hα b
    hb hb_le hC ha (L₁ + 1) τ₀ τ e (fun i ↦ u * y + m i)
    (fun i j ↦ ((b none * l i (some j) - b (some j) * l i none : ℤ) : ℤ_[p])) l
    (y := algebraMap ℚ_[p] K y)
    (by rw [norm_algebraMap', ← PadicInt.norm_def]; exact y.norm_le_one)
  simp only [PadicInt.coe_intCast] at h
  refine h.trans ?_
  push_cast
  gcongr
  linarith [(Nat.cast_nonneg L₁ : (0 : ℝ) ≤ L₁)]

/-- **Yu's analytic upper bound for `φ_{J,t}`.** Let `ζ` be a root of unity such that each
`β j ^ N ζ ^ r j` lies in the exponential disc, let `‖b (some j)‖ ≤ ‖b none‖ ≠ 0` and
`Θ = ∏ j, β j ^ b j - 1`. For `y ∈ ℤ_p`, `τ₀ ∈ ℕ` and `τ ∈ ℕ ^ ι` consider

`φ(y; τ₀, τ) = ∑_{i ∈ s} a i Δ(u y + m i; L₁ + 1, e i, τ₀)`
`  ∏ j, Δ(b_n λ_{i j} - b_j λ_{i n}; τ j) exp (y ∑ j, λ_{i j} log (β j ^ N ζ ^ r j))`,

where `λ_{i j} = l i j`, `b_n = b none`, `λ_{i n} = l i none`, `‖a i‖ ≤ C`, `e i ≤ E`,
`m i ∈ ℤ_p` and `u ∈ ℤ_p` is a unit. Suppose that, after eliminating the logarithm of `β none`,
the exponents `γ_i = ∑ j, (λ_{i j} - (b_j / b_n) λ_{i n}) log (β j ^ N ζ ^ r j)` satisfy
`‖γ_i‖ c < p ^ (-1 / (p - 1))` for some `c ≥ 1`, and that
`‖log (β j ^ N ζ ^ r j)‖ ≤ Ξ ‖b_n‖ p ^ (-1 / (p - 1))` with `Ξ ≥ 1`. If `φ(j; τ₀, τ) = 0` at every
integer `0 ≤ j < N'` not divisible by an integer `q` prime to `p`, a grid of `S` points, and for
every `(τ₀, τ)` with `τ₀ + ∑ j, τ j ≤ T`, then at every `y ∈ ℤ_p` and every such `(τ₀, τ)`,
writing `m' = T + 1 - τ₀ - ∑ j, τ j` and `ε = C (L₁ + 1) ^ T ‖Θ‖ / ‖b_n‖`,

`‖φ(y; τ₀, τ)‖ ≤ max (max (c⁻τ₀ C (c ^ (L₁ + 1) / ‖(L₁ + 1)!‖) ^ E`
`  (‖⌊N' / q⌋!‖ ^ (q - 1) / c ^ S) ^ m') (ε (c ^ (S - 1) / ‖(N' - 1)!‖) ^ m'`
`  (Ξ c max(N', 1)) ^ (m' - 1))) ε`.

The exponents are truncated subtractions. This is the bound (2.80)–(2.87) in the proof of Yu's
Lemma 2.3, where `s` is the support class `𝒞_t^(J)`, `a i = p^(J)(λ)`, `u = q⁻ᴶ`, `m i = λ₋₁`,
`L₁ = L₋₁`, `e i = λ₀ + 1`, `N = p ^ κ` and `c = p ^ θ`, so that `φ` is Yu's `φ_{J,t}`. The first
two terms of the maximum are the extrapolation bound with approximate zeros for the function
`f_{J,t}` in which the logarithm of `β none` is eliminated, and `ε` is the error of Yu's
Lemma 2.2 (`Finset.norm_sum_mul_aeval_hasseDeriv_mul_exp_sub_sum_mul_exp_eliminate_log_le`). -/
theorem norm_sum_mul_aeval_hasseDeriv_mul_exp_le_max_norm_factorial_pow {s : Finset κ}
    {β : Option ι → K} {ζ : K} (hζ : IsOfFinOrder ζ) {N : ℕ} {r : Option ι → ℕ}
    (hα : ∀ j, ‖β j ^ N * ζ ^ r j - 1‖ < amiceRadius p 0) {b : Option ι → ℤ}
    (hb : (b none : K) ≠ 0) (hb_le : ∀ j : ι, ‖(b (some j) : K)‖ ≤ ‖(b none : K)‖)
    {l : κ → Option ι → ℤ} {c : ℝ} (hc : 1 ≤ c)
    (hx : ∀ i ∈ s, ‖∑ j : ι, ((l i (some j) : K) - (b (some j) : K) / (b none : K) *
      (l i none : K)) * log (β (some j) ^ N * ζ ^ r (some j))‖ * c < (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹))
    {Ξ : ℝ} (hΞ : 1 ≤ Ξ) (hℓ : ∀ j : ι, ‖log (β (some j) ^ N * ζ ^ r (some j))‖ ≤
      Ξ * ‖(b none : K)‖ * (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹))
    {a : κ → K} {C : ℝ} (hC : 0 ≤ C) (ha : ∀ i ∈ s, ‖a i‖ ≤ C) {u : ℤ_[p]} (hu : ‖u‖ = 1)
    {m : κ → ℤ_[p]} {L₁ : ℕ} {e : κ → ℕ} {E : ℕ} (he : ∀ i ∈ s, e i ≤ E) {q : ℕ}
    (hq : p.Coprime q) {N' T : ℕ}
    (hzero : ∀ j < N', ¬q ∣ j → ∀ (τ₀ : ℕ) (τ : ι → ℕ), τ₀ + ∑ i, τ i ≤ T →
      ∑ i ∈ s, a i * algebraMap ℚ_[p] K
          (aeval ((u * j + m i : ℤ_[p]) : ℚ_[p])
              (hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) (L₁ + 1) ^ e i)) *
            ∏ j, aeval ((b none * l i (some j) - b (some j) * l i none : ℤ) : ℚ_[p])
              (Ring.multichoose (X + 1 : ℚ[X]) (τ j))) *
          exp ((j : K) * ∑ j, (l i j : K) * log (β j ^ N * ζ ^ r j)) = 0)
    {τ₀ : ℕ} {τ : ι → ℕ} (hτ : τ₀ + ∑ i, τ i ≤ T) (y : ℤ_[p]) :
    ‖∑ i ∈ s, a i * algebraMap ℚ_[p] K
          (aeval ((u * y + m i : ℤ_[p]) : ℚ_[p])
              (hasseDeriv τ₀ (Ring.multichoose (X + 1 : ℚ[X]) (L₁ + 1) ^ e i)) *
            ∏ j, aeval ((b none * l i (some j) - b (some j) * l i none : ℤ) : ℚ_[p])
              (Ring.multichoose (X + 1 : ℚ[X]) (τ j))) *
          exp (algebraMap ℚ_[p] K y * ∑ j, (l i j : K) * log (β j ^ N * ζ ^ r j))‖ ≤
      max (max (c⁻¹ ^ τ₀ * (C * (c ^ (L₁ + 1) / ‖((L₁ + 1)! : ℤ_[p])‖) ^ E) *
          (‖((N' / q)! : ℤ_[p])‖ ^ (q - 1) / c ^ ((range N').filter (¬q ∣ ·)).card) ^
            (T + 1 - (τ₀ + ∑ i, τ i)))
        (C * (L₁ + 1) ^ T * ‖∏ j, β j ^ b j - 1‖ / ‖(b none : K)‖ *
          (c ^ (((range N').filter (¬q ∣ ·)).card - 1) / ‖((N' - 1)! : ℤ_[p])‖) ^
            (T + 1 - (τ₀ + ∑ i, τ i)) * (Ξ * c * max (N' : ℝ) 1) ^ (T - (τ₀ + ∑ i, τ i))))
        (C * (L₁ + 1) ^ T * ‖∏ j, β j ^ b j - 1‖ / ‖(b none : K)‖) := by
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  set ε := C * (L₁ + 1) ^ T * ‖∏ j, β j ^ b j - 1‖ / ‖(b none : K)‖
  have hbn : 0 < ‖(b none : K)‖ := norm_pos_iff.2 hb
  have hu' : ‖algebraMap ℚ_[p] K u‖ = 1 := by rw [norm_algebraMap', ← PadicInt.norm_def, hu]
  -- Yu's Lemma 2.2: `φ` and the function `f` with one logarithm eliminated differ by at most `ε`
  have helim (y : ℤ_[p]) (τ₀ : ℕ) (τ : ι → ℕ) (hτ₀ : τ₀ ≤ T) :=
    norm_sum_mul_aeval_hasseDeriv_mul_exp_sub_le hζ hα hb hb_le (l := l) hC ha u m L₁ e hτ₀ τ y
  -- the extrapolation bound, for the polynomials `Δ(u X + m i; L₁ + 1) ^ (e i)`
  have hext :=
    norm_sum_mul_eval_hasseDeriv_mul_prod_aeval_multichoose_mul_exp_le_max_norm_factorial_pow
    (s := s) hc (w := fun i j ↦ ((b none * l i (some j) - b (some j) * l i none : ℤ) : ℤ_[p]))
    (ℓ := fun j ↦ log (β (some j) ^ N * ζ ^ r (some j)) / (b none : K))
    (fun i hi ↦ by rw [sum_algebraMap_mul_div_eq hb]; exact hx i hi) hΞ
    (fun j ↦ by
      rw [norm_div, div_le_iff₀ hbn]
      exact (hℓ j).trans_eq (by ring))
    (a := a) (P := fun i ↦
      ((Ring.multichoose (X + 1 : ℚ[X]) (L₁ + 1) ^ e i).map (algebraMap ℚ K)).comp
      (Polynomial.C (algebraMap ℚ_[p] K u) * X + Polynomial.C (algebraMap ℚ_[p] K (m i))))
    (A := C * (c ^ (L₁ + 1) / ‖((L₁ + 1)! : ℤ_[p])‖) ^ E) (by positivity)
    (fun i hi j ↦ norm_mul_norm_coeff_mul_pow_le hc (ha i hi) u (m i) (he i hi) j) hq (N := N')
    (T := T) (ε := ε) (fun j hj hqj τ₀ τ hτ ↦ by
      have h := sum_mul_eval_hasseDeriv_comp_mul_exp_eq s hb l
        (fun j ↦ log (β (some j) ^ N * ζ ^ r (some j))) a u m (L₁ + 1) e τ₀ τ (j : ℤ_[p])
      simp only [PadicInt.coe_natCast, map_natCast] at h
      rw [h, norm_mul, norm_pow, hu', one_pow, one_mul]
      have h1 := helim (j : ℤ_[p]) τ₀ τ (by omega)
      simp only [PadicInt.coe_natCast, map_natCast] at h1
      rwa [hzero j hj hqj τ₀ τ hτ, zero_sub, norm_neg] at h1) τ₀ τ y
  rw [sum_mul_eval_hasseDeriv_comp_mul_exp_eq s hb l _ a u m (L₁ + 1) e τ₀ τ y, norm_mul,
    norm_pow, hu', one_pow, one_mul] at hext
  -- `φ = f + (φ - f)`, and the norm is ultrametric
  refine (le_of_eq (congrArg norm (add_sub_cancel _ _).symm)).trans
    ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max hext ?_))
  exact helim y τ₀ τ (by omega)

end TauCeti.Yu
