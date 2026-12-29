/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
public import TauCeti.Analysis.OrthogonalPolynomials.Zeros
public import TauCeti.Analysis.Polynomial.RootMeasure
public import TauCeti.Analysis.SpecialFunctions.Jacobi.Measure
public import TauCeti.RingTheory.Polynomial.Jacobi.Basic
import Mathlib.Algebra.Polynomial.Splits
import TauCeti.Analysis.OrthogonalPolynomials.Jacobi
import TauCeti.Analysis.Polynomial.RootMeasure.ThreeTerm
import TauCeti.RingTheory.Polynomial.Jacobi.Derivative
import TauCeti.RingTheory.Polynomial.Jacobi.MonicRecurrence

/-!
# Zeros of the Jacobi polynomials

The zeros of `Pₙ^{(α,β)}` for `α, β > -1` give distinct quadrature nodes strictly between
the endpoints of the Jacobi interval. The general location theorem for monic orthogonal
polynomials applies because the Jacobi weight is concentrated on `(-1, 1)`.

For `α, β ≥ -1` with `α + β > -2`, as `n → ∞` the zeros of `Pₙ^{(α,β)}` are distributed by the
arcsine law `dx / (π √(1 - x²))` of `[-1, 1]`, that is `π⁻¹ • Polynomial.Chebyshev.measureT`,
with a limit that does not depend on `α` and `β`: the average of a continuous function over the
zeros tends to its integral against the arcsine law. For `α, β > -1`, where the Jacobi weight
has finite mass, this is not the limit of Gauss–Jacobi quadrature, which weights each zero by
its Christoffel number and converges to the Jacobi weight itself.

At the end points `±1` the Jacobi equation is a relation between the value and the first derivative
of `Pₙ^{(α,β)}`. For `α, β > -1`, written in terms of the zeros `xᵢ`, it gives the sums of the
positive numbers `1 / (1 - xᵢ)` and `1 / (1 + xᵢ)`, hence a lower bound of order `1 / n²` for the
distance of every zero from the end points.

## Main results

* `Polynomial.roots_jacobi`: for `α, β > -1`, `Pₙ^{(α,β)}` has `n` simple zeros in `(-1, 1)`.
* `Polynomial.tendsto_integral_rootMeasure_jacobi`: for `α, β ≥ -1` with `α + β > -2`, the
  root-counting measures of `Pₙ^{(α,β)}` converge to the arcsine law, tested against continuous
  functions.
* `TauCeti.OrthogonalPolynomials.sum_inv_one_sub_zeros_jacobiMeasure` and
  `TauCeti.OrthogonalPolynomials.sum_inv_one_add_zeros_jacobiMeasure`: for `α, β > -1`, the sums of
  `1 / (1 - xᵢ)` and of `1 / (1 + xᵢ)` over the zeros of `Pₙ^{(α,β)}`.
* `TauCeti.OrthogonalPolynomials.inv_one_sub_zeros_jacobiMeasure_le` and
  `TauCeti.OrthogonalPolynomials.inv_one_add_zeros_jacobiMeasure_le`: the resulting bounds for the
  distance of a zero from the end points.

## Proof of the limit

Divided by its leading coefficient, `Pₙ^{(α,β)}` is the `n`-th polynomial of the monic
three-term recurrence of `Polynomial.jacobi_eq_C_mul_monicThreeTerm`, whose coefficients satisfy
`a_k → 0` and `c_k → 1/4`. The arcsine law for recurrences with convergent coefficients,
`Polynomial.tendsto_integral_rootMeasure_monicThreeTerm`, applies with centre `0` and
`b = 1/2`.

## References

* G. Szegő, *Orthogonal Polynomials*, AMS Colloquium Publications 23, 4th ed., 1975,
  Theorem 12.7.2.
* P. G. Nevai, *Orthogonal Polynomials*, Mem. Amer. Math. Soc. 213 (1979), §5, Theorem 3.
* *NIST Digital Library of Mathematical Functions*, <https://dlmf.nist.gov/18>, §§18.2(vi),
  18.9, 18.16(ii).
-/

public section

open TauCeti.OrthogonalPolynomials Filter Topology Real

namespace Polynomial

/-- For `α, β > -1`, the Jacobi polynomial `Pₙ^{(α,β)}` has `n` simple real roots,
all in `(-1, 1)`. -/
theorem roots_jacobi {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    (jacobi α β n).roots.Nodup ∧ (jacobi α β n).roots.card = n ∧
      ∀ x ∈ (jacobi α β n).roots, x ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hμ := isOrthogonalityMeasure_jacobiMeasure hα hβ
  obtain ⟨c, hc, heq⟩ := (isOrthogonal_iff hμ _).mp (isOrthogonal_jacobi hα hβ) n
  rw [heq, roots_C_mul _ hc]
  refine ⟨hμ.nodup_roots_monic n, hμ.card_roots_monic n, fun x hx ↦ ?_⟩
  obtain ⟨i, rfl⟩ := hμ.mem_roots_monic_iff.mp hx
  exact hμ.zeros_mem_Ioo ((ae_mem_Ioo_jacobiMeasure α β).mono fun _ hx ↦
    Set.Ioo_subset_Icc_self hx) n i

/-- The diagonal coefficients `a_k` of the monic recurrence of `Pₙ^{(α,β)}` in
`Polynomial.jacobi_eq_C_mul_monicThreeTerm` tend to `0`: for `k ≥ 1`, `a_k` is `g (1 / k)` for
the function `g t = (β² - α²) t² / ((2 + (α + β) t) (2 + (α + β + 2) t))`, continuous at `0`
with `g 0 = 0`. -/
private lemma tendsto_jacobi_recurrence_diag (α β : ℝ) :
    Tendsto (fun k : ℕ => if k = 0 then (β - α) / (α + β + 2)
      else (β ^ 2 - α ^ 2) / ((2 * k + α + β) * (2 * k + α + β + 2))) atTop (𝓝 0) := by
  have hg : ContinuousAt (fun t : ℝ ↦ (β ^ 2 - α ^ 2) * t ^ 2 /
      ((2 + (α + β) * t) * (2 + (α + β + 2) * t))) 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  have hlim := hg.tendsto.comp (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [zero_pow two_ne_zero, mul_zero, zero_div] at hlim
  refine hlim.congr' (eventually_atTop.2 ⟨1, fun k hk ↦ ?_⟩)
  have : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  simp only [Function.comp_apply, ite_eq_right (by omega : k ≠ 0)]
  field_simp
  ring

/-- The off-diagonal coefficients `c_k` of the monic recurrence of `Pₙ^{(α,β)}` in
`Polynomial.jacobi_eq_C_mul_monicThreeTerm` tend to `1/4`: for `k ≥ 2`, `c_k` is `g (1 / k)` for
the function `g t = 4 (1 + α t) (1 + β t) (1 + (α + β) t) / (u² (u² - t²))` with
`u = 2 + (α + β) t`, continuous at `0` with `g 0 = 1/4`. -/
private lemma tendsto_jacobi_recurrence_offDiag (α β : ℝ) :
    Tendsto (fun k : ℕ => if k = 1 then 4 * (1 + α) * (1 + β) / ((α + β + 2) ^ 2 * (α + β + 3))
      else 4 * k * (k + α) * (k + β) * (k + α + β) /
        ((2 * k + α + β) ^ 2 * ((2 * k + α + β) ^ 2 - 1))) atTop (𝓝 (1 / 4)) := by
  set g : ℝ → ℝ := fun t ↦ 4 * (1 + α * t) * (1 + β * t) * (1 + (α + β) * t) /
    ((2 + (α + β) * t) ^ 2 * ((2 + (α + β) * t) ^ 2 - t ^ 2)) with hg_def
  have hg : ContinuousAt g 0 := ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  have hg₀ : g 0 = 1 / 4 := by norm_num [g]
  have hlim := hg.tendsto.comp (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [hg₀] at hlim
  refine hlim.congr' (eventually_atTop.2 ⟨2, fun k hk ↦ ?_⟩)
  have : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  simp only [Function.comp_apply, hg_def, ite_eq_right (by omega : k ≠ 1)]
  field_simp
  ring

/-- The off-diagonal coefficients `c_k` of the monic recurrence of `Pₙ^{(α,β)}` in
`Polynomial.jacobi_eq_C_mul_monicThreeTerm` are nonnegative from `k = 1` on when
`α, β ≥ -1`. -/
private lemma jacobi_recurrence_offDiag_nonneg {α β : ℝ} (hα : -1 ≤ α) (hβ : -1 ≤ β) (k : ℕ) :
    0 ≤ (if k + 1 = 1 then 4 * (1 + α) * (1 + β) / ((α + β + 2) ^ 2 * (α + β + 3))
      else 4 * ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) + α) * ((k + 1 : ℕ) + β) * ((k + 1 : ℕ) + α + β) /
        ((2 * ((k + 1 : ℕ) : ℝ) + α + β) ^ 2 * ((2 * ((k + 1 : ℕ) : ℝ) + α + β) ^ 2 - 1))) := by
  split_ifs with hk
  · have h₁ : 0 ≤ 1 + α := by linarith
    have h₂ : 0 ≤ 1 + β := by linarith
    have h₃ : 0 ≤ α + β + 3 := by linarith
    positivity
  · have hk₂ : (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 1)
    have h₁ : 0 ≤ ((k + 1 : ℕ) : ℝ) + α := by linarith
    have h₂ : 0 ≤ ((k + 1 : ℕ) : ℝ) + β := by linarith
    have h₃ : 0 ≤ ((k + 1 : ℕ) : ℝ) + α + β := by linarith
    have h₄ : 0 ≤ (2 * ((k + 1 : ℕ) : ℝ) + α + β) ^ 2 - 1 := by nlinarith
    positivity

/-- **The arcsine law for the zeros of the Jacobi polynomials** (Szegő, Theorem 12.7.2). For
`α, β ≥ -1` with `α + β > -2`, in particular for `α, β > -1`, and every continuous `f`, the
average of `f` over the zeros of `Pₙ^{(α,β)}` tends to the integral of `f` against the arcsine
law `π⁻¹ • measureT` of `[-1, 1]`. The limit does not depend on `α` and `β`. -/
theorem tendsto_integral_rootMeasure_jacobi {α β : ℝ} (hα : -1 ≤ α) (hβ : -1 ≤ β)
    (h : -2 < α + β) {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun n : ℕ ↦ ∫ x, f x ∂(jacobi α β n).rootMeasure) atTop
      (𝓝 (π⁻¹ * ∫ x, f x ∂Chebyshev.measureT)) := by
  have h4 : (1 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
  -- The nonnegativity is elaborated last, once `hβb` has fixed the coefficients.
  have hlim := tendsto_integral_rootMeasure_monicThreeTerm
    (by exact jacobi_recurrence_offDiag_nonneg hα hβ) (tendsto_jacobi_recurrence_diag α β)
    (h4 ▸ tendsto_jacobi_recurrence_offDiag α β) hf
  simp only [zero_add, one_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    mul_inv_cancel₀, one_mul] at hlim
  refine hlim.congr fun n ↦ ?_
  conv_rhs => rw [jacobi_eq_C_mul_monicThreeTerm h n]
  rw [rootMeasure_C_mul _ (leadingCoeff_jacobi_ne_zero_real h n)]

end Polynomial

namespace TauCeti.OrthogonalPolynomials

open Polynomial

variable {α β : ℝ}

/-! ### The distance of the zeros from the end points -/

/-- For `α, β > -1` the zeros of the orthogonal polynomials of the Jacobi measure lie in
`(-1, 1)`. -/
private theorem zeros_jacobiMeasure_mem_Ioo (hα : -1 < α) (hβ : -1 < β) (n : ℕ) (i : Fin n) :
    zeros (jacobiMeasure α β) n i ∈ Set.Ioo (-1 : ℝ) 1 := by
  refine (roots_jacobi hα hβ n).2.2 _ ?_
  rw [(isOrthogonal_jacobi hα hβ).roots_eq_map_zeros (isOrthogonalityMeasure_jacobiMeasure hα hβ)]
  exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)

/-- Outside `(-1, 1)` the Jacobi polynomial `Pₙ^{(α,β)}` does not vanish, and its logarithmic
derivative is `∑ 1 / (x - xᵢ)`, where the `xᵢ` are its zeros. -/
private theorem eval_jacobi_ne_zero_and_eval_derivative_jacobi (hα : -1 < α) (hβ : -1 < β) (n : ℕ)
    {x : ℝ} (hx : x ∉ Set.Ioo (-1 : ℝ) 1) :
    (jacobi α β n).eval x ≠ 0 ∧ (derivative (jacobi α β n)).eval x =
      (jacobi α β n).eval x * ∑ i, (x - zeros (jacobiMeasure α β) n i)⁻¹ := by
  have hJ := isOrthogonal_jacobi hα hβ
  have hroots := roots_jacobi hα hβ n
  have h0 : (jacobi α β n).eval x ≠ 0 := fun h ↦
    hx (hroots.2.2 x ((mem_roots (hJ.ne_zero n)).2 h))
  refine ⟨h0, ?_⟩
  rw [(splits_iff_card_roots.2 (hroots.2.1.trans (hJ.natDegree_eq n).symm)
    ).eval_derivative_eq_eval_mul_sum h0,
    hJ.roots_eq_map_zeros (isOrthogonalityMeasure_jacobiMeasure hα hβ), Multiset.map_map]
  simp only [Function.comp_def, one_div, Finset.sum]

/-- **The sum of the inverse distances of the zeros from `1`.** For `α, β > -1` the zeros `xᵢ` of
`Pₙ^{(α,β)}` satisfy `∑ 1 / (1 - xᵢ) = n (n + α + β + 1) / (2 (α + 1))`, by the Jacobi equation at
`x = 1`. -/
theorem sum_inv_one_sub_zeros_jacobiMeasure (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    ∑ i, (1 - zeros (jacobiMeasure α β) n i)⁻¹ = n * (n + α + β + 1) / (2 * (α + 1)) := by
  obtain ⟨h0, hd⟩ := eval_jacobi_ne_zero_and_eval_derivative_jacobi hα hβ n (x := 1) (by simp)
  have hode := congrArg (eval 1) (one_sub_X_sq_mul_derivative_derivative_jacobi α β n)
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_zero,
    hd] at hode
  rw [eq_div_iff (by linarith)]
  exact mul_left_cancel₀ h0 (by linear_combination -hode)

/-- **The sum of the inverse distances of the zeros from `-1`.** For `α, β > -1` the zeros `xᵢ` of
`Pₙ^{(α,β)}` satisfy `∑ 1 / (1 + xᵢ) = n (n + α + β + 1) / (2 (β + 1))`, by the Jacobi equation at
`x = -1`. -/
theorem sum_inv_one_add_zeros_jacobiMeasure (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    ∑ i, (1 + zeros (jacobiMeasure α β) n i)⁻¹ = n * (n + α + β + 1) / (2 * (β + 1)) := by
  obtain ⟨h0, hd⟩ := eval_jacobi_ne_zero_and_eval_derivative_jacobi hα hβ n (x := -1) (by simp)
  have hode := congrArg (eval (-1)) (one_sub_X_sq_mul_derivative_derivative_jacobi α β n)
  have hsum : ∑ i, (-1 - zeros (jacobiMeasure α β) n i)⁻¹ =
      -∑ i, (1 + zeros (jacobiMeasure α β) n i)⁻¹ := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← inv_neg]; ring_nf
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_zero,
    hd, hsum] at hode
  rw [eq_div_iff (by linarith)]
  exact mul_left_cancel₀ h0 (by linear_combination -hode)

/-- For `α, β > -1` every zero of `Pₙ^{(α,β)}` has distance at least
`2 (α + 1) / (n (n + α + β + 1))` from `1`. -/
theorem inv_one_sub_zeros_jacobiMeasure_le (hα : -1 < α) (hβ : -1 < β) (n : ℕ) (i : Fin n) :
    (1 - zeros (jacobiMeasure α β) n i)⁻¹ ≤ n * (n + α + β + 1) / (2 * (α + 1)) :=
  (Finset.single_le_sum (f := fun i ↦ (1 - zeros (jacobiMeasure α β) n i)⁻¹)
    (fun j _ ↦ inv_nonneg.2 (sub_pos.2 (zeros_jacobiMeasure_mem_Ioo hα hβ n j).2).le)
    (Finset.mem_univ i)).trans_eq (sum_inv_one_sub_zeros_jacobiMeasure hα hβ n)

/-- For `α, β > -1` every zero of `Pₙ^{(α,β)}` has distance at least
`2 (β + 1) / (n (n + α + β + 1))` from `-1`. -/
theorem inv_one_add_zeros_jacobiMeasure_le (hα : -1 < α) (hβ : -1 < β) (n : ℕ) (i : Fin n) :
    (1 + zeros (jacobiMeasure α β) n i)⁻¹ ≤ n * (n + α + β + 1) / (2 * (β + 1)) :=
  (Finset.single_le_sum (f := fun i ↦ (1 + zeros (jacobiMeasure α β) n i)⁻¹)
    (fun j _ ↦ inv_nonneg.2 (by linarith [(zeros_jacobiMeasure_mem_Ioo hα hβ n j).1]))
    (Finset.mem_univ i)).trans_eq (sum_inv_one_add_zeros_jacobiMeasure hα hβ n)

end TauCeti.OrthogonalPolynomials
