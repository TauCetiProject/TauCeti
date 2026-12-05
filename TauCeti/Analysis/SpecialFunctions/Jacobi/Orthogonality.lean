/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import TauCeti.Analysis.SpecialFunctions.Jacobi.Measure
public import TauCeti.Analysis.SpecialFunctions.Jacobi.Rodrigues
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.Polynomial

/-!
# Orthogonality of the Jacobi polynomials

For `-1 < α` and `-1 < β` the Jacobi polynomials `Pₙ^{(α,β)} = Polynomial.jacobi α β n` are
orthogonal with respect to the Jacobi measure `(1 - x) ^ α * (1 + x) ^ β dx` on `(-1, 1)`
(DLMF 18.2.1 with Table 18.3.1): `Pₙ^{(α,β)}` is orthogonal to every polynomial of degree less
than `n`, so two Jacobi polynomials of different indices are orthogonal. The degree is
`Polynomial.degree`, so for `n = 0` the only such polynomial is `0`.

The proof is the classical one. By the Rodrigues formula `Polynomial.jacobi_rodrigues` the weight
times `Pₙ^{(α,β)}` is a constant multiple of the `n`-th derivative of
`(1 - t) ^ (n + α) * (1 + t) ^ (n + β)`. Integrating by parts `n` times moves the `n` derivatives
onto the polynomial `q`, and the `n`-th derivative of a polynomial of degree less than `n` is
zero. The boundary terms vanish by `Polynomial.exists_continuousOn_iteratedDeriv_jacobiWeight`.

The diagonal value `∫ (Pₙ^{(α,β)})²` is not computed here.

## Main statements

* `Polynomial.integral_eval_mul_jacobi_jacobiMeasure_of_degree_lt`: `Pₙ^{(α,β)}` is orthogonal to
  every polynomial of degree less than `n`.
* `Polynomial.integral_jacobi_mul_jacobi_jacobiMeasure_of_ne`: the orthogonality relation for
  `m ≠ n`.

Integrability of the integrands is `Polynomial.integrable_eval_jacobiMeasure`, applied to the
product polynomial.

## References

* DLMF, *NIST Digital Library of Mathematical Functions*, <https://dlmf.nist.gov>, 18.2.1 and
  Table 18.3.1.
* G. Szegő, *Orthogonal Polynomials*, AMS Colloquium Publications 23, §4.3.
-/

public section

namespace Polynomial

open MeasureTheory Real Set

/-- An interval integral over `[-1, 1]` as a set integral over `(-1, 1)`. -/
private theorem intervalIntegral_neg_one_one_eq_setIntegral_Ioo (f : ℝ → ℝ) :
    ∫ x in (-1 : ℝ)..1, f x = ∫ x in Ioo (-1 : ℝ) 1, f x := by
  rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]

/-- For real `a`, `b` with `-1 < a - j` and `-1 < b - j`, the `j`-th derivative of
`(1 - t) ^ a * (1 + t) ^ b` is integrable on `(-1, 1)`. -/
private theorem intervalIntegrable_iteratedDeriv_one_sub_rpow_mul_one_add_rpow {a b : ℝ}
    {j : ℕ} (ha : -1 < a - j) (hb : -1 < b - j) :
    IntervalIntegrable (iteratedDeriv j (fun t : ℝ => (1 - t) ^ a * (1 + t) ^ b))
      volume (-1) 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
  have hw := integrableOn_jacobiWeight_iff.2 ⟨ha, hb⟩
  have hc : ContinuousOn (fun t : ℝ => (-2 : ℝ) ^ j * j.factorial *
      (jacobi (a - j) (b - j) j).eval t) (Icc (-1) 1) :=
    (continuous_const.mul (jacobi (a - j) (b - j) j).continuous).continuousOn
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hbd : ∀ᵐ t ∂volume.restrict (Ioo (-1 : ℝ) 1), ‖(-2 : ℝ) ^ j * j.factorial *
      (jacobi (a - j) (b - j) j).eval t‖ ≤ C :=
    (ae_restrict_mem measurableSet_Ioo).mono fun t ht => hC t (Ioo_subset_Icc_self ht)
  have hm : AEStronglyMeasurable (fun t : ℝ => (-2 : ℝ) ^ j * j.factorial *
      (jacobi (a - j) (b - j) j).eval t) (volume.restrict (Ioo (-1 : ℝ) 1)) :=
    (continuous_const.mul (jacobi (a - j) (b - j) j).continuous).aestronglyMeasurable
  have hi := Integrable.bdd_mul hw hm hbd
  refine IntegrableOn.congr_fun hi (fun t ht => ?_) measurableSet_Ioo
  rw [iteratedDeriv_one_sub_rpow_mul_one_add_rpow_eq_mul_eval_jacobi _ _ j ht]
  ring

/-- One integration by parts: for `-1 < α`, `-1 < β` and `j < n`, moving one derivative from
the `(j + 1)`-st derivative of `(1 - t) ^ (n + α) * (1 + t) ^ (n + β)` onto a polynomial `q`
changes the sign of the integral over `(-1, 1)`; the boundary terms vanish. -/
private theorem integral_eval_mul_iteratedDeriv_succ_jacobiWeight {α β : ℝ} (hα : -1 < α)
    (hβ : -1 < β) {j n : ℕ} (hj : j < n) (q : ℝ[X]) :
    ∫ x in (-1 : ℝ)..1, q.eval x * iteratedDeriv (j + 1)
        (fun t : ℝ => (1 - t) ^ ((n : ℝ) + α) * (1 + t) ^ ((n : ℝ) + β)) x =
      -∫ x in (-1 : ℝ)..1, (derivative q).eval x * iteratedDeriv j
        (fun t : ℝ => (1 - t) ^ ((n : ℝ) + α) * (1 + t) ^ ((n : ℝ) + β)) x := by
  obtain ⟨g, hgc, hg₁, hg₂, hg⟩ := exists_continuousOn_iteratedDeriv_jacobiWeight hα hβ hj
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  have hIoo : Ioo (min (-1 : ℝ) 1) (max (-1 : ℝ) 1) = Ioo (-1) 1 := by
    rw [min_eq_left hle, max_eq_right hle]
  have hIcc : uIcc (-1 : ℝ) 1 = Icc (-1) 1 := uIcc_of_le hle
  have hjn : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  have hgd : ∀ x ∈ Ioo (min (-1 : ℝ) 1) (max (-1 : ℝ) 1), HasDerivAt g
      (iteratedDeriv (j + 1)
        (fun t : ℝ => (1 - t) ^ ((n : ℝ) + α) * (1 + t) ^ ((n : ℝ) + β)) x) x := by
    intro x hx
    rw [hIoo] at hx
    have h := (hasDerivAt_iteratedDeriv_one_sub_rpow_mul_one_add_rpow
      ((n : ℝ) + α) ((n : ℝ) + β) j hx).differentiableAt.hasDerivAt
    rw [← iteratedDeriv_succ] at h
    exact h.congr_of_eventuallyEq (hg.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx))
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun x => q.eval x) (v := g) (u' := fun x => (derivative q).eval x)
    (v' := iteratedDeriv (j + 1)
      (fun t : ℝ => (1 - t) ^ ((n : ℝ) + α) * (1 + t) ^ ((n : ℝ) + β)))
    q.continuous.continuousOn (hIcc ▸ hgc) (fun x _ => Polynomial.hasDerivAt q x) hgd
    ((derivative q).continuous.intervalIntegrable _ _)
    (intervalIntegrable_iteratedDeriv_one_sub_rpow_mul_one_add_rpow
      (by push_cast; linarith) (by push_cast; linarith))
  -- integrate by parts; the boundary terms vanish
  rw [hibp]
  simp only [hg₁, hg₂, mul_zero, sub_zero, zero_sub, neg_inj]
  -- on the open interval `g` is the `j`-th derivative
  rw [intervalIntegral_neg_one_one_eq_setIntegral_Ioo,
    intervalIntegral_neg_one_one_eq_setIntegral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun x hx => by simp only [hg hx]

/-- Integrating by parts `k ≤ n` times moves `k` derivatives from the `n`-th derivative of
`(1 - t) ^ (n + α) * (1 + t) ^ (n + β)` onto a polynomial `q`, with sign `(-1) ^ k`. -/
private theorem integral_eval_mul_iteratedDeriv_jacobiWeight_eq {α β : ℝ} (hα : -1 < α)
    (hβ : -1 < β) {k n : ℕ} (hk : k ≤ n) (q : ℝ[X]) :
    ∫ x in (-1 : ℝ)..1, q.eval x * iteratedDeriv n
        (fun t : ℝ => (1 - t) ^ ((n : ℝ) + α) * (1 + t) ^ ((n : ℝ) + β)) x =
      (-1) ^ k * ∫ x in (-1 : ℝ)..1, (derivative^[k] q).eval x * iteratedDeriv (n - k)
        (fun t : ℝ => (1 - t) ^ ((n : ℝ) + α) * (1 + t) ^ ((n : ℝ) + β)) x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt : n - (k + 1) < n := by omega
    have hn : n - k = n - (k + 1) + 1 := by omega
    rw [ih (Nat.le_of_succ_le hk), hn,
      integral_eval_mul_iteratedDeriv_succ_jacobiWeight hα hβ hlt,
      Function.iterate_succ_apply', pow_succ]
    ring

/-- For `-1 < α` and `-1 < β`, the Jacobi polynomial `Pₙ^{(α,β)}` is orthogonal, with respect to
the Jacobi measure, to every polynomial of degree (`Polynomial.degree`) less than `n`. -/
theorem integral_eval_mul_jacobi_jacobiMeasure_of_degree_lt {α β : ℝ} (hα : -1 < α)
    (hβ : -1 < β) {n : ℕ} {q : ℝ[X]} (hq : q.degree < n) :
    ∫ x, q.eval x * (jacobi α β n).eval x ∂jacobiMeasure α β = 0 := by
  have h : ∀ x ∈ Ioo (-1 : ℝ) 1,
      ((1 - x) ^ α * (1 + x) ^ β) • (q.eval x * (jacobi α β n).eval x) =
        (-1) ^ n / (2 ^ n * n.factorial) * (q.eval x * iteratedDeriv n
          (fun t : ℝ => (1 - t) ^ ((n : ℝ) + α) * (1 + t) ^ ((n : ℝ) + β)) x) := by
    intro x hx
    have h₃ : (1 - x) ^ α ≠ 0 := (rpow_pos_of_pos (by linarith [hx.2]) α).ne'
    have h₄ : (1 + x) ^ β ≠ 0 := (rpow_pos_of_pos (by linarith [hx.1]) β).ne'
    rw [jacobi_rodrigues α β n hx.1 hx.2, rpow_neg (by linarith [hx.2]),
      rpow_neg (by linarith [hx.1]), smul_eq_mul]
    field_simp
  rw [integral_jacobiMeasure, setIntegral_congr_fun measurableSet_Ioo h, integral_const_mul,
    ← intervalIntegral_neg_one_one_eq_setIntegral_Ioo,
    integral_eval_mul_iteratedDeriv_jacobiWeight_eq hα hβ le_rfl q,
    iterate_derivative_eq_zero_of_degree_lt hq]
  simp

/-- The **orthogonality relation** for the Jacobi polynomials (DLMF Table 18.3.1), off the
diagonal: for `-1 < α`, `-1 < β` and `m ≠ n`, the polynomials `Pₘ^{(α,β)}` and `Pₙ^{(α,β)}` are
orthogonal with respect to the Jacobi measure. -/
theorem integral_jacobi_mul_jacobi_jacobiMeasure_of_ne {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {m n : ℕ} (hmn : m ≠ n) :
    ∫ x, (jacobi α β m).eval x * (jacobi α β n).eval x ∂jacobiMeasure α β = 0 := by
  rcases lt_or_gt_of_ne hmn with h | h
  · exact integral_eval_mul_jacobi_jacobiMeasure_of_degree_lt hα hβ
      ((degree_jacobi_le α β m).trans_lt (by exact_mod_cast h))
  · simp_rw [mul_comm ((jacobi α β m).eval _)]
    exact integral_eval_mul_jacobi_jacobiMeasure_of_degree_lt hα hβ
      ((degree_jacobi_le α β n).trans_lt (by exact_mod_cast h))

end Polynomial
