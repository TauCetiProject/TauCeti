/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Chebyshev
public import TauCeti.Analysis.OrthogonalPolynomials.Zeros
import TauCeti.Analysis.MeanInequalities.WeightedMean
import TauCeti.Analysis.OrthogonalPolynomials.GaussQuadrature
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.ShiftedResidual
import TauCeti.MeasureTheory.Function.PolynomialMemLp

/-!
# Lower bounds for the largest zero of an orthogonal polynomial

Let `μ` be a measure on `ℝ` with finite moments whose support has at least `n` points, and let
`θ_1 < ⋯ < θ_n` be the zeros of the monic orthogonal polynomial `monic μ n`. Integration against
`μ` agrees in degree less than `2n` with a rule that has positive weights at these zeros. So a
polynomial of degree less than `2n` that is nonnegative at the zeros has a nonnegative integral
(`TauCeti.OrthogonalPolynomials.integral_eval_nonneg_of_forall_eval_zeros_nonneg`).
For `(θ_n - x) p(x)²` this gives `∫ x p² dμ ≤ θ_n ∫ p² dμ` whenever `deg p < n`: the largest zero
is at least every Rayleigh quotient of multiplication by `x` on the polynomials of degree less
than `n`.

If `μ` is carried by a point `lam` and an interval `[a, c]` to its left, and `μ{lam} > 0`, a
polynomial that is `1` at `lam` and small on `[a, c]` shows that `θ_n` is close to `lam`. A shifted
Chebyshev polynomial gives the bound of Kaniel, Paige and Saad for the largest Ritz value of the
Lanczos method, here for every measure with finite moments.

## Main results

* `TauCeti.OrthogonalPolynomials.pairing_X_mul_self_le_zeros_last_mul`:
  `∫ x p² dμ ≤ θ_(n+1) ∫ p² dμ` for `deg p ≤ n`, with `θ_(n+1)` the largest zero of
  `monic μ (n + 1)`.
* `TauCeti.OrthogonalPolynomials.sub_mul_le_zeros_last`: the Kaniel–Paige–Saad bound.

## References

* Y. Saad, *Numerical Methods for Large Eigenvalue Problems*, 2nd ed., SIAM, 2011,
  Theorems 6.3 and 6.4, pp. 148–149.
* G. Szegő, *Orthogonal Polynomials*, 4th ed., American Mathematical Society, 1975, §7.72: the
  extreme zeros as extrema of `∫ x p² dμ / ∫ p² dμ`.
-/

public section

open MeasureTheory Polynomial

namespace TauCeti.OrthogonalPolynomials

variable {μ : Measure ℝ} (hint : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ)
include hint

/-- **The largest zero bounds the Rayleigh quotients.** If `μ` has finite moments and its support
has at least `n + 1` points, then `∫ x p(x)² dμ ≤ θ ∫ p(x)² dμ` for every polynomial `p` of degree
at most `n`, where `θ` is the largest zero of `monic μ (n + 1)`. -/
theorem pairing_X_mul_self_le_zeros_last_mul {n : ℕ}
    (hn : ((n + 1 : ℕ) : ℕ∞) ≤ μ.support.encard) {p : ℝ[X]} (hp : p.natDegree ≤ n) :
    pairing μ (X * p) p ≤ zeros μ (n + 1) (Fin.last n) * pairing μ p p := by
  set θ := zeros μ (n + 1) (Fin.last n)
  have h : 0 ≤ pairing μ ((C θ - X) * p) p := by
    have hq := integral_eval_nonneg_of_forall_eval_zeros_nonneg hint hn (q := (C θ - X) * p * p)
      (by have : (C θ - X).natDegree ≤ 1 := by compute_degree
          have := natDegree_mul_le (p := C θ - X) (q := p)
          have := natDegree_mul_le (p := (C θ - X) * p) (q := p)
          omega)
      (fun i ↦ by
        rw [mul_assoc, eval_mul, eval_mul, eval_sub, eval_C, eval_X]
        exact mul_nonneg (sub_nonneg.2 ((zeros_strictMono_of_le_encard hint hn).monotone
          (Fin.le_last i))) (mul_self_nonneg _))
    simpa only [pairing_def, eval_mul] using hq
  rw [sub_mul, pairing_sub_left hint, pairing_C_mul_left] at h
  exact sub_nonneg.1 h

/-- A lower bound for the largest zero from a test polynomial. Let `μ` have finite moments, let its
support have at least `n + 1` points and let `μ{lam} > 0`. If `p` has degree at most `n`,
`p(lam) = 1`, and `μ`-almost every `t ≠ lam` lies in `[a, lam]` and has `|p(t)| ≤ M`, the largest
zero of `monic μ (n + 1)` is at least `lam - (lam - a) M² μ(ℝ ∖ {lam}) / μ{lam}`. -/
theorem sub_mul_sq_mul_le_zeros_last {n : ℕ} (hn : ((n + 1 : ℕ) : ℕ∞) ≤ μ.support.encard)
    {lam a M : ℝ} (hlam : 0 < μ.real {lam}) {p : ℝ[X]} (hp : p.natDegree ≤ n)
    (hp1 : p.eval lam = 1) (hM : ∀ᵐ t ∂μ, t ≠ lam → t ∈ Set.Icc a lam ∧ |p.eval t| ≤ M) :
    lam - (lam - a) * M ^ 2 * (μ.real {lam}ᶜ / μ.real {lam}) ≤ zeros μ (n + 1) (Fin.last n) := by
  have : IsFiniteMeasure μ := isFiniteMeasure_of_forall_integrable_pow (g := id) hint
  have hR := pairing_X_mul_self_le_zeros_last_mul hint hn hp
  rw [sub_le_comm]
  refine (measurableSet_singleton lam).le_mul_measureReal_compl_div_of_mul_integral_le hlam
    (g := fun t ↦ ((C lam - X) * p).eval t * p.eval t) (integrable_eval_mul_eval hint p p)
    (.of_forall fun t ↦ mul_self_nonneg _) (.of_forall (by simp [hp1])) ?_
    (.of_forall (by simp)) ?_ ?_
  · filter_upwards [hM] with t ht
    have htl : t ≤ lam := (eq_or_ne t lam).elim Eq.le fun h ↦ (ht h).1.2
    simpa [mul_assoc] using mul_nonneg (sub_nonneg.2 htl) (mul_self_nonneg (p.eval t))
  · filter_upwards [hM] with t ht htl
    obtain ⟨ht, hpt⟩ := ht htl
    have hsq : p.eval t * p.eval t ≤ M ^ 2 := by
      rw [← sq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hpt 2
    simpa [mul_assoc] using mul_le_mul (sub_le_sub_left ht.1 lam) hsq (mul_self_nonneg _)
      (sub_nonneg.2 (ht.1.trans ht.2))
  · rw [← pairing_def, ← pairing_def, sub_mul, sub_mul, pairing_sub_left hint, pairing_C_mul_left]
    exact sub_le_sub_left hR _

/-- **The Kaniel–Paige–Saad bound for the largest zero.** Let `μ` be a measure with finite moments
whose support has at least `k + 1` points, carried by a point `lam` and an interval `[a, c]` with
`c ≤ lam`, and let `μ{lam} > 0`. With `T_k` the Chebyshev polynomial, the largest zero of
`monic μ (k + 1)` is at least
`lam - (lam - a) (μ(ℝ ∖ {lam}) / μ{lam}) / T_k(1 + 2 (lam - c) / (c - a))²`. It is at most `lam`,
by `TauCeti.OrthogonalPolynomials.zeros_mem_Icc_of_le_encard`. -/
theorem sub_mul_le_zeros_last {k : ℕ} (hk : ((k + 1 : ℕ) : ℕ∞) ≤ μ.support.encard) {lam a c : ℝ}
    (hc : c ≤ lam) (hμ : ∀ᵐ t ∂μ, t = lam ∨ t ∈ Set.Icc a c) (hlam : 0 < μ.real {lam}) :
    lam - (lam - a) * (μ.real {lam}ᶜ / μ.real {lam}) /
        (Chebyshev.T ℝ k).eval (1 + 2 * (lam - c) / (c - a)) ^ 2 ≤
      zeros μ (k + 1) (Fin.last k) := by
  -- the normalized Chebyshev polynomial of the reflected interval `[-c, -a]`
  obtain ⟨p, hd, hp, hb⟩ :=
    exists_polynomial_abs_eval_le_inv_chebyshev (a := -a) (neg_le_neg hc) k
  have harg : 1 + 2 * (-c - -lam) / (-a - -c) = 1 + 2 * (lam - c) / (c - a) := by ring_nf
  rw [harg] at hb
  have h := sub_mul_sq_mul_le_zeros_last hint hk (a := a) hlam (p := p.comp (-X))
    (by simpa [natDegree_comp] using hd) (by simpa using hp)
    (hμ.mono fun t ht htl ↦ by
      have ht := ht.resolve_left htl
      exact ⟨⟨ht.1, ht.2.trans hc⟩, by simpa using hb (-t) ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩⟩)
  rwa [inv_pow, mul_right_comm, ← div_eq_mul_inv] at h

end TauCeti.OrthogonalPolynomials
