/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Complex polynomials with real roots, off the real axis

Let `p` be a complex polynomial of degree `n` all of whose roots are real. For real `x` and `τ`,
the value of `p` at `x + iτ` is the leading coefficient times the product of the `x + iτ - s` over
the roots `s`, and each factor is at least as large as `x - s` and as `τ`. This gives two lower
bounds for `‖p(x + iτ)‖`:

* `‖p(x)‖ ≤ ‖p(x + iτ)‖` (`Polynomial.norm_eval_ofReal_le_norm_eval_add_mul_I`): moving off the
  real axis increases `‖p‖`;
* `|τ| ‖p'(x)‖ ≤ n ‖p(x + iτ)‖` (`Polynomial.abs_mul_norm_eval_derivative_le`): near a simple
  real root `x`, `‖p(x + iτ)‖` is at least linear in `|τ|`.

The second bound is what makes a polynomial with simple real roots behave, off the real axis,
like a nonzero multiple of `τ`. For hyperbolic polynomials it turns the simplicity of the roots
of `s ↦ P_m(ξ + sθ)` into the lower bound `|P_m(ξ + iτθ)| ≥ c |τ| (|ξ| + |τ|)^(m - 1)` behind
the stability of strict hyperbolicity under lower order terms
(`TauCeti.Analysis.MvPolynomial.Hyperbolic.Strict`).

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators II*, Springer, 1983,
  §12.4.
-/

public section

open Complex

namespace Polynomial

/-- For real `x`, `τ` and a real root `a`, `|τ| ≤ ‖x + iτ - a‖` and `‖x - a‖ ≤ ‖x + iτ - a‖`. -/
private theorem abs_le_norm_and_norm_le_norm {a : ℂ} (ha : a.im = 0) (x τ : ℝ) :
    |τ| ≤ ‖(x : ℂ) + τ * I - a‖ ∧ ‖(x : ℂ) - a‖ ≤ ‖(x : ℂ) + τ * I - a‖ := by
  constructor
  · simpa [ha] using abs_im_le_norm ((x : ℂ) + τ * I - a)
  · have h : (x : ℂ) - a = ((x - a.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [ha]
    rw [h, norm_real, Real.norm_eq_abs]
    simpa using abs_re_le_norm ((x : ℂ) + τ * I - a)

/-- Both bounds for `C c * ∏ (X - s)` with every `s` real, by induction on the roots. -/
private theorem norm_eval_le_and_abs_mul_norm_eval_derivative_le (c : ℂ) (S : Multiset ℂ)
    (hS : ∀ s ∈ S, s.im = 0) (x τ : ℝ) :
    ‖(C c * (S.map (X - C ·)).prod).eval (x : ℂ)‖ ≤
        ‖(C c * (S.map (X - C ·)).prod).eval (x + τ * I)‖ ∧
      |τ| * ‖(derivative (C c * (S.map (X - C ·)).prod)).eval (x : ℂ)‖ ≤
        Multiset.card S * ‖(C c * (S.map (X - C ·)).prod).eval (x + τ * I)‖ := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    obtain ⟨ih₁, ih₂⟩ := ih fun s hs ↦ hS s (Multiset.mem_cons_of_mem hs)
    obtain ⟨hτ, hx⟩ := abs_le_norm_and_norm_le_norm (hS a (Multiset.mem_cons_self a S)) x τ
    set q := C c * (S.map (X - C ·)).prod
    have hq : C c * ((a ::ₘ S).map (X - C ·)).prod = (X - C a) * q := by
      simp only [Multiset.map_cons, Multiset.prod_cons, q]
      ring
    rw [hq, derivative_mul]
    simp only [derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, eval_add, eval_mul,
      eval_sub, eval_X, eval_C, norm_mul, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    refine ⟨mul_le_mul hx ih₁ (norm_nonneg _) (norm_nonneg _), ?_⟩
    calc |τ| * ‖q.eval (x : ℂ) + ((x : ℂ) - a) * (derivative q).eval (x : ℂ)‖
        ≤ |τ| * ‖q.eval (x : ℂ)‖ + ‖(x : ℂ) - a‖ * (|τ| * ‖(derivative q).eval (x : ℂ)‖) := by
          refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg τ)).trans_eq ?_
          rw [norm_mul]
          ring
      _ ≤ ‖(x : ℂ) + τ * I - a‖ * ‖q.eval (x + τ * I)‖ +
            ‖(x : ℂ) + τ * I - a‖ * (Multiset.card S * ‖q.eval (x + τ * I)‖) := by
          gcongr
      _ = (Multiset.card S + 1) * (‖(x : ℂ) + τ * I - a‖ * ‖q.eval (x + τ * I)‖) := by ring

/-- If every root of the complex polynomial `p` is real, then `‖p(x)‖ ≤ ‖p(x + iτ)‖` for real `x`
and `τ`. -/
theorem norm_eval_ofReal_le_norm_eval_add_mul_I {p : ℂ[X]} (hp : ∀ z ∈ p.roots, z.im = 0)
    (x τ : ℝ) : ‖p.eval (x : ℂ)‖ ≤ ‖p.eval (x + τ * I)‖ := by
  rw [(IsAlgClosed.splits p).eq_prod_roots]
  exact (norm_eval_le_and_abs_mul_norm_eval_derivative_le _ _ hp x τ).1

/-- If every root of the complex polynomial `p` of degree `n` is real, then
`|τ| ‖p'(x)‖ ≤ n ‖p(x + iτ)‖` for real `x` and `τ`. -/
theorem abs_mul_norm_eval_derivative_le {p : ℂ[X]} (hp : ∀ z ∈ p.roots, z.im = 0) (x τ : ℝ) :
    |τ| * ‖(derivative p).eval (x : ℂ)‖ ≤ p.natDegree * ‖p.eval (x + τ * I)‖ := by
  have h := (norm_eval_le_and_abs_mul_norm_eval_derivative_le p.leadingCoeff p.roots hp x τ).2
  rwa [IsAlgClosed.card_roots_eq_natDegree, ← (IsAlgClosed.splits p).eq_prod_roots] at h

end Polynomial
