/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Polynomial.DerivativeBound

/-!
# Real polynomials bounded at integer points

Let `p` be a real polynomial with `b₁ ≤ p(i) ≤ b₂` at the integers `i = 0, …, m`. If the derivative
of `p` has absolute value at least `c ≥ 0` somewhere on `[0, m]`, then the degree of `p` is large:
`c m ≤ deg(p)² (c + b₂ - b₁)`. This turns information about a polynomial at integer points only
into a lower bound for its degree, which is the last step of the polynomial method for Boolean
functions.

Let `M` be the maximum of `|p′|` on `[0, m]`. Each point of `[0, m]` is within `1/2` of one of the
integers, so `b₁ - M/2 ≤ p ≤ b₂ + M/2` on `[0, m]`, and Markov's inequality gives
`m M ≤ deg(p)² (M + b₂ - b₁)`. The inequality passes from `M` to every `c` with `0 ≤ c ≤ M`.

## Main statements

* `Polynomial.mul_le_natDegree_sq_mul`: `c m ≤ deg(p)² (c + b₂ - b₁)`.

## References

* Harry Buhrman and Ronald de Wolf, *Complexity measures and decision tree complexity: a
  survey*, Theoretical Computer Science 288 (2002), 21–43, Theorem 3, p. 11 of the authors'
  preprint, there attributed to H. Ehlich and K. Zeller and to T. J. Rivlin and E. W. Cheney.
-/

public section

open Set

namespace Polynomial

/-- If `p` takes values in `[b₁, b₂]` at the integers `0, …, m` and `|p′| ≤ M` on `[0, m]`, then `p`
differs from the midpoint of `[b₁, b₂]` by at most `(b₂ - b₁ + M) / 2` on `[0, m]`. -/
private theorem abs_eval_sub_midpoint_le {p : ℝ[X]} {m : ℕ} {b₁ b₂ M : ℝ}
    (hb : ∀ i ≤ m, p.eval (i : ℝ) ∈ Icc b₁ b₂)
    (hM : ∀ y ∈ Icc (0 : ℝ) m, |p.derivative.eval y| ≤ M) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) m) :
    |p.eval y - (b₁ + b₂) / 2| ≤ (b₂ - b₁ + M) / 2 := by
  -- The integer nearest to `y`.
  obtain ⟨i, him, hi⟩ : ∃ i ≤ m, |y - (i : ℝ)| ≤ 1 / 2 := by
    refine ⟨⌊y + 1 / 2⌋₊, ?_, abs_le.2 ⟨?_, ?_⟩⟩
    · rw [← Nat.lt_add_one_iff, Nat.floor_lt (by linarith [hy.1])]
      push_cast
      linarith [hy.2]
    · linarith [Nat.floor_le (by linarith [hy.1] : 0 ≤ y + 1 / 2)]
    · linarith [Nat.lt_floor_add_one (y + 1 / 2)]
  have hi' : (i : ℝ) ∈ Icc (0 : ℝ) m := ⟨i.cast_nonneg, by exact_mod_cast him⟩
  have hmvt : |p.eval y - p.eval (i : ℝ)| ≤ M * |y - i| := by
    simpa only [Real.norm_eq_abs] using
      (convex_Icc (0 : ℝ) m).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun z _ ↦ (p.hasDerivAt z).hasDerivWithinAt) hM hi' hy
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM y hy)
  have h := abs_le.1 (hmvt.trans (mul_le_mul_of_nonneg_left hi hM₀))
  obtain ⟨h₁, h₂⟩ := hb i him
  exact abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩

/-- **Polynomials bounded at integer points** (Ehlich and Zeller, Rivlin and Cheney). Let `p` be a
real polynomial with `b₁ ≤ p(i) ≤ b₂` for the integers `0 ≤ i ≤ m`. If `0 ≤ c ≤ |p′(x)|` for some
`x ∈ [0, m]`, then `c m ≤ deg(p)² (c + b₂ - b₁)`. -/
theorem mul_le_natDegree_sq_mul {p : ℝ[X]} {m : ℕ} {b₁ b₂ c x : ℝ}
    (hb : ∀ i ≤ m, p.eval (i : ℝ) ∈ Icc b₁ b₂) (hx : x ∈ Icc (0 : ℝ) m) (hc : 0 ≤ c)
    (hcx : c ≤ |p.derivative.eval x|) :
    c * m ≤ (p.natDegree : ℝ) ^ 2 * (c + b₂ - b₁) := by
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x, hx⟩
    (f := fun y ↦ |p.derivative.eval y|) (Polynomial.continuous _).abs.continuousOn
  set M := |p.derivative.eval z|
  have hM : ∀ y ∈ Icc (0 : ℝ) m, |p.derivative.eval y| ≤ M := fun y hy ↦ hmax hy
  -- Markov's inequality for `p` minus the midpoint of `[b₁, b₂]`.
  have hmarkov : m * M ≤ (p.natDegree : ℝ) ^ 2 * (M + b₂ - b₁) := by
    have h := sub_mul_abs_eval_derivative_le (p := p - C ((b₁ + b₂) / 2)) natDegree_sub_C.le
      (fun y hy ↦ by simpa using abs_eval_sub_midpoint_le hb hM hy) hz
    rw [derivative_sub, derivative_C, sub_zero, sub_zero] at h
    linarith
  have hcM : c ≤ M := hcx.trans (hM x hx)
  have hb₁₂ : b₁ ≤ b₂ := (hb 0 m.zero_le).1.trans (hb 0 m.zero_le).2
  rcases le_total (m : ℝ) ((p.natDegree : ℝ) ^ 2) with hm | hm
  · nlinarith [mul_le_mul_of_nonneg_left hm hc,
      mul_nonneg (sq_nonneg (p.natDegree : ℝ)) (sub_nonneg.2 hb₁₂)]
  · nlinarith [mul_le_mul_of_nonneg_right hcM (sub_nonneg.2 hm)]

end Polynomial
