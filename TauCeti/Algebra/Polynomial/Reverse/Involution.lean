/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Mirror

/-!
# Reversing a polynomial twice

Reversal is an involution on polynomials with nonzero constant coefficient, so it is injective on
them. In general, reversing a nonzero polynomial twice removes the largest power of `X` that divides
it, and reversing `0` twice gives `0`. Over a semiring without zero divisors, reversal preserves
divisibility, and `p` divides the reversal of `q` if and only if the reversal of `p` divides `q`,
for `p` with nonzero constant coefficient.
-/

public section

namespace Polynomial

/-- Reversing a nonzero polynomial twice removes the largest power of `X` that divides it. The
identity also holds for `p = 0`, where both sides are `0`. -/
@[simp] theorem reverse_reverse_mul_X_pow_natTrailingDegree {R : Type*} [Semiring R] (p : R[X]) :
    p.reverse.reverse * X ^ p.natTrailingDegree = p := by
  have h := p.mirror_mirror
  rwa [mirror, mirror_natTrailingDegree, mirror, reverse_mul_X_pow] at h

/-- Reversing twice recovers a polynomial with nonzero constant coefficient. -/
@[simp] theorem reverse_reverse_of_coeff_zero_ne_zero {R : Type*} [Semiring R] {f : R[X]}
    (h : f.coeff 0 ≠ 0) : f.reverse.reverse = f := by
  simpa [natTrailingDegree_eq_zero.mpr (.inr h)] using
    f.reverse_reverse_mul_X_pow_natTrailingDegree

/-- Reversal is injective on polynomials with nonzero constant coefficient. -/
@[simp] theorem reverse_inj_of_coeff_zero_ne_zero {R : Type*} [Semiring R] {f g : R[X]}
    (hf : f.coeff 0 ≠ 0) (hg : g.coeff 0 ≠ 0) : f.reverse = g.reverse ↔ f = g :=
  ⟨fun h ↦ by rw [← reverse_reverse_of_coeff_zero_ne_zero hf, h,
    reverse_reverse_of_coeff_zero_ne_zero hg], congrArg reverse⟩

/-- Over a semiring without zero divisors, reversal preserves divisibility. -/
theorem reverse_dvd_reverse {R : Type*} [Semiring R] [NoZeroDivisors R] {p q : R[X]}
    (h : p ∣ q) : p.reverse ∣ q.reverse := by
  obtain ⟨u, rfl⟩ := h
  rw [reverse_mul_of_domain]
  exact dvd_mul_right _ _

/-- Over a semiring without zero divisors, a polynomial `p` with nonzero constant coefficient
divides the reversal of `q` if and only if the reversal of `p` divides `q`. -/
theorem dvd_reverse_iff_of_coeff_zero_ne_zero {R : Type*} [Semiring R] [NoZeroDivisors R]
    {p q : R[X]} (hp : p.coeff 0 ≠ 0) : p ∣ q.reverse ↔ p.reverse ∣ q := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← reverse_reverse_mul_X_pow_natTrailingDegree q]
    exact (reverse_dvd_reverse h).mul_right _
  · simpa [hp] using reverse_dvd_reverse h

end Polynomial
