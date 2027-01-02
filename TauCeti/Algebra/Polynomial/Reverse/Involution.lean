/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Mirror
public import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Group.Irreducible.Lemmas

/-!
# Reversing a polynomial twice

Reversal is an involution on polynomials with nonzero constant coefficient. In general, reversing a
nonzero polynomial twice removes the largest power of `X` that divides it, and reversing `0` twice
gives `0`. Over a semiring without zero divisors, reversal preserves divisibility, and `p` divides
the reversal of `q` if and only if the reversal of `p` divides `q`, for `p` with nonzero constant
coefficient. Such a `p` is irreducible if and only if its reversal is
(`Polynomial.irreducible_reverse_iff_of_coeff_zero_ne_zero`).

Mathlib's `Polynomial.mirror` is the variant of reversal that keeps the power of `X`. Over a
semiring without zero divisors it is a multiplicative automorphism of the polynomials
(`Polynomial.mirrorMulEquiv`).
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

/-- Over a semiring without zero divisors, `Polynomial.mirror` as a multiplicative automorphism. -/
noncomputable def mirrorMulEquiv (R : Type*) [Semiring R] [NoZeroDivisors R] : R[X] ≃* R[X] where
  toFun := mirror
  invFun := mirror
  left_inv := mirror_mirror
  right_inv := mirror_mirror
  map_mul' p q := mirror_mul_of_domain p q

@[simp] theorem mirrorMulEquiv_apply {R : Type*} [Semiring R] [NoZeroDivisors R] (p : R[X]) :
    mirrorMulEquiv R p = p.mirror :=
  (rfl)

@[simp] theorem mirrorMulEquiv_symm (R : Type*) [Semiring R] [NoZeroDivisors R] :
    (mirrorMulEquiv R).symm = mirrorMulEquiv R :=
  (rfl)

/-- Over a semiring without zero divisors, the reversal of a polynomial `p` with nonzero constant
coefficient is irreducible if and only if `p` is. -/
@[simp] theorem irreducible_reverse_iff_of_coeff_zero_ne_zero {R : Type*} [Semiring R]
    [NoZeroDivisors R] {p : R[X]} (hp : p.coeff 0 ≠ 0) :
    Irreducible p.reverse ↔ Irreducible p := by
  have h : mirrorMulEquiv R p = p.reverse := by
    simp [mirror, natTrailingDegree_eq_zero.2 (.inr hp)]
  rw [← h, MulEquiv.irreducible_iff]

end Polynomial
