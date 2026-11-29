/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.SelfAdjoint
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complex expressions with real coefficients

The imaginary part of a complex affine expression with real coefficients factors
as a real coefficient times the imaginary part of its argument. This reduces imaginary-part
estimates at division points to real inequalities.

A complex number `z` with `star z * z = a` has conjugate `a / z`
(`Complex.conj_eq_div_of_star_mul_self_eq`).

For real `t`, the complex number `1 + t ^ 2` is nonzero (`Complex.one_add_ofReal_sq_ne_zero`), as
needed to clear the denominator of kernels such as `t / (1 + t ^ 2)`.

Even natural powers of `I` simplify via `Complex.I_pow_two_mul`: `I ^ (2 * k) = (-1 : ℂ) ^ k`, and
the imaginary part of `I ^ n * w` is given by `Complex.im_I_pow_two_mul_mul` (even `n`) and
`Complex.im_I_pow_two_mul_add_one_mul` (odd `n`).

For any `z : ℂ`, the set `{t : ℝ | 1 - (t : ℂ) * z = 0}` has at most one element
(`Complex.subsingleton_one_sub_ofReal_mul_eq_zero`).

Every real number cast to `ℂ` is self-adjoint, registered as the instance
`TauCeti.instFactIsSelfAdjointComplexOfReal : Fact (IsSelfAdjoint (r : ℂ))`. It supplies the
self-adjointness hypotheses of star structures with a real parameter.
-/

public section

open scoped ComplexConjugate

namespace Complex

/-- If `star z * z = a`, the conjugate of `z` is `a / z`. -/
theorem conj_eq_div_of_star_mul_self_eq {z a : ℂ} (h : star z * z = a) : conj z = a / z := by
  rcases eq_or_ne z 0 with h0 | h0
  · rw [h0, map_zero, div_zero]
  · rw [eq_div_iff h0, ← h, Complex.star_def]

/-- The imaginary part of `(a z + b) / d - c z` is `(a / d - c) Im z` for real `a b d c`. -/
lemma im_ofReal_mul_add_ofReal_div_sub_ofReal_mul (a b d c : ℝ) (z : ℂ) :
    (((a : ℂ) * z + b) / d - c * z).im = (a / d - c) * z.im := by
  simp only [sub_im, div_ofReal_im, add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
  ring

/-- For real `t`, the complex number `1 + t ^ 2` is nonzero. -/
theorem one_add_ofReal_sq_ne_zero (t : ℝ) : 1 + (t : ℂ) ^ 2 ≠ 0 := by
  exact_mod_cast (by positivity : (1 + t ^ 2 : ℝ) ≠ 0)

/-- Even natural powers of `I` satisfy `I ^ (2 * k) = (-1 : ℂ) ^ k`. -/
@[simp]
theorem I_pow_two_mul (k : ℕ) : I ^ (2 * k) = (-1 : ℂ) ^ k := by
  rw [pow_mul, I_sq]

/-- The imaginary part of `I ^ (2 * k) * w` is `(-1 : ℝ) ^ k * w.im`. -/
@[simp↓]
theorem im_I_pow_two_mul_mul (k : ℕ) (w : ℂ) :
    (I ^ (2 * k) * w).im = (-1 : ℝ) ^ k * w.im := by
  rw [I_pow_two_mul, ← ofReal_one, ← ofReal_neg, ← ofReal_pow, im_ofReal_mul]

/-- The imaginary part of `I ^ (2 * k + 1) * w` is `(-1 : ℝ) ^ k * w.re`. -/
@[simp↓]
theorem im_I_pow_two_mul_add_one_mul (k : ℕ) (w : ℂ) :
    (I ^ (2 * k + 1) * w).im = (-1 : ℝ) ^ k * w.re := by
  rw [pow_succ, mul_assoc, I_pow_two_mul, ← ofReal_one, ← ofReal_neg, ← ofReal_pow,
    im_ofReal_mul, I_mul_im]

/-- For every `z : ℂ`, `{t : ℝ | 1 - (t : ℂ) * z = 0}` contains at most one real number. -/
theorem subsingleton_one_sub_ofReal_mul_eq_zero (z : ℂ) :
    {t : ℝ | 1 - (t : ℂ) * z = 0}.Subsingleton := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · have hpre : {t : ℝ | 1 - (t : ℂ) * z = 0} = (fun t : ℝ ↦ (t : ℂ) * z) ⁻¹' {1} := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, sub_eq_zero]
      exact eq_comm
    rw [hpre]
    exact Set.subsingleton_singleton.preimage ((mul_left_injective₀ hz).comp ofReal_injective)

end Complex

namespace TauCeti

/-- A real number cast to `ℂ` is self-adjoint. This supplies the `Fact (IsSelfAdjoint _)`
hypothesis of star structures with a parameter, such as the analytic adjoint on Temperley–Lieb
algebras with a real loop value. -/
instance instFactIsSelfAdjointComplexOfReal (r : ℝ) : Fact (IsSelfAdjoint (r : ℂ)) :=
  ⟨Complex.conj_ofReal r⟩

end TauCeti
