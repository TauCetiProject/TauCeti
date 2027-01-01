/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.SelfAdjoint
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complex expressions with real coefficients

The imaginary part of a complex affine expression with real coefficients factors
as a real coefficient times the imaginary part of its argument. This reduces imaginary-part
estimates at division points to real inequalities.

On a vertical strip `u ≤ Re s ≤ v`, the real part of `c + d s`, for a complex shift `c` and a real
slope `d`, stays within `|d| max |u| |v|` of `Re c` (`Complex.re_add_ofReal_mul_mem_Icc`).

For real `t`, the complex number `1 + t ^ 2` is nonzero (`Complex.one_add_ofReal_sq_ne_zero`), as
needed to clear the denominator of kernels such as `t / (1 + t ^ 2)`.

Multiplying a complex number by a natural number scales its imaginary part by that natural
number (`Complex.im_natCast_mul`). Multiplying or dividing by a positive natural number preserves
positivity of the imaginary part (`Complex.im_natCast_mul_pos`, `Complex.im_div_natCast_pos`).

The points `n + 1 + iy` lie in the open right half-plane
(`Complex.re_natCast_add_one_add_mul_I_pos`).

Even natural powers of `I` simplify via `Complex.I_pow_two_mul`: `I ^ (2 * k) = (-1 : ℂ) ^ k`, and
the imaginary part of `I ^ n * w` is given by `Complex.im_I_pow_two_mul_mul` (even `n`) and
`Complex.im_I_pow_two_mul_add_one_mul` (odd `n`). For odd `n`, the Gauss-sum phase factor
`(1 + I) / 2 * (1 + (-I) ^ n)` simplifies to `1` or `I` according to `n % 4`
(`Complex.one_add_I_div_two_mul_one_add_neg_I_pow_of_odd`).

Multiplication by `-I` rotates `a * I` to `a` (`Complex.neg_I_mul_mul_I`) and `y ± a * I` to
`±a - I * y` (`Complex.neg_I_mul_add_mul_I`, `Complex.neg_I_mul_sub_mul_I`).

For any `z : ℂ`, the set `{t : ℝ | 1 - (t : ℂ) * z = 0}` has at most one element
(`Complex.subsingleton_one_sub_ofReal_mul_eq_zero`).

For a complex-valued function `u` and `c : ℂ`, the real and imaginary parts of `c • u` are real
linear combinations of those of `u` (`Complex.re_comp_smul`, `Complex.im_comp_smul`).

Every real number cast to `ℂ` is self-adjoint, registered as the instance
`TauCeti.instFactIsSelfAdjointComplexOfReal : Fact (IsSelfAdjoint (r : ℂ))`. It supplies the
self-adjointness hypotheses of star structures with a real parameter.
-/

public section

namespace Complex

/-- The imaginary part of `(a z + b) / d - c z` is `(a / d - c) Im z` for real `a b d c`. -/
lemma im_ofReal_mul_add_ofReal_div_sub_ofReal_mul (a b d c : ℝ) (z : ℂ) :
    (((a : ℂ) * z + b) / d - c * z).im = (a / d - c) * z.im := by
  simp only [sub_im, div_ofReal_im, add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
  ring

/-- The real part of `c + d s` lies within `|d| max |u| |v|` of `Re c` when `u ≤ Re s ≤ v`, for a
complex shift `c` and a real slope `d`. -/
theorem re_add_ofReal_mul_mem_Icc (c : ℂ) (d : ℝ) {u v : ℝ} {s : ℂ} (hu : u ≤ s.re)
    (hv : s.re ≤ v) :
    (c + d * s).re ∈ Set.Icc (c.re - |d| * max |u| |v|) (c.re + |d| * max |u| |v|) := by
  have h : |d * s.re| ≤ |d| * max |u| |v| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le_max_abs_abs hu hv) (abs_nonneg d)
  rw [add_re, re_ofReal_mul]
  exact ⟨by linarith [(abs_le.1 h).1], by linarith [(abs_le.1 h).2]⟩

/-- The imaginary part of `(k : ℂ) * z` is `k * z.im` for `k : ℕ`. -/
theorem im_natCast_mul (k : ℕ) (z : ℂ) : ((k : ℂ) * z).im = k * z.im := by
  rw [← ofReal_natCast, im_ofReal_mul]

/-- Multiplying a complex number with positive imaginary part by a positive natural number
preserves positivity of the imaginary part. -/
theorem im_natCast_mul_pos {k : ℕ} {z : ℂ} (hk : 0 < k) (hz : 0 < z.im) :
    0 < ((k : ℂ) * z).im := by
  rw [im_natCast_mul]
  exact mul_pos (Nat.cast_pos.mpr hk) hz

/-- Dividing a complex number with positive imaginary part by a positive natural number
preserves positivity of the imaginary part. -/
theorem im_div_natCast_pos {k : ℕ} {z : ℂ} (hk : 0 < k) (hz : 0 < z.im) : 0 < (z / k).im := by
  rw [div_natCast_im]
  exact div_pos hz (Nat.cast_pos.mpr hk)

/-- A positive shifted natural number plus a purely imaginary number has positive real part. -/
theorem re_natCast_add_one_add_mul_I_pos (n : ℕ) (y : ℝ) :
    0 < ((n : ℂ) + 1 + y * I).re := by
  simpa using (by positivity : 0 < (n : ℝ) + 1)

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

/-- For odd `n`, `(1 + i) / 2 * (1 + (-i) ^ n)` equals `1` when `n ≡ 1 (mod 4)` and `i` when
`n ≡ 3 (mod 4)`. -/
theorem one_add_I_div_two_mul_one_add_neg_I_pow_of_odd {n : ℕ} (hn : Odd n) :
    (1 + I) / 2 * (1 + (-I) ^ n) = if n % 4 = 1 then 1 else I := by
  rw [hn.neg_pow, I_pow_eq_pow_mod]
  have hodd : n % 2 = 1 := Nat.odd_iff.mp hn
  rcases (by omega : n % 4 = 1 ∨ n % 4 = 3) with h | h <;> rw [h]
  · simp [Complex.ext_iff]
    ring
  · simp [Complex.ext_iff, I_pow_three]
    ring

/-- `-I * (a * I) = a`. -/
theorem neg_I_mul_mul_I (a : ℂ) : -I * (a * I) = a := by
  rw [neg_mul, mul_left_comm, I_mul_I, mul_neg_one, neg_neg]

/-- `-I * (y + a * I) = a - I * y`. -/
theorem neg_I_mul_add_mul_I (a y : ℂ) : -I * (y + a * I) = a - I * y := by
  rw [mul_add, neg_I_mul_mul_I]
  ring

/-- `-I * (y - a * I) = -a - I * y`. -/
theorem neg_I_mul_sub_mul_I (a y : ℂ) : -I * (y - a * I) = -a - I * y := by
  rw [mul_sub, neg_I_mul_mul_I]
  ring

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

/-- The real part of a complex multiple `c • u` of a complex function is the real combination
`Re c • Re u + (−Im c) • Im u`. -/
theorem re_comp_smul {α : Type*} (c : ℂ) (u : α → ℂ) :
    (fun y ↦ ((c • u) y).re) = c.re • (fun y ↦ (u y).re) + (-c.im) • fun y ↦ (u y).im := by
  funext y; simp [sub_eq_add_neg]

/-- The imaginary part of a complex multiple `c • u` of a complex function is the real
combination `Re c • Im u + Im c • Re u`. -/
theorem im_comp_smul {α : Type*} (c : ℂ) (u : α → ℂ) :
    (fun y ↦ ((c • u) y).im) = c.re • (fun y ↦ (u y).im) + c.im • fun y ↦ (u y).re := by
  funext y; simp

end Complex

namespace TauCeti

/-- A complex number times its conjugate cannot be negative one. -/
theorem not_exists_complex_mul_conj_eq_neg_one : ¬ ∃ z : ℂ, z * star z = -1 := by
  rintro ⟨z, hz⟩
  rw [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_one, ← Complex.ofReal_neg,
    Complex.ofReal_inj] at hz
  exact (not_lt_of_ge (Complex.normSq_nonneg z)) (hz.trans_lt neg_one_lt_zero)

/-- A real number cast to `ℂ` is self-adjoint. This supplies the `Fact (IsSelfAdjoint _)`
hypothesis of star structures with a parameter, such as the analytic adjoint on Temperley–Lieb
algebras with a real loop value. -/
instance instFactIsSelfAdjointComplexOfReal (r : ℝ) : Fact (IsSelfAdjoint (r : ℂ)) :=
  ⟨Complex.conj_ofReal r⟩

end TauCeti
