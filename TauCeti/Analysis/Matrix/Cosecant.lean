/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Addition

/-!
# Mixed terms of the cosecant matrix

The squared norm of a row applied to a vector usually contains a sum over two column indices.
For vectors satisfying the purely imaginary row equations of the weighted cosecant matrix,
the mixed terms reduce to a single sum involving the product of a cosecant and a cotangent.
The resulting symmetric weighted bound is an input to the spectral proof of Hilbert's inequality.
Its symmetric weight `δ r + δ i` amounts to twice the weight of the first index
(`TauCeti.sum_sum_add_mul_inv_sin_sq_mul_eq`).

## References

* H. L. Montgomery and R. C. Vaughan, *Hilbert's inequality*, J. London Math. Soc. (2) 8
  (1974), 73–82, equations (3.10)–(3.17).
-/

public section

open scoped BigOperators ComplexConjugate

namespace TauCeti

variable {ι : Type*}

open Real (cot sin)

/-- The diagonal and the two boundary terms restore the partial-fraction identity at
indices where some sine denominator vanishes. -/
private theorem inv_sin_mul_inv_sin_eq {x : ι → ℝ}
    (hx : Pairwise fun i j ↦ Real.sin (x i - x j) ≠ 0) (r i j : ι) [DecidableEq ι] :
    (sin (x r - x i))⁻¹ * (sin (x r - x j))⁻¹ =
      (if i = j then (sin (x r - x i))⁻¹ ^ 2 else 0) +
      (cot (x r - x i) - cot (x r - x j)) * (sin (x i - x j))⁻¹ +
      (if j = r then cot (x r - x i) * (sin (x r - x i))⁻¹ else 0) +
      (if i = r then cot (x r - x j) * (sin (x r - x j))⁻¹ else 0) := by
  by_cases hij : i = j
  · subst j
    by_cases hir : i = r
    · subst i
      simp
    · simp [hir, pow_two]
  by_cases hir : i = r
  · subst i
    simp [hij, Ne.symm hij]
  by_cases hjr : j = r
  · subst j
    simp [hir, Real.inv_sin_sub_eq_neg_inv_sin_sub (x r) (x i)]
  simp only [ite_eq_right hij, ite_eq_right hir, ite_eq_right hjr, zero_add, add_zero]
  rw [Real.cot_sub_cot (hx (Ne.symm hir)) (hx (Ne.symm hjr))]
  have he : x r - x j - (x r - x i) = x i - x j := by ring
  rw [he]
  field_simp [hx (Ne.symm hir), hx (Ne.symm hjr), hx hij]

/-- In a squared row sum, the two ordered mixed terms have the same total contribution.
The boundary corrections account for the diagonal of the row omitted in the partial fractions. -/
private theorem norm_sum_inv_sin_mul_sq_eq [Fintype ι] {x : ι → ℝ}
    (hx : Pairwise fun i j ↦ Real.sin (x i - x j) ≠ 0) (u : ι → ℂ) (r : ι) :
    ‖∑ i, ((sin (x r - x i))⁻¹ : ℝ) * u i‖ ^ 2 =
      (∑ i, (sin (x r - x i))⁻¹ ^ 2 * ‖u i‖ ^ 2) +
      2 * (∑ i, cot (x r - x i) *
        (u i * conj (∑ j, ((sin (x i - x j))⁻¹ : ℝ) * u j)).re) +
      2 * ∑ i, cot (x r - x i) * (sin (x r - x i))⁻¹ * (u i * conj (u r)).re := by
  classical
  let a (i j : ι) : ℝ := (sin (x i - x j))⁻¹
  let b (i : ι) : ℝ := cot (x r - x i)
  let p (i j : ι) : ℝ := (u i * conj (u j)).re
  have hp (i j : ι) : p j i = p i j := by
    simp only [p, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have ha (i j : ι) : a j i = -a i j := Real.inv_sin_sub_eq_neg_inv_sin_sub (x i) (x j)
  have hsum (i k : ι) : (u i * conj (∑ j, (a k j : ℂ) * u j)).re = ∑ j, a k j * p i j := by
    simp only [map_sum, map_mul, Complex.conj_ofReal, Finset.mul_sum, Complex.re_sum,
      mul_left_comm (u i), Complex.re_ofReal_mul, p]
  have hnorm : ‖∑ i, (a r i : ℂ) * u i‖ ^ 2 = ∑ i, ∑ j, (a r i * a r j) * p i j := by
    rw [← Complex.ofReal_re (‖∑ i, (a r i : ℂ) * u i‖ ^ 2), Complex.ofReal_pow,
      ← Complex.mul_conj', Finset.sum_mul]
    simp only [Complex.re_sum, mul_assoc, Complex.re_ofReal_mul, hsum, Finset.mul_sum]
  have hsplit (i j : ι) : (a r i * a r j) * p i j =
      (if i = j then a r i ^ 2 * p i j else 0) +
        b i * (a i j * p i j) + b j * (a j i * p j i) +
        (if j = r then b i * a r i * p i j else 0) +
        (if i = r then b j * a r j * p i j else 0) := by
    have h : a r i * a r j = (if i = j then a r i ^ 2 else 0) + (b i - b j) * a i j +
        (if j = r then b i * a r i else 0) + (if i = r then b j * a r j else 0) :=
      inv_sin_mul_inv_sin_eq hx r i j
    rw [h, hp i j, ha i j]
    simp only [add_mul, sub_mul, ite_mul, zero_mul]
    ring
  have hdiag (i : ι) : p i i = ‖u i‖ ^ 2 := by
    simp only [p, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  -- Swap the indices in the second mixed term and in the second boundary correction.
  calc
    _ = ∑ i, ∑ j, (a r i * a r j) * p i j := hnorm
    _ = _ := by
      simp_rw [hsplit, Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j ↦ b j * (a j i * p j i)),
        Finset.sum_comm (f := fun i j ↦ if i = r then b j * a r j * p i j else 0)]
      simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        ← Finset.mul_sum, ← hsum, hdiag]
      simp only [hp r, a, b, p]
      ring

/-- If each row of the cosecant matrix sends `u` to a purely imaginary real multiple of
that coordinate of `u`, the squared row norm has only a diagonal term and a single mixed sum.
The inverse of `sin 0` is zero, so the sums include the diagonal with value zero.
For spacing weights `δ` in Hilbert's inequality, take `μ i = μ₀ / δ i`. -/
theorem norm_sum_inv_sin_mul_sq_eq_of_sum_inv_sin_mul_eq_I_mul [Fintype ι] {x : ι → ℝ}
    (hx : Pairwise fun i j ↦ Real.sin (x i - x j) ≠ 0) {u : ι → ℂ} {μ : ι → ℝ}
    (hu : ∀ i, ∑ j, ((sin (x i - x j))⁻¹ : ℝ) * u j = Complex.I * μ i * u i) (r : ι) :
    ‖∑ i, ((sin (x r - x i))⁻¹ : ℝ) * u i‖ ^ 2 =
      (∑ i, (sin (x r - x i))⁻¹ ^ 2 * ‖u i‖ ^ 2) +
      2 * ∑ i, cot (x r - x i) * (sin (x r - x i))⁻¹ * (u i * conj (u r)).re := by
  have him (i : ι) : (u i * conj (∑ j, ((sin (x i - x j))⁻¹ : ℝ) * u j)).re = 0 := by
    rw [hu i, map_mul, mul_left_comm, Complex.mul_conj']
    simp [map_mul, Complex.mul_re, ← Complex.ofReal_pow]
  rw [norm_sum_inv_sin_mul_sq_eq hx u r]
  simp only [him, mul_zero, Finset.sum_const_zero, add_zero]

/-- The ordered mixed sum with the symmetric weight `δ r + δ i` is twice the sum with the
weight `δ r` of the first index, because the squared cosecant of `x r - x i` is symmetric in
`r` and `i`. -/
theorem sum_sum_add_mul_inv_sin_sq_mul_eq [Fintype ι] (x δ w : ι → ℝ) :
    ∑ r, ∑ i, (δ r + δ i) * ((sin (x r - x i))⁻¹ ^ 2 * (w i * w r)) =
      2 * ∑ r, ∑ i, δ r * ((sin (x r - x i))⁻¹ ^ 2 * (w i * w r)) := by
  have hsymm (r i : ι) : (sin (x i - x r))⁻¹ ^ 2 = (sin (x r - x i))⁻¹ ^ 2 := by
    rw [Real.inv_sin_sub_eq_neg_inv_sin_sub, neg_sq]
  simp only [add_mul, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun r i ↦ δ i * ((sin (x r - x i))⁻¹ ^ 2 * (w i * w r)))]
  simp only [hsymm, mul_comm (w _) (w _)]
  ring

/-- The diagonal and mixed term bound for the weighted cosecant eigenvector calculation.
The mixed term is bounded by an ordered double sum with the symmetric weight `δ r + δ i`.
No positivity is needed beyond nonnegativity of the weights multiplying the squared rows. -/
theorem sum_mul_norm_sum_inv_sin_mul_sq_le [Fintype ι] {x : ι → ℝ}
    (hx : Pairwise fun i j ↦ Real.sin (x i - x j) ≠ 0) {u : ι → ℂ} {μ : ι → ℝ}
    (hu : ∀ i, ∑ j, ((sin (x i - x j))⁻¹ : ℝ) * u j = Complex.I * μ i * u i)
    {δ : ι → ℝ} (hδ : ∀ r, 0 ≤ δ r) :
    ∑ r, δ r * ‖∑ i, ((sin (x r - x i))⁻¹ : ℝ) * u i‖ ^ 2 ≤
      (∑ r, δ r * ∑ i, (sin (x r - x i))⁻¹ ^ 2 * ‖u i‖ ^ 2) +
      ∑ r, ∑ i, (δ r + δ i) * ((sin (x r - x i))⁻¹ ^ 2 * (‖u i‖ * ‖u r‖)) := by
  let t (r i : ι) : ℝ := (sin (x r - x i))⁻¹ ^ 2 * (‖u i‖ * ‖u r‖)
  have hterm (r i : ι) :
      cot (x r - x i) * (sin (x r - x i))⁻¹ * (u i * conj (u r)).re ≤ t r i := by
    have hp : |(u i * conj (u r)).re| ≤ ‖u i‖ * ‖u r‖ := by
      simpa only [norm_mul, Complex.norm_conj] using Complex.abs_re_le_norm (u i * conj (u r))
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul (Real.abs_cot_mul_inv_sin_le_inv_sin_sq _) hp (abs_nonneg _) (sq_nonneg _))
  calc
    _ ≤ ∑ r, δ r * ((∑ i, (sin (x r - x i))⁻¹ ^ 2 * ‖u i‖ ^ 2) + 2 * ∑ i, t r i) := by
      refine Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left ?_ (hδ r)
      rw [norm_sum_inv_sin_mul_sq_eq_of_sum_inv_sin_mul_eq_I_mul hx hu r]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm r i)
        (by norm_num : (0 : ℝ) ≤ 2)) _
    _ = (∑ r, δ r * ∑ i, (sin (x r - x i))⁻¹ ^ 2 * ‖u i‖ ^ 2) +
          ∑ r, ∑ i, (δ r + δ i) * t r i := by
      have hpull (r : ι) : δ r * (2 * ∑ i, t r i) = 2 * ∑ i, δ r * t r i := by
        rw [← Finset.mul_sum, mul_left_comm]
      rw [show ∑ r, ∑ i, (δ r + δ i) * t r i = 2 * ∑ r, ∑ i, δ r * t r i from
        sum_sum_add_mul_inv_sin_sq_mul_eq x δ fun i ↦ ‖u i‖]
      simp only [mul_add, Finset.sum_add_distrib, hpull, ← Finset.mul_sum]
    _ = _ := rfl

end TauCeti
