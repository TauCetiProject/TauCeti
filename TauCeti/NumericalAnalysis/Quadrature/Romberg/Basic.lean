/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.Extrapolation.Richardson
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule.EulerMaclaurin
public import TauCeti.LinearAlgebra.Lagrange
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.Polynomial

/-!
# Romberg integration

`TauCeti.romberg f a b i k` extrapolates the trapezoidal sums on dyadic meshes of levels
`i - k, …, i` to step zero. By the Neville–Aitken recurrence
(`Lagrange.interpolate_eq_add_interpolate_erase`), this is polynomial interpolation in the
*square* of the mesh size, evaluated at zero.

For polynomials of degree at most `2 * k + 2`, Euler–Maclaurin gives a polynomial in that
squared step of degree at most `k + 1`. Only its last term can survive in the error.
`TauCeti.romberg_eval_sub_integral` computes this term, giving both the exactness through
degree `2 * k + 1` and the moment needed to normalize the Peano kernel of column `k`.

## References

* J. Stoer and R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer, 2002,
  §3.4, (3.4.3) and (3.4.7).
* H. Brass and K. Petras, *Quadrature Theory*, AMS, 2011, Theorem 7.6.5.
-/

public section

open Finset Polynomial
open scoped Nat

namespace TauCeti

/-- The **Romberg tableau**: Richardson extrapolation of the trapezoidal sums on `2 ^ i`
subintervals, eliminating the even powers of the step. The entries used have `k ≤ i`. -/
noncomputable def romberg (f : ℝ → ℝ) (a b : ℝ) : ℕ → ℕ → ℝ :=
  richardsonTableau (fun j ↦ trapezoidal_integral f (2 ^ j) a b) (1 / 2) (fun k ↦ 2 * k + 2)

variable (f : ℝ → ℝ) (a b : ℝ)

/-- Romberg integration as a Richardson tableau with step ratio `1/2`. -/
theorem romberg_def : romberg f a b =
    richardsonTableau (fun j ↦ trapezoidal_integral f (2 ^ j) a b) (1 / 2) (fun k ↦ 2 * k + 2) :=
  (rfl)

/-- The initial column consists of the unextrapolated trapezoidal sums. -/
@[simp]
theorem romberg_zero (i : ℕ) : romberg f a b i 0 = trapezoidal_integral f (2 ^ i) a b := by
  rw [romberg_def, richardsonTableau_zero]

/-- The Romberg recurrence with the integer power `4 ^ (k + 1)`. -/
theorem romberg_succ (i k : ℕ) :
    romberg f a b i (k + 1) = romberg f a b i k +
      (romberg f a b i k - romberg f a b (i - 1) k) / (4 ^ (k + 1) - 1) := by
  have h : (1 / 2 : ℝ) ^ (-(2 * (k : ℝ) + 2)) = 4 ^ (k + 1) := by
    have he : 2 * (k : ℝ) + 2 = ↑(2 * (k + 1)) := by push_cast; ring
    rw [he, Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow, pow_mul]
    norm_num
  rw [romberg_def, richardsonTableau_succ, h]

/-- Reversing the interval negates every entry. -/
theorem romberg_symm (i k : ℕ) : romberg f a b i k = -romberg f b a i k := by
  induction k generalizing i with
  | zero => simpa using trapezoidal_integral_symm f (N := 2 ^ i) (by positivity) a b
  | succ k ih =>
    rw [romberg_succ, romberg_succ f b, ih, ih (i - 1)]
    ring

/-- Every entry for an interval of zero length is zero. -/
@[simp]
theorem romberg_same (i k : ℕ) : romberg f a a i k = 0 := by
  exact CharZero.neg_eq_self_iff.mp (romberg_symm f a a i k).symm

variable {a b : ℝ} {i k : ℕ}

private theorem strictAnti_sq_dyadicStep (hab : a ≠ b) :
    StrictAnti fun j : ℕ ↦ ((b - a) / 2 ^ j) ^ 2 := by
  intro i j hij
  simp only [div_pow]
  exact div_lt_div_of_pos_left (sq_pos_of_ne_zero (sub_ne_zero.mpr hab.symm)) (by positivity)
    (pow_lt_pow_left₀ (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hij) (by positivity)
      (by decide))

/-- Romberg extrapolation evaluates the interpolant of the trapezoidal sums at squared step
zero, using the `k + 1` mesh levels ending at `i`. -/
theorem romberg_eq_eval_interpolate (hki : k ≤ i) :
    romberg f a b i k = (Lagrange.interpolate (Icc (i - k) i)
      (fun j ↦ ((b - a) / 2 ^ j) ^ 2) (fun j ↦ trapezoidal_integral f (2 ^ j) a b)).eval 0 := by
  rcases eq_or_ne a b with rfl | hab
  · simp [trapezoidal_integral_eq]
  set v : ℕ → ℝ := fun j ↦ ((b - a) / 2 ^ j) ^ 2
  have hv : Function.Injective v := (strictAnti_sq_dyadicStep hab).injective
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    let j := i - (k + 1)
    have hj : j < i := by unfold j; omega
    have hl : Ioc j i = Icc (i - k) i := by ext; simp [j]; omega
    have hr : Ico j i = Icc (i - 1 - k) (i - 1) := by ext; simp [j]; omega
    have hstep : v j = v i * 4 ^ (k + 1) := by
      conv_rhs => rw [← Nat.sub_add_cancel hki]
      dsimp only [v, j]
      rw [pow_add, ← show (2 : ℝ) ^ 2 = 4 by norm_num, pow_right_comm 2 2]
      field_simp
    have hi : v i ≠ 0 := pow_ne_zero _ (div_ne_zero (sub_ne_zero.mpr hab.symm) (by positivity))
    have hpow : 4 ^ (k + 1) - (1 : ℝ) ≠ 0 :=
      sub_ne_zero.mpr (one_lt_pow₀ (by norm_num) (by omega)).ne'
    -- Erasing either extreme mesh level gives the two entries in the preceding column.
    rw [romberg_succ, ih (by omega), ih (by omega)]
    rw [Lagrange.interpolate_eq_add_interpolate_erase _ (hv.injOn (s := ↑(Icc j i)))
      (right_mem_Icc.mpr hj.le) (left_mem_Icc.mpr hj.le) hj.ne']
    simp only [Icc_erase_left, Icc_erase_right, hl, hr, Lagrange.basisDivisor, eval_add,
      eval_mul, eval_C, eval_sub, eval_X, hstep]
    rw [← mul_one_sub, ← mul_sub_one, ← neg_sub (4 ^ (k + 1) : ℝ) 1]
    field_simp
    ring

variable {f}

/-- The Romberg error for a function with constant derivative of order `2 * k + 2` on the
interval. Each factor in the product is the squared step on one of the contributing meshes. -/
theorem romberg_sub_integral_of_iteratedDerivWithin_eq_const (hab : a ≤ b) (hki : k ≤ i)
    (hf : ContDiffOn ℝ (2 * k + 2 : ℕ) f (Set.Icc a b)) {d : ℝ}
    (hd : ∀ x ∈ Set.Ioo a b, iteratedDerivWithin (2 * k + 2) f (Set.Icc a b) x = d) :
    romberg f a b i k - (∫ x in a..b, f x) =
      (b - a) * (∏ j ∈ Icc (i - k) i, ((b - a) / 2 ^ j) ^ 2) *
        ((-1) ^ k * (bernoulli (2 * k + 2) : ℝ) / (2 * k + 2)!) * d := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  let s := Icc (i - k) i
  let v : ℕ → ℝ := fun j ↦ ((b - a) / 2 ^ j) ^ 2
  have hv : Set.InjOn v s := (strictAnti_sq_dyadicStep hab.ne).injective.injOn
  have hs : #s = k + 1 := by rw [Nat.card_Icc]; omega
  let c (l : ℕ) := (bernoulli (2 * l) : ℝ) / (2 * l)! *
    (iteratedDerivWithin (2 * l - 1) f (Set.Icc a b) b -
      iteratedDerivWithin (2 * l - 1) f (Set.Icc a b) a)
  let r := (bernoulli (2 * k + 2) : ℝ) / (2 * k + 2)! * (b - a) * d
  let A := ∫ x in a..b, f x
  -- Euler–Maclaurin is now an identity in the squared step, including the last term.
  have hexp : (fun j ↦ trapezoidal_integral f (2 ^ j) a b) =
      (fun _ ↦ A) + (∑ l ∈ Icc 1 k, c l • (fun j ↦ v j ^ l)) + r • (fun j ↦ v j ^ #s) := by
    funext j
    obtain ⟨ξ, hξ, h⟩ := exists_compositeTrapezoid_eulerMaclaurin hab (N := 2 ^ j)
      (by positivity) k hf
    rw [h, hd ξ hξ, hs]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat, v, ← pow_mul, Nat.mul_add, mul_one, A, c, r]
    congr 1
    · congr 1
      exact sum_congr rfl fun _ _ ↦ by ring
    · ring
  have hA : Lagrange.interpolate s v (fun _ ↦ A) = C A := by
    refine (Lagrange.eq_interpolate_of_eval_eq _ hv ?_ fun _ _ ↦ eval_C).symm
    exact degree_C_le.trans_lt (by rw [hs]; exact_mod_cast Nat.succ_pos k)
  have hsum : ∑ l ∈ Icc 1 k, c l • (Lagrange.interpolate s v (fun j ↦ v j ^ l)).eval 0 = 0 := by
    refine sum_eq_zero fun l hl ↦ ?_
    obtain ⟨hl₁, hlk⟩ := mem_Icc.mp hl
    have he := Lagrange.eq_interpolate (f := X ^ l) hv (by
      rw [degree_X_pow, hs]; exact_mod_cast Nat.lt_succ_of_le hlk)
    simp only [eval_pow, eval_X] at he
    rw [← he, eval_pow, eval_X, zero_pow (by omega), smul_zero]
  -- Interpolation kills the positive powers through `k` at zero; the next leaves the
  -- negative of the nodal polynomial.
  rw [romberg_eq_eval_interpolate f hki, hexp]
  simp only [map_add, map_sum, map_smul]
  rw [hA, Lagrange.interpolate_pow_card hv]
  simp only [eval_add, eval_C, eval_finsetSum, eval_smul, eval_sub, eval_pow, eval_X,
    Lagrange.eval_nodal, zero_sub, prod_neg, hs, zero_pow (Nat.succ_ne_zero k)]
  rw [hsum, smul_eq_mul]
  dsimp only [r, s, v, A]
  ring

/-- On a polynomial of degree at most `2 * k + 2`, only the coefficient of `X ^ (2 * k + 2)`
contributes to the error of column `k`. The sign convention is approximation minus integral. -/
theorem romberg_eval_sub_integral (a b : ℝ) (hki : k ≤ i) {p : ℝ[X]}
    (hp : p.natDegree ≤ 2 * k + 2) :
    romberg (fun x ↦ p.eval x) a b i k - (∫ x in a..b, p.eval x) =
      (b - a) * (∏ j ∈ Icc (i - k) i, ((b - a) / 2 ^ j) ^ 2) *
        ((-1) ^ k * (bernoulli (2 * k + 2) : ℝ)) * p.coeff (2 * k + 2) := by
  have hpos (u v : ℝ) (huv : u < v) :
      romberg (fun x ↦ p.eval x) u v i k - (∫ x in u..v, p.eval x) =
        (v - u) * (∏ j ∈ Icc (i - k) i, ((v - u) / 2 ^ j) ^ 2) *
          ((-1) ^ k * (bernoulli (2 * k + 2) : ℝ)) * p.coeff (2 * k + 2) := by
    have hf : ContDiff ℝ (2 * k + 2 : ℕ) fun x ↦ p.eval x := by
      simpa using p.contDiff_aeval (𝕜 := ℝ) (2 * k + 2 : ℕ)
    have hd (x) (hx : x ∈ Set.Ioo u v) :
        iteratedDerivWithin (2 * k + 2) (fun y ↦ p.eval y) (Set.Icc u v) x =
          (2 * k + 2)! * p.coeff (2 * k + 2) := by
      have hdeg := p.natDegree_iterate_derivative (2 * k + 2)
      rw [Nat.sub_eq_zero_of_le hp, Nat.le_zero] at hdeg
      rw [p.iteratedDerivWithin _ (uniqueDiffOn_Icc huv) (Set.Ioo_subset_Icc_self hx),
        eq_C_of_natDegree_eq_zero hdeg, eval_C, coeff_zero_iterate_derivative, nsmul_eq_mul]
    rw [romberg_sub_integral_of_iteratedDerivWithin_eq_const huv.le hki hf.contDiffOn hd]
    field_simp
  rcases lt_trichotomy a b with hab | rfl | hab
  · exact hpos a b hab
  · simp
  · rw [romberg_symm, intervalIntegral.integral_symm, neg_sub_neg, ← neg_sub, hpos b a hab,
      ← neg_sub b a]
    simp only [neg_div, neg_sq]
    ring

/-- Romberg integration in column `k` is exact through degree `2 * k + 1`. -/
theorem romberg_eval_eq_integral (a b : ℝ) (hki : k ≤ i) {p : ℝ[X]}
    (hp : p.natDegree ≤ 2 * k + 1) :
    romberg (fun x ↦ p.eval x) a b i k = ∫ x in a..b, p.eval x := by
  have hlt : p.natDegree < 2 * k + 2 := by omega
  apply sub_eq_zero.mp
  rw [romberg_eval_sub_integral a b hki hlt.le, coeff_eq_zero_of_natDegree_lt hlt, mul_zero]

end TauCeti
