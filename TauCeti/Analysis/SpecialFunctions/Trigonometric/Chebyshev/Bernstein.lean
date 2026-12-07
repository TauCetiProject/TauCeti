/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Roots

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Nodal

/-!
# The Bernstein and Markov inequalities

A real trigonometric polynomial of degree at most `n` bounded in absolute value by `M` has
derivative bounded in absolute value by `n * M`. For positive `n`, the odd part about the point of
differentiation has the form `sin θ * p(cos θ)`, for a polynomial `p` of degree less than `n`.
Its derivative at zero is `p(1)`. Interpolate `p` at the zeros of the Chebyshev polynomial
`T n`, where `U (n - 1)` attains the weighted bounds with the signs of the Lagrange basis to
the right of the nodes. Applying the trigonometric estimate to `θ ↦ p(cos θ)` yields Bernstein's
inequality for algebraic polynomials. The same Chebyshev comparison gives the Riesz–Schur
inequality, which removes the weight from the estimate on the derivative and yields Markov's
inequality.

## Main declarations

* `TauCeti.abs_deriv_le_of_eq_sum_cos_add_sin` is Bernstein's inequality for real trigonometric
  polynomials given as finite sine and cosine sums.
* `Polynomial.sqrt_one_sub_sq_mul_abs_derivative_le` is Bernstein's inequality for algebraic
  polynomials.
* `Polynomial.abs_eval_le_of_abs_eval_cos_mul_sin_le` is the Riesz–Schur inequality.
* `Polynomial.abs_eval_derivative_le_sq_mul` is Markov's inequality on `[-1, 1]`.

## References

* A. Shadrin, *Twelve Proofs of the Markov Inequality*, §4.1, inequalities (4.1)–(4.3) and
  Schur's proof of (4.1).
* The interpolation argument uses Mathlib's `Lagrange.eval_basis_not_at_node` and
  `Polynomial.Chebyshev.T_derivative_eq_U`.
-/

public section

open Finset Polynomial Real

namespace Polynomial

open Polynomial.Chebyshev TauCeti

/-- At each Chebyshev root, `U n` saturates the weighted bound with weight `|sin θ|`. -/
private theorem abs_eval_chebyshevRoot_le_mul_abs_eval_U (n i : ℕ)
    {p : ℝ[X]} {M : ℝ}
    (hM : |p.eval (chebyshevRoot (n + 1) i) * sin ((2 * i + 1) * π / (2 * (n + 1 : ℕ)))| ≤ M) :
    |p.eval (chebyshevRoot (n + 1) i)| ≤ M * |(U ℝ (n : ℤ)).eval (chebyshevRoot (n + 1) i)| := by
  let θ := (2 * (i : ℝ) + 1) * π / (2 * ((n : ℝ) + 1))
  have hu : |(U ℝ (n : ℤ)).eval (cos θ)| * |sin θ| = 1 := by
    rw [← abs_mul, U_real_cos, Int.cast_natCast]
    rw [show ((n : ℝ) + 1) * θ = π / 2 + (i : ℝ) * π by
      dsimp [θ]
      field_simp
      ring]
    simp [sin_add_nat_mul_pi]
  have hs : 0 < |sin θ| := by
    refine lt_of_le_of_ne (abs_nonneg _) fun h ↦ ?_
    simp [← h] at hu
  rw [chebyshevRoot_def, Nat.cast_succ] at hM ⊢
  apply le_of_mul_le_mul_right _ hs
  rw [mul_assoc, hu, mul_one, ← abs_mul]
  exact hM

/-- To the right of all the Chebyshev roots, each Lagrange term of `U n` is nonnegative. -/
private theorem eval_U_mul_eval_basis_chebyshevRoot_nonneg {n : ℕ} {x : ℝ}
    (i : Fin (n + 1)) (hx : ∀ j ∈ range (n + 1), chebyshevRoot (n + 1) j < x) :
    0 ≤ (U ℝ (n : ℤ)).eval (chebyshevRoot (n + 1) i) *
      (Lagrange.basis (range (n + 1)) (chebyshevRoot (n + 1)) i).eval x := by
  have hi : (i : ℕ) ∈ range (n + 1) := mem_range.mpr i.isLt
  set v := chebyshevRoot (n + 1)
  set u := (U ℝ (n : ℤ)).eval (v i)
  let c : ℝ := ((2 : ℝ) ^ n)⁻¹ * ((n : ℝ) + 1)
  have hc : 0 < c := by
    dsimp [c]
    positivity
  have hnodal : 0 ≤ (Lagrange.nodal (range (n + 1)) v).eval x := by
    rw [Lagrange.eval_nodal]
    exact prod_nonneg fun j hj ↦ sub_nonneg.mpr (hx j hj).le
  have hderiv : (Lagrange.nodal (range (n + 1)) v).derivative.eval (v i) = c * u := by
    simp [v, u, c, nodal_chebyshevRoot, T_derivative_eq_U, mul_assoc]
  have hB : 0 < x - v i := sub_pos.mpr (hx i hi)
  by_cases hu : u = 0
  · rw [hu, zero_mul]
  rw [Lagrange.eval_basis_not_at_node hi (hx i hi).ne',
    Lagrange.nodalWeight_eq_eval_derivative_nodal hi, hderiv]
  calc
    _ = (Lagrange.nodal (range (n + 1)) v).eval x * (c⁻¹ * (x - v i)⁻¹) := by
      simp only [mul_inv, mul_left_comm u, ← mul_assoc, inv_mul_cancel_right₀ hu]
    _ ≥ 0 := mul_nonneg hnodal (mul_nonneg (inv_nonneg.mpr hc.le) (inv_nonneg.mpr hB.le))

/-- The largest root of `T (n + 1)` is `chebyshevRoot (n + 1) 0`. -/
private theorem chebyshevRoot_succ_le_zero_index {n : ℕ} (i : Fin (n + 1)) :
    chebyshevRoot (n + 1) i ≤ chebyshevRoot (n + 1) 0 := by
  have hi' : ((i : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  simp only [chebyshevRoot_def, Nat.cast_zero, mul_zero, zero_add, one_mul, Nat.cast_succ]
  apply cos_le_cos_of_nonneg_of_le_pi (by positivity)
  · rw [div_le_iff₀ (by positivity), mul_comm π]
    exact mul_le_mul_of_nonneg_right (by linarith) pi_pos.le
  · gcongr
    exact le_mul_of_one_le_left pi_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)])

/-- If `p` has degree at most `n` and `|p| ≤ M * |U n|` at the roots of `T (n + 1)`, then
the same inequality holds at every point at or to the right of the largest root. -/
theorem abs_eval_le_mul_abs_eval_U_of_forall_abs_eval_chebyshevRoot_le
    {n : ℕ} {p : ℝ[X]} {M x : ℝ} (hp : p.natDegree ≤ n)
    (hM : ∀ i ∈ range (n + 1), |p.eval (chebyshevRoot (n + 1) i)| ≤
      M * |(U ℝ (n : ℤ)).eval (chebyshevRoot (n + 1) i)|)
    (hx : chebyshevRoot (n + 1) 0 ≤ x) :
    |p.eval x| ≤ M * |(U ℝ (n : ℤ)).eval x| := by
  obtain rfl | hx := eq_or_lt_of_le hx
  · exact hM 0 (by simp)
  let s := range (n + 1)
  let v := chebyshevRoot (n + 1)
  let u := U ℝ (n : ℤ)
  let B := fun i ↦ (Lagrange.basis s v i).eval x
  have hsum (q : ℝ[X]) (hq : q.natDegree ≤ n) :
      q.eval x = ∑ i ∈ s, q.eval (v i) * B i := by
    have hdeg : q.degree < (s.card : WithBot ℕ) := by
      simp only [s, card_range]
      exact q.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hq))
    have heq := congrArg (eval x) (Lagrange.eq_interpolate (chebyshevRoot_injOn (n + 1)) hdeg)
    simpa only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C, B] using heq
  have hsign (i : ℕ) (hi : i ∈ s) : 0 ≤ u.eval (v i) * B i :=
    eval_U_mul_eval_basis_chebyshevRoot_nonneg ⟨i, mem_range.mp hi⟩ fun j hj ↦
      (chebyshevRoot_succ_le_zero_index ⟨j, mem_range.mp hj⟩).trans_lt hx
  have hu_sum := hsum u (by simp [u, natDegree_U_natCast])
  have hu_pos : 0 ≤ u.eval x := by
    rw [hu_sum]
    exact sum_nonneg hsign
  calc
    |p.eval x| ≤ ∑ i ∈ s, |p.eval (v i) * B i| := by
      rw [hsum p hp]
      exact abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, M * (u.eval (v i) * B i) := by
      refine sum_le_sum fun i hi ↦ ?_
      rw [← abs_of_nonneg (hsign i hi), abs_mul, abs_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hM i hi) (abs_nonneg _)
    _ = M * |u.eval x| := by rw [← mul_sum, ← hu_sum, abs_of_nonneg hu_pos]

/-- **Riesz–Schur inequality.** If `p` has degree at most `n` and
`|p(cos θ) sin θ| ≤ M` for all `θ`, then `|p(x)| ≤ (n + 1) * M` on `[-1, 1]`. -/
theorem abs_eval_le_of_abs_eval_cos_mul_sin_le {n : ℕ} {p : ℝ[X]} {M x : ℝ}
    (hp : p.natDegree ≤ n) (hM : ∀ θ : ℝ, |p.eval (cos θ) * sin θ| ≤ M)
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |p.eval x| ≤ ((n : ℝ) + 1) * M := by
  wlog hx₀ : 0 ≤ x generalizing x p
  · have hdeg : (p.comp (-X)).natDegree ≤ n := by simpa only [natDegree_comp_neg_X] using hp
    have hbound (θ : ℝ) : |(p.comp (-X)).eval (cos θ) * sin θ| ≤ M := by
      simpa only [cos_pi_sub, sin_pi_sub, eval_comp, eval_neg, eval_X] using hM (π - θ)
    have h := this hdeg hbound (x := -x) (by constructor <;> linarith [hx.1, hx.2])
      (neg_nonneg.mpr (le_of_not_ge hx₀))
    simpa only [eval_comp, eval_neg, eval_X, neg_neg] using h
  -- Beyond the largest root, the Chebyshev comparison bounds the polynomial.
  let α := π / (2 * ((n : ℝ) + 1))
  have hα₀ : 0 ≤ α := by
    dsimp [α]
    positivity
  have hα₁ : α ≤ π / 2 := by
    dsimp [α]
    gcongr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  by_cases hroot : chebyshevRoot (n + 1) 0 < x
  · have hcomparison := p.abs_eval_le_mul_abs_eval_U_of_forall_abs_eval_chebyshevRoot_le hp
      (fun i _ ↦ abs_eval_chebyshevRoot_le_mul_abs_eval_U n i (by
        simpa only [chebyshevRoot_def] using hM ((2 * i + 1) * π / (2 * (n + 1 : ℕ))))) hroot.le
    have hU : |(U ℝ (n : ℤ)).eval x| ≤ (n : ℝ) + 1 := by
      have h := abs_iterate_derivative_T_real_le ((n : ℤ) + 1) 1 (abs_le.mpr hx)
      simp only [Function.iterate_one, T_derivative_eq_U, add_sub_cancel_right, eval_mul,
        eval_add, eval_natCast, eval_one, Int.cast_add, Int.cast_natCast, Int.cast_one,
        abs_mul, U_eval_one] at h
      rw [abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)] at h
      exact le_of_mul_le_mul_left h (by positivity)
    have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM 0)
    exact hcomparison.trans ((mul_le_mul_of_nonneg_left hU hM₀).trans_eq (mul_comm _ _))
  -- Between zero and the largest root, the sine weight is at least `1 / (n + 1)`.
  · have hcos : x ≤ cos α := by
      simpa [α] using le_of_not_gt hroot
    have hαle : α ≤ arccos x := by
      rw [← arccos_cos hα₀ (by linarith [pi_pos])]
      exact arccos_le_arccos hcos
    have hs : ((n : ℝ) + 1)⁻¹ ≤ sin (arccos x) := by
      calc
        _ = 2 / π * α := by
          dsimp [α]
          field_simp
        _ ≤ sin α := mul_le_sin hα₀ hα₁
        _ ≤ sin (arccos x) := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
          (arccos_le_pi_div_two.mpr hx₀) hαle
    have hs₀ : 0 ≤ sin (arccos x) := (by positivity : 0 ≤ ((n : ℝ) + 1)⁻¹).trans hs
    have hb := hM (arccos x)
    rw [cos_arccos hx.1 hx.2, abs_mul, abs_of_nonneg hs₀] at hb
    have h := (mul_le_mul_of_nonneg_left hs (abs_nonneg (p.eval x))).trans hb
    have hb' := (le_mul_inv_iff₀ (by positivity : 0 < ((n : ℝ) + 1)⁻¹)).mpr h
    simpa only [inv_inv, mul_comm M] using hb'

end Polynomial

namespace TauCeti

/-- The odd part about `x` of a real trigonometric polynomial of degree at most `n + 1`
is `p(cos θ) sin θ` for some real polynomial `p` of degree at most `n`. -/
private theorem exists_eval_cos_mul_sin_eq_odd_part (n : ℕ) (a b : ℕ → ℝ) (x : ℝ) :
    let f := fun y : ℝ ↦ ∑ k ∈ range (n + 2), (a k * cos (k * y) + b k * sin (k * y))
    ∃ p : ℝ[X], p.natDegree ≤ n ∧
      ∀ θ : ℝ, p.eval (cos θ) * sin θ = (f (x + θ) - f (x - θ)) / 2 := by
  let c := fun k : ℕ ↦ b (k + 1) * cos ((k + 1 : ℕ) * x) - a (k + 1) * sin ((k + 1 : ℕ) * x)
  let p := ∑ k ∈ range (n + 1), C (c k) * Polynomial.Chebyshev.U ℝ (k : ℤ)
  refine ⟨p, ?_, fun θ ↦ ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
    exact (natDegree_C_mul_le _ _).trans
      (by simpa [Chebyshev.natDegree_U_natCast] using mem_range_succ_iff.mp hk)
  · simp only [p, eval_finsetSum, eval_mul, eval_C, sum_mul, mul_assoc, Chebyshev.U_real_cos]
    rw [← sum_sub_distrib, div_eq_mul_inv, sum_mul, sum_range_succ' _ (n + 1)]
    simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one, zero_mul, cos_zero, sin_zero, mul_one,
      mul_zero, add_zero, sub_self]
    refine sum_congr rfl fun k _ ↦ ?_
    push_cast
    simp only [c, Nat.cast_add, Nat.cast_one, mul_add, mul_sub, cos_add, cos_sub, sin_add, sin_sub]
    ring

/-- **Bernstein's inequality for trigonometric polynomials.** If a real trigonometric polynomial
of degree at most `n` is bounded in absolute value by `M`, then its derivative is bounded
in absolute value by `n * M`. -/
theorem abs_deriv_le_of_eq_sum_cos_add_sin {f : ℝ → ℝ} {n : ℕ} (a b : ℕ → ℝ)
    (hf : ∀ y : ℝ, f y = ∑ k ∈ range (n + 1), (a k * cos (k * y) + b k * sin (k * y)))
    {M : ℝ} (hM : ∀ y, |f y| ≤ M) (x : ℝ) :
    |deriv f x| ≤ n * M := by
  cases n with
  | zero =>
    have heq : f = fun _ ↦ a 0 := funext fun y ↦ by simp [hf y]
    simp [heq]
  | succ n =>
    obtain ⟨p, hp, hp_eq⟩ := exists_eval_cos_mul_sin_eq_odd_part n a b x
    have hodd (θ : ℝ) : p.eval (cos θ) * sin θ = (f (x + θ) - f (x - θ)) / 2 := by
      rw [hf (x + θ), hf (x - θ)]
      exact hp_eq θ
    have hbound (θ : ℝ) : |p.eval (cos θ) * sin θ| ≤ M := by
      rw [hodd, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by norm_num)]
      exact (abs_sub _ _).trans (by linarith [hM (x + θ), hM (x - θ)])
    have hd : DifferentiableAt ℝ f x := by
      rw [funext hf]
      fun_prop
    have hplus : HasDerivAt (fun θ ↦ x + θ) 1 (0 : ℝ) := (hasDerivAt_id' 0).const_add x
    have hminus : HasDerivAt (fun θ ↦ x - θ) (-1) (0 : ℝ) := (hasDerivAt_id' 0).const_sub x
    have hf₀ : HasDerivAt f (deriv f x) (x + 0) := by simpa using hd.hasDerivAt
    have hf₁ : HasDerivAt f (deriv f x) (x - 0) := by simpa using hd.hasDerivAt
    have hleft : HasDerivAt (fun θ ↦ (f (x + θ) - f (x - θ)) / 2) (deriv f x) 0 := by
      convert ((hf₀.comp 0 hplus).sub (hf₁.comp 0 hminus)).div_const 2 using 1
      · rfl
      · ring
    have hright : HasDerivAt (fun θ ↦ p.eval (cos θ) * sin θ) (p.eval 1) 0 := by
      refine HasDerivAt.congr_deriv
        (((p.hasDerivAt (cos 0)).comp 0 (hasDerivAt_cos 0)).mul (hasDerivAt_sin 0)) ?_
      simp
    rw [← funext hodd] at hleft
    rw [hleft.unique hright]
    simpa only [Nat.cast_succ] using
      p.abs_eval_le_of_abs_eval_cos_mul_sin_le hp hbound (x := 1) (by norm_num)

end TauCeti

namespace Polynomial

open Polynomial.Chebyshev

/-- **Bernstein's inequality for algebraic polynomials.** If `p` has degree at most `n` and
`|p(x)| ≤ M` on `[-1, 1]`, then `√(1 - x²) * |p'(x)| ≤ n * M` throughout that
interval. The left-hand side is zero outside the interval by the convention for `Real.sqrt`. -/
theorem sqrt_one_sub_sq_mul_abs_derivative_le {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n)
    {M : ℝ} (hM : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x| ≤ M)
    (x : ℝ) :
    √(1 - x ^ 2) * |p.derivative.eval x| ≤ n * M := by
  by_cases hx : 1 < |x|
  · have hsq : 1 ≤ x ^ 2 := by nlinarith [sq_abs x, sq_nonneg (|x| - 1)]
    have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM 0 (by norm_num))
    rw [sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hsq), zero_mul]
    positivity
  have hx' := abs_le.mp (le_of_not_gt hx)
  have hspan : p ∈ Submodule.span ℝ ((fun k : ℕ ↦ T ℝ k) '' (↑(range (n + 1)) : Set ℕ)) := by
    have hmem : p ∈ degreeLE ℝ n :=
      mem_degreeLE.mpr (p.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hp))
    rw [← (chebyshevTSequence ℝ).span_degreeLE (by simp)] at hmem
    simpa [chebyshevTSequence, ← Set.Iio_succ_eq_Iic] using hmem
  obtain ⟨a, ha⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℝ).mp hspan
  have hf (θ : ℝ) :
      p.eval (cos θ) = ∑ k ∈ range (n + 1), (a k * cos (k * θ) + 0 * sin (k * θ)) := by
    simpa [eval_finsetSum, eval_smul, T_real_cos] using congrArg (eval (cos θ)) ha.symm
  have hb := TauCeti.abs_deriv_le_of_eq_sum_cos_add_sin a (fun _ ↦ 0) hf
    (fun θ ↦ hM _ (cos_mem_Icc θ)) (arccos x)
  have hd := ((p.hasDerivAt (cos (arccos x))).comp (arccos x) (hasDerivAt_cos (arccos x))).deriv
  simp only [Function.comp_def] at hd
  rw [hd, abs_mul, abs_neg, cos_arccos hx'.1 hx'.2, sin_arccos,
    abs_of_nonneg (sqrt_nonneg _), mul_comm] at hb
  exact hb

/-- **Markov's inequality.** If `p` has degree at most `n` and `|p(x)| ≤ M` on `[-1, 1]`,
then `|p'(x)| ≤ n² * M` throughout that interval. -/
theorem abs_eval_derivative_le_sq_mul {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n)
    {M : ℝ} (hM : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x| ≤ M)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |p.derivative.eval x| ≤ (n : ℝ) ^ 2 * M := by
  cases n with
  | zero =>
    rw [derivative_eq_zero.mpr (Nat.eq_zero_of_le_zero hp)]
    simp
  | succ n =>
    have hdeg : p.derivative.natDegree ≤ n := (p.natDegree_derivative_le).trans (by omega)
    have hweighted (θ : ℝ) : |p.derivative.eval (cos θ) * sin θ| ≤ (n + 1 : ℕ) * M := by
      rw [abs_mul, abs_sin_eq_sqrt_one_sub_cos_sq, mul_comm]
      exact p.sqrt_one_sub_sq_mul_abs_derivative_le hp hM (cos θ)
    calc
      |p.derivative.eval x| ≤ ((n : ℝ) + 1) * ((n + 1 : ℕ) * M) :=
        p.derivative.abs_eval_le_of_abs_eval_cos_mul_sin_le hdeg hweighted hx
      _ = (n + 1 : ℕ) ^ (2 : ℕ) * M := by
        push_cast
        ring

end Polynomial
