/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Lame.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Lamé polynomials at degenerate moduli

* `TauCeti.IsLamePolynomial.eq_zero_and_eq_zero_of_one_le_sq` shows that for `k² ≥ 1` only
  order and eigenvalue zero are possible.
* `TauCeti.IsLamePolynomial.eigenvalue_eq_sq_of_modulus_zero` computes the eigenvalue at
  `k = 0` from the type and the degree of the polynomial part.
-/

public section

noncomputable section

open Polynomial Set
open scoped Real Topology

namespace TauCeti

open TauCeti.Real (jacobiSn)

variable {k h : ℝ} {n : ℕ} {s c d : Bool} {P : ℝ[X]}

/-! ### Moduli with `k² ≥ 1` -/

/-- For `k² ≥ 1` the functions `sn`, `cn`, `dn` have the values `sin`, `cos` and `√(1 - k² sin²)`.
For a nonnegative radicand, the square of `sn^s cn^c dn^d P(sn²)` is a polynomial in `sin²`. -/
private theorem sq_eq_eval_of_one_le_sq (hk : 1 ≤ k ^ 2) (P : ℝ[X]) {z : ℝ}
    (hz : 0 ≤ 1 - k ^ 2 * Real.sin z ^ 2) :
    (lameTypeFactor k s c d z * P.eval (jacobiSn k z ^ 2)) ^ 2 =
      (lameTypeFactorSq k s c d * P ^ 2).eval (Real.sin z ^ 2) := by
  have hsn : jacobiSn k z = Real.sin z := by
    rw [Real.jacobiSn_def, Real.jacobiAm_of_one_le_sq hk, id]
  rw [← hsn] at hz ⊢
  rw [eval_mul, eval_pow, mul_pow, lameTypeFactor_sq_of_nonneg hz]

/-- For `k² ≥ 1` the equation satisfied by the square `U(sin²)` of a Lamé polynomial is an identity
between polynomials. -/
private theorem two_mul_X_mul_derivative_sq_add_eq (hk : 1 ≤ k ^ 2)
    (hP : IsLamePolynomial n k h s c d P) {U : ℝ[X]} (hU : U = lameTypeFactorSq k s c d * P ^ 2) :
    2 * X * (1 - X) * derivative U ^ 2 + 2 * (C (n * (n + 1) * k ^ 2) * X - C h) * U ^ 2 =
      U * (4 * X * (1 - X) * derivative (derivative U) + 2 * (1 - 2 * X) * derivative U) := by
  obtain ⟨hu, hode⟩ := (isHillSolution_ofReal_iff h _).1 hP.isHillSolution
  set u := fun z ↦ lameTypeFactor k s c d z * P.eval (jacobiSn k z ^ 2)
  have hsn (z : ℝ) : jacobiSn k z = Real.sin z := by
    rw [Real.jacobiSn_def, Real.jacobiAm_of_one_le_sq hk, id]
  have hV : IsOpen {z : ℝ | 0 < 1 - k ^ 2 * Real.sin z ^ 2} :=
    isOpen_lt continuous_const (by fun_prop)
  have hsq {z : ℝ} (hz : 0 < 1 - k ^ 2 * Real.sin z ^ 2) : u z ^ 2 = U.eval (Real.sin z ^ 2) :=
    hU ▸ sq_eq_eval_of_one_le_sq hk P hz.le
  have hd₁ (z : ℝ) : HasDerivAt u (deriv u z) z :=
    (hu.differentiable two_ne_zero z).hasDerivAt
  have hd₂ (z : ℝ) : HasDerivAt (deriv u) (deriv (deriv u) z) z :=
    ((contDiff_succ_iff_deriv (n := 1).1 hu).2.2.differentiable one_ne_zero z).hasDerivAt
  have hsin (z : ℝ) : HasDerivAt (fun z ↦ Real.sin z ^ 2) (2 * Real.sin z * Real.cos z) z := by
    simpa using (Real.hasDerivAt_sin z).fun_pow 2
  -- The first and the second derivative of `u² = U(sin²)`.
  have h₁ {z : ℝ} (hz : 0 < 1 - k ^ 2 * Real.sin z ^ 2) : 2 * u z * deriv u z =
      (derivative U).eval (Real.sin z ^ 2) * (2 * Real.sin z * Real.cos z) :=
    ((by simpa using (hd₁ z).fun_pow 2 : HasDerivAt (fun z ↦ u z ^ 2) _ z).congr_of_eventuallyEq
      (by filter_upwards [hV.mem_nhds hz] with y hy using (hsq hy).symm)).unique
      ((U.hasDerivAt _).comp z (hsin z))
  have h₂ {z : ℝ} (hz : 0 < 1 - k ^ 2 * Real.sin z ^ 2) :=
    ((((hd₁ z).const_mul 2).mul (hd₂ z)).congr_of_eventuallyEq
      (by filter_upwards [hV.mem_nhds hz] with y hy using (h₁ hy).symm)).unique
      ((((derivative U).hasDerivAt _).comp z (hsin z)).mul
        (((Real.hasDerivAt_sin z).const_mul 2).mul (Real.hasDerivAt_cos z)))
  have hk₀ : 0 < k ^ 2 := one_pos.trans_le hk
  refine eq_of_infinite_eval_eq _ _ ((Ioo_infinite (inv_pos.2 hk₀)).mono fun ξ hξ ↦ ?_)
  -- A point `ξ` of `(0, k⁻²)` is `sin² z` for some `z`.
  obtain ⟨z, rfl⟩ : ∃ z, Real.sin z ^ 2 = ξ :=
    ⟨Real.arcsin √ξ, by
      rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg ξ])
        (Real.sqrt_le_one.2 (hξ.2.le.trans (inv_le_one_of_one_le₀ hk))), Real.sq_sqrt hξ.1.le]⟩
  have hz : 0 < 1 - k ^ 2 * Real.sin z ^ 2 := by
    have := mul_lt_mul_of_pos_left hξ.2 hk₀
    rw [mul_inv_cancel₀ hk₀.ne'] at this
    linarith
  have h₀ := hsq hz
  have h₁ := h₁ hz
  have h₂ := h₂ hz
  have h₃ : deriv (deriv u) z + (h + lamePotential n k z) * u z = 0 := hode z
  rw [lamePotential_def, hsn] at h₃
  simp only [Function.comp_apply, Pi.mul_apply] at h₂
  simp only [mem_ofPred_eq, eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_C, eval_one,
    eval_ofNat, ← h₀] at h₁ h₂ ⊢
  linear_combination u z ^ 2 * h₂ -
    (u z * deriv u z + Real.sin z * Real.cos z * (derivative U).eval (Real.sin z ^ 2)) * h₁ -
    2 * u z ^ 3 * h₃ +
    (u z ^ 2 * (4 * Real.sin z ^ 2 * (derivative (derivative U)).eval (Real.sin z ^ 2) +
        2 * (derivative U).eval (Real.sin z ^ 2)) -
      2 * Real.sin z ^ 2 * (derivative U).eval (Real.sin z ^ 2) ^ 2) * Real.cos_sq' z

/-- In the identity of `two_mul_X_mul_derivative_sq_add_eq` with a nonzero factor `a` in the
potential, the term `a X U²` has a degree greater than all others unless `U` is constant. -/
private theorem natDegree_eq_zero_of_two_mul_X_mul_eq {a : ℝ} (ha : a ≠ 0) {U : ℝ[X]}
    (hode : 2 * X * (1 - X) * derivative U ^ 2 + 2 * (C a * X - C h) * U ^ 2 =
      U * (4 * X * (1 - X) * derivative (derivative U) + 2 * (1 - 2 * X) * derivative U)) :
    U.natDegree = 0 := by
  by_contra hn
  have hU₀ : U ≠ 0 := ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero hn)
  set n := U.natDegree with hdeg
  have h₁ := natDegree_derivative_le U
  have h₂ := natDegree_derivative_le (derivative U)
  have hXU : (X * derivative U).natDegree ≤ n := (natDegree_mul_le_of_le natDegree_X_le h₁).trans
    (by omega)
  have hXXU : (X * (X * derivative (derivative U))).natDegree ≤ n := by
    rcases eq_or_ne (derivative U).natDegree 0 with h0 | h0
    · simp [derivative_of_natDegree_zero h0]
    · exact (natDegree_mul_le_of_le natDegree_X_le
        (natDegree_mul_le_of_le natDegree_X_le h₂)).trans (by omega)
  have hXU' : (X * derivative (derivative U)).natDegree ≤ n :=
    (natDegree_mul_le_of_le natDegree_X_le h₂).trans (by omega)
  -- The term with `X U²` has degree `2n + 1`, all others at most `2n`.
  have hpoly : C (2 * a) * (X * (U * U)) =
      U * (C 4 * (X * derivative (derivative U)) - C 4 * (X * (X * derivative (derivative U))) +
        C 2 * derivative U - C 4 * (X * derivative U)) -
      C 2 * (X * derivative U * derivative U) + C 2 * (X * derivative U * (X * derivative U)) +
      C (2 * h) * (U * U) := by
    rw [C_mul (a := 2) (b := h), C_mul (a := 2) (b := a), map_ofNat C, map_ofNat C]
    linear_combination hode
  have hmul {p q : ℝ[X]} (b : ℝ) (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) :
      (C b * (p * q)).natDegree ≤ n + n :=
    (natDegree_C_mul_le _ _).trans (natDegree_mul_le_of_le hp hq)
  have hC {p : ℝ[X]} (b : ℝ) (hp : p.natDegree ≤ n) : (C b * p).natDegree ≤ n :=
    (natDegree_C_mul_le _ _).trans hp
  have hsub {p q : ℝ[X]} {m : ℕ} (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ m) :
      (p - q).natDegree ≤ m :=
    (natDegree_sub_le_of_le hp hq).trans (max_self m).le
  have hU' : (derivative U).natDegree ≤ n := h₁.trans (by omega)
  have hle := natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
    (hsub (natDegree_mul_le_of_le le_rfl (hsub (natDegree_add_le_of_degree_le
      (hsub (hC 4 hXU') (hC 4 hXXU)) (hC 2 hU')) (hC 4 hXU))) (hmul 2 hXU hU'))
    (hmul 2 hXU hXU)) (hmul (2 * h) le_rfl le_rfl)
  rw [← hpoly, natDegree_C_mul (mul_ne_zero two_ne_zero ha),
    natDegree_X_mul (mul_ne_zero hU₀ hU₀), natDegree_mul hU₀ hU₀, ← hdeg] at hle
  omega

/-- For `k² ≥ 1` a Lamé polynomial has order `0` and eigenvalue `0`. -/
theorem IsLamePolynomial.eq_zero_and_eq_zero_of_one_le_sq (hk : 1 ≤ k ^ 2)
    (hP : IsLamePolynomial n k h s c d P) : n = 0 ∧ h = 0 := by
  have hk₀ : k ≠ 0 := by
    rintro rfl
    norm_num at hk
  set U := lameTypeFactorSq k s c d * P ^ 2 with hU
  have hode := two_mul_X_mul_derivative_sq_add_eq hk hP hU
  have hU₀ : U ≠ 0 := mul_ne_zero (lameTypeFactorSq_ne_zero k s c d) (pow_ne_zero 2 hP.ne_zero)
  have hdeg : U.natDegree = n := hP.natDegree_lameTypeFactorSq_mul_sq hk₀
  have hn : n = 0 := by
    by_contra hn
    exact hn (hdeg ▸ natDegree_eq_zero_of_two_mul_X_mul_eq (by positivity) hode)
  subst hn
  obtain ⟨a, ha⟩ := natDegree_eq_zero.1 hdeg
  have ha₀ : a ≠ 0 := fun h ↦ hU₀ (by rw [← ha, h, C_0])
  refine ⟨rfl, ?_⟩
  have := congrArg (eval 0) hode
  simpa [← ha, ha₀] using this

/-! ### Modulus zero -/

/-- At zero modulus the eigenvalue of the Lamé polynomial operator depends only on the
degree of the eigenvector and the exponents of `sn` and `cn`, for any real order. -/
theorem _root_.Module.End.HasEigenvector.lame_eigenvalue_eq_sq_of_modulus_zero {ν : ℝ}
    (hP : Module.End.HasEigenvector (lamePolynomialOperator ν 0 s c d) h P) :
    h = (2 * P.natDegree + s.toNat + c.toNat) ^ 2 := by
  have hL := congrArg (fun Q : ℝ[X] ↦ Q.coeff P.natDegree)
    hP.apply_eq_smul
  have h0 : P.coeff P.natDegree ≠ 0 := leadingCoeff_ne_zero.2 hP.2
  have h1 : P.coeff (P.natDegree + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  refine mul_right_cancel₀ h0 ?_
  cases hm : P.natDegree with
  | zero =>
    simp only [hm, coeff_zero_lamePolynomialOperator, smul_eq_C_mul, coeff_C_mul] at hL h1 ⊢
    rw [zero_add] at h1
    rw [← hL, h1]
    cases s <;> cases c <;> norm_num
  | succ m =>
    simp only [hm, coeff_succ_lamePolynomialOperator, smul_eq_C_mul, coeff_C_mul] at hL h1 ⊢
    rw [add_assoc, one_add_one_eq_two] at h1
    rw [← hL, h1]
    cases s <;> cases c <;> simp only [Bool.toNat_true, Bool.toNat_false] <;> push_cast <;> ring

/-- At `k = 0` the eigenvalue of a Lamé polynomial is determined by its type and degree. -/
theorem IsLamePolynomial.eigenvalue_eq_sq_of_modulus_zero
    (hP : IsLamePolynomial n 0 h s c d P) :
    h = (2 * P.natDegree + s.toNat + c.toNat) ^ 2 :=
  ((isLamePolynomial_iff (by norm_num)).1 hP).2.lame_eigenvalue_eq_sq_of_modulus_zero

end TauCeti
