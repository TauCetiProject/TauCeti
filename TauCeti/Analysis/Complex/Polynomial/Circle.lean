/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Complex.Circle
public import TauCeti.Analysis.Complex.Polynomial.ConjugateReflection
-- Proof-only: derivatives of polynomials and of conjugates, sums over `Icc (-n) n`, split
-- polynomials and the circle (`z * conj z = 1`, its infinitude and `Circle.exp` with its
-- derivative).
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Star
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Algebra.Polynomial.Splits
import TauCeti.Analysis.Complex.Circle.Basic

/-!
# Complex polynomials on the unit circle

On the unit circle the conjugate reflection `reflect N (P.map conj)` of a complex polynomial `P`
of degree at most `N` takes the value `z ^ N * conj (P z)`. A complex polynomial is determined by
its values on the unit circle. If the twisted values `conj z ^ n * P z` are real on the circle,
then `P` has degree at most `2 * n` and equals its conjugate reflection of index `2 * n`. If they
are nonnegative, then each root of `P` on the circle is a root of `P'`.

A polynomial `q` with no zero in the open unit disc is determined by `q * reflect N (q.map conj)`
and the phase of its constant coefficient.

## Main statements

* `Polynomial.eval_reflect_map_conj_circle`: the value `z ^ N * conj (P z)` of the conjugate
  reflection on the unit circle, and its form `TauCeti.eval_reversedPoly` for the reversed
  polynomial `TauCeti.reversedPoly N P`.
* `Polynomial.eval_mul_reflect_map_conj_circle`: the value `z ^ n * ‖q z‖ ^ 2` of
  `q * reflect n (q.map conj)` on the unit circle.
* `Polynomial.eval_X_sub_C_mul_X_sub_C_inv_conj_circle`: the value
  `-z * (conj η)⁻¹ * ‖z - η‖ ^ 2` of `(X - C η) * (X - C (conj η)⁻¹)` on the unit circle.
* `Polynomial.funext_on_circle`: two complex polynomials that agree on the unit circle are
  equal.
* `Polynomial.natDegree_le_two_mul_of_forall_im_eq_zero` and
  `Polynomial.reflect_map_conj_eq_of_forall_im_eq_zero`: if `conj z ^ n * P z` is real on the
  circle, then `P.natDegree ≤ 2 * n` and `reflect (2 * n) (P.map conj) = P`.
* `Polynomial.eval_derivative_eq_zero_of_nonneg`: if `conj z ^ n * P z ≥ 0` on the circle, then
  `P'` vanishes at each root of `P` on the circle.
* `Polynomial.rootMultiplicity_eq_of_mul_reflect_map_conj_eq` and
  `Polynomial.eq_of_mul_reflect_map_conj_eq`: two polynomials of degree at most `N` with no zero
  in the open unit disc and the same product `q * reflect N (q.map conj)` have the same root
  multiplicities, and they are equal if `0 < q₁.coeff 0 * conj (q₂.coeff 0)`.
* `Polynomial.exists_sum_mul_zpow_eq_eval_re`: on the unit circle, a real polynomial in `Re z` of
  degree at most `n` is a trigonometric polynomial of degree at most `n` with real coefficients.
-/

public section

open ComplexConjugate Set
open scoped ComplexOrder

namespace Polynomial

/-- On the unit circle, the conjugate reflection `reflect N (P.map conj)` of a complex polynomial
`P` of degree at most `N` takes the value `z ^ N * conj (P z)`. -/
@[simp]
theorem eval_reflect_map_conj_circle {P : ℂ[X]} {N : ℕ} (hP : P.natDegree ≤ N) (z : Circle) :
    (reflect N (P.map (starRingEnd ℂ))).eval (z : ℂ) = (z : ℂ) ^ N * conj (P.eval (z : ℂ)) := by
  rw [eval_reflect_map_conj hP (Circle.coe_ne_zero z), Circle.inv_conj_coe]

/-- On the unit circle, `q * reflect n (q.map conj)` takes the value `z ^ n * ‖q z‖ ^ 2` for a
complex polynomial `q` of degree at most `n`. -/
theorem eval_mul_reflect_map_conj_circle {n : ℕ} {q : ℂ[X]} (hq : q.natDegree ≤ n) (z : Circle) :
    (q * reflect n (q.map (starRingEnd ℂ))).eval (z : ℂ) =
      (z : ℂ) ^ n * ((‖q.eval (z : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
  rw [eval_mul, eval_reflect_map_conj_circle hq, Complex.ofReal_pow, ← Complex.mul_conj']
  ring

/-- On the unit circle, `(X - C η) * (X - C (conj η)⁻¹)` takes the value
`-z * (conj η)⁻¹ * ‖z - η‖ ^ 2` for `η ≠ 0`. -/
theorem eval_X_sub_C_mul_X_sub_C_inv_conj_circle {η : ℂ} (hη : η ≠ 0) (z : Circle) :
    ((X - C η) * (X - C (conj η)⁻¹)).eval (z : ℂ) =
      -(z : ℂ) * (conj η)⁻¹ * ((‖(z : ℂ) - η‖ ^ 2 : ℝ) : ℂ) := by
  have hc : conj η * (conj η)⁻¹ = 1 := mul_inv_cancel₀ ((_root_.map_ne_zero _).2 hη)
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sub]
  simp only [eval_mul, eval_sub, eval_X, eval_C]
  linear_combination ((z : ℂ) - η) * (conj η)⁻¹ * Circle.coe_mul_conj z -
    ((z : ℂ) - η) * (z : ℂ) * hc

/-- Two complex polynomials that take the same value at every point of the unit circle are
equal. -/
theorem funext_on_circle {P Q : ℂ[X]} (h : ∀ z : Circle, P.eval (z : ℂ) = Q.eval (z : ℂ)) :
    P = Q := by
  have hinf : (range ((↑) : Circle → ℂ)).Infinite :=
    infinite_range_of_injective (α := Circle) Circle.coe_injective
  exact eq_of_infinite_eval_eq _ _ (hinf.mono (by rintro _ ⟨z, rfl⟩; exact h z))

/-- If the twisted values `conj z ^ n * P z` are real on the unit circle, then
`z ^ d * conj (P z) = z ^ (d - 2 * n) * P z` there for `2 * n ≤ d`. -/
private lemma pow_mul_conj_eval_eq {n d : ℕ} {P : ℂ[X]} (hd : 2 * n ≤ d)
    (h : ∀ z : Circle, (conj (z : ℂ) ^ n * P.eval (z : ℂ)).im = 0) (z : Circle) :
    (z : ℂ) ^ d * conj (P.eval (z : ℂ)) = (z : ℂ) ^ (d - 2 * n) * P.eval (z : ℂ) := by
  have hreal := Complex.conj_eq_iff_im.2 (h z)
  rw [map_mul, map_pow, Complex.conj_conj] at hreal
  have hpow : (z : ℂ) ^ d = (z : ℂ) ^ (d - 2 * n) * (z : ℂ) ^ n * (z : ℂ) ^ n := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  calc (z : ℂ) ^ d * conj (P.eval (z : ℂ))
      = (z : ℂ) ^ (d - 2 * n) * (z : ℂ) ^ n * ((z : ℂ) ^ n * conj (P.eval (z : ℂ))) := by
        rw [hpow]; ring
    _ = (z : ℂ) ^ (d - 2 * n) * ((z : ℂ) * conj (z : ℂ)) ^ n * P.eval (z : ℂ) := by
        rw [hreal]; ring
    _ = (z : ℂ) ^ (d - 2 * n) * P.eval (z : ℂ) := by
        rw [Circle.coe_mul_conj, one_pow, mul_one]

/-- A complex polynomial `P` whose twisted values `conj z ^ n * P z` are real on the unit circle
has degree at most `2 * n`. -/
theorem natDegree_le_two_mul_of_forall_im_eq_zero {n : ℕ} {P : ℂ[X]}
    (h : ∀ z : Circle, (conj (z : ℂ) ^ n * P.eval (z : ℂ)).im = 0) : P.natDegree ≤ 2 * n := by
  by_contra hlt
  rw [not_le] at hlt
  have hP0 : P ≠ 0 := by rintro rfl; simp at hlt
  -- with `d = P.natDegree`, `reflect d (P.map conj) = X ^ (d - 2 * n) * P`: compare the constant
  -- coefficients
  have hrefl : reflect P.natDegree (P.map (starRingEnd ℂ)) = X ^ (P.natDegree - 2 * n) * P :=
    funext_on_circle fun z ↦ by
      rw [eval_reflect_map_conj_circle le_rfl, eval_mul, eval_pow, eval_X,
        pow_mul_conj_eval_eq hlt.le h z]
  have h0 := congrArg (fun p : ℂ[X] ↦ p.coeff 0) hrefl
  rw [coeff_reflect, revAt_zero, coeff_map, coeff_X_pow_mul', ite_eq_right (by omega)] at h0
  exact hP0 (leadingCoeff_eq_zero.1 ((_root_.map_eq_zero _).1 h0))

/-- A complex polynomial `P` whose twisted values `conj z ^ n * P z` are real on the unit circle
is equal to its conjugate reflection `reflect (2 * n) (P.map conj)`. -/
theorem reflect_map_conj_eq_of_forall_im_eq_zero {n : ℕ} {P : ℂ[X]}
    (h : ∀ z : Circle, (conj (z : ℂ) ^ n * P.eval (z : ℂ)).im = 0) :
    reflect (2 * n) (P.map (starRingEnd ℂ)) = P :=
  funext_on_circle fun z ↦ by
    rw [eval_reflect_map_conj_circle (natDegree_le_two_mul_of_forall_im_eq_zero h),
      pow_mul_conj_eval_eq le_rfl h z, Nat.sub_self, pow_zero, one_mul]

/-- A function `f : ℝ → ℂ` with `0 ≤ f t` for all `t` (in the `ComplexOrder` scope) and
`f 0 = 0` has derivative `0` at `0`. -/
private lemma hasDerivAt_eq_zero_of_nonneg {f : ℝ → ℂ} {f' : ℂ} (hf : HasDerivAt f f' 0)
    (hnn : ∀ t, 0 ≤ f t) (h0 : f 0 = 0) : f' = 0 := by
  have hre := IsLocalMin.hasDerivAt_eq_zero (f := fun t ↦ (f t).re) (a := 0)
    (Filter.Eventually.of_forall fun t ↦ by simpa [h0] using (Complex.nonneg_iff.1 (hnn t)).1)
    (by simpa only [Function.comp_def, Complex.reCLM_apply] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hf)
  have him : HasDerivAt (fun t ↦ (f t).im) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ (Complex.nonneg_iff.1 (hnn t)).2.symm)
  have him' : HasDerivAt (fun t ↦ (f t).im) f'.im 0 := by
    simpa only [Function.comp_def, Complex.imCLM_apply] using
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hf
  exact Complex.ext hre (him'.unique him)

/-- If the twisted values `conj z ^ n * P z` of a complex polynomial `P` are nonnegative on the
unit circle (in the `ComplexOrder` scope), then the derivative of `P` vanishes at each root of
`P` on the circle. -/
theorem eval_derivative_eq_zero_of_nonneg {n : ℕ} {P : ℂ[X]}
    (hnn : ∀ z : Circle, 0 ≤ conj (z : ℂ) ^ n * P.eval (z : ℂ)) {ζ : Circle}
    (hroot : P.eval (ζ : ℂ) = 0) : P.derivative.eval (ζ : ℂ) = 0 := by
  let γ : ℝ → ℂ := fun t ↦ (ζ : ℂ) * (Circle.exp t : ℂ)
  have hγ0 : γ 0 = ζ := by simp [γ]
  have hderiv : HasDerivAt γ ((ζ : ℂ) * Complex.I) 0 := by
    simpa only [Circle.exp_zero, Circle.coe_one, mul_one] using
      (TauCeti.hasDerivAt_coe_circleExp 0).const_mul (ζ : ℂ)
  -- the twisted values `f t` along the circle; `f 0 = 0` is their minimum
  let f : ℝ → ℂ := fun t ↦ star (γ t) ^ n * P.eval (γ t)
  set f' := star (ζ : ℂ) ^ n * (P.derivative.eval (ζ : ℂ) * ((ζ : ℂ) * Complex.I)) with hf'
  have hf : HasDerivAt f f' 0 := by
    have h := (hderiv.star.pow n).mul ((P.hasDerivAt (γ 0)).comp 0 hderiv)
    simp only [Pi.pow_apply, Function.comp_apply, hγ0, hroot, mul_zero, zero_add] at h
    exact h
  have hnn' : ∀ t, 0 ≤ f t := fun t ↦ by
    simpa only [f, γ, Circle.coe_mul, starRingEnd_apply] using hnn (ζ * Circle.exp t)
  have hf0 : f 0 = 0 := by simp only [f, hγ0, hroot, mul_zero]
  simpa [hf', Circle.coe_ne_zero, Complex.I_ne_zero] using
    hasDerivAt_eq_zero_of_nonneg hf hnn' hf0

/-- Two polynomials `q₁`, `q₂` of degree at most `N` with no zero in the open unit disc
and `q₁ * reflect N (q₁.map conj) = q₂ * reflect N (q₂.map conj)` have the same multiplicity at
each point. -/
theorem rootMultiplicity_eq_of_mul_reflect_map_conj_eq {N : ℕ} {q₁ q₂ : ℂ[X]}
    (hq₁ : q₁.natDegree ≤ N) (hq₂ : q₂.natDegree ≤ N)
    (h₁ : ∀ w : ℂ, ‖w‖ < 1 → q₁.eval w ≠ 0) (h₂ : ∀ w : ℂ, ‖w‖ < 1 → q₂.eval w ≠ 0)
    (heq : q₁ * reflect N (q₁.map (starRingEnd ℂ)) = q₂ * reflect N (q₂.map (starRingEnd ℂ)))
    (α : ℂ) : q₁.rootMultiplicity α = q₂.rootMultiplicity α := by
  have hzero : ∀ q : ℂ[X], (∀ w : ℂ, ‖w‖ < 1 → q.eval w ≠ 0) → ∀ w : ℂ, ‖w‖ < 1 →
      q.rootMultiplicity w = 0 := fun q hq w hw ↦ rootMultiplicity_eq_zero (hq w hw)
  have h := congrArg (rootMultiplicity α) heq
  rcases lt_trichotomy ‖α‖ 1 with hlt | h1 | hgt
  · rw [hzero q₁ h₁ α hlt, hzero q₂ h₂ α hlt]
  · -- on the circle, `(conj α)⁻¹ = α` and the multiplicity in the product is doubled
    have hα : α ≠ 0 := norm_ne_zero_iff.1 (by rw [h1]; exact one_ne_zero)
    rw [rootMultiplicity_mul_reflect_map_conj hq₁ hα, rootMultiplicity_mul_reflect_map_conj hq₂ hα,
      Complex.inv_conj_eq_self_of_norm_eq_one h1] at h
    omega
  · -- outside the closed disc, `(conj α)⁻¹` lies in the open disc
    have hα : α ≠ 0 := norm_pos_iff.1 (by linarith)
    have hβ : ‖(conj α)⁻¹‖ < 1 := by
      rw [norm_inv, Complex.norm_conj]
      exact inv_lt_one_of_one_lt₀ hgt
    rw [rootMultiplicity_mul_reflect_map_conj hq₁ hα, rootMultiplicity_mul_reflect_map_conj hq₂ hα,
      hzero q₁ h₁ _ hβ, hzero q₂ h₂ _ hβ] at h
    omega

/-- Two polynomials `q₁`, `q₂` of degree at most `N` with no zero in the open unit disc,
`0 < q₁.coeff 0 * conj (q₂.coeff 0)` (in the `ComplexOrder` scope) and
`q₁ * reflect N (q₁.map conj) = q₂ * reflect N (q₂.map conj)` are equal. -/
theorem eq_of_mul_reflect_map_conj_eq {N : ℕ} {q₁ q₂ : ℂ[X]} (hq₁ : q₁.natDegree ≤ N)
    (hq₂ : q₂.natDegree ≤ N) (h₁ : ∀ w : ℂ, ‖w‖ < 1 → q₁.eval w ≠ 0)
    (h₂ : ∀ w : ℂ, ‖w‖ < 1 → q₂.eval w ≠ 0) (hc : 0 < q₁.coeff 0 * conj (q₂.coeff 0))
    (heq : q₁ * reflect N (q₁.map (starRingEnd ℂ)) = q₂ * reflect N (q₂.map (starRingEnd ℂ))) :
    q₁ = q₂ := by
  have hc₁ : q₁.coeff 0 ≠ 0 := fun h ↦ by simp [h] at hc
  have hc₂ : q₂.coeff 0 ≠ 0 := fun h ↦ by simp [h] at hc
  have hq₁0 : q₁ ≠ 0 := fun h ↦ hc₁ (by rw [h, coeff_zero])
  -- both polynomials have the same roots, so they differ by their constant coefficients
  have hroots : q₁.roots = q₂.roots := by
    classical
    ext α
    rw [count_roots, count_roots]
    exact rootMultiplicity_eq_of_mul_reflect_map_conj_eq hq₁ hq₂ h₁ h₂ heq α
  have e₁ := (IsAlgClosed.splits q₁).eq_C_mul_prod_roots_of_coeff_zero_ne_zero hc₁
  have e₂ := (IsAlgClosed.splits q₂).eq_C_mul_prod_roots_of_coeff_zero_ne_zero hc₂
  rw [hroots] at e₁
  set c₁ := q₁.coeff 0
  set c₂ := q₂.coeff 0
  set Q := (q₂.roots.map fun α ↦ 1 - C α⁻¹ * X).prod
  have hQ0 : Q ≠ 0 := fun hQ ↦ hq₁0 (by rw [e₁, hQ, mul_zero])
  have hQ : Q * reflect N (Q.map (starRingEnd ℂ)) ≠ 0 := by
    refine mul_ne_zero hQ0 ?_
    rw [Ne, reflect_eq_zero_iff]
    exact Polynomial.map_ne_zero hQ0
  -- the constants have the same norm, and `c₁ * conj c₂` is positive
  have hnorm : C (c₁ * conj c₁) * (Q * reflect N (Q.map (starRingEnd ℂ))) =
      C (c₂ * conj c₂) * (Q * reflect N (Q.map (starRingEnd ℂ))) := by
    rwa [e₁, e₂, C_mul_mul_reflect_map_conj, C_mul_mul_reflect_map_conj] at heq
  have h := C_inj.1 (mul_right_cancel₀ hQ hnorm)
  rw [Complex.mul_conj', Complex.mul_conj'] at h
  have hn : ‖c₁‖ = ‖c₂‖ := by
    have : ‖c₁‖ ^ 2 = ‖c₂‖ ^ 2 := by exact_mod_cast h
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this
  have hx := Complex.eq_coe_norm_of_nonneg hc.le
  rw [norm_mul, Complex.norm_conj, hn, Complex.ofReal_mul, ← sq, ← Complex.mul_conj'] at hx
  rw [e₁, e₂, mul_right_cancel₀ ((_root_.map_ne_zero _).2 hc₂) hx]

/-- On the unit circle, a real polynomial in `Re z` of degree at most `n` is a trigonometric
polynomial `∑_{|k| ≤ n} a k z ^ k` with real coefficients. -/
theorem exists_sum_mul_zpow_eq_eval_re {n : ℕ} {S : ℝ[X]} (hS : S.natDegree ≤ n) :
    ∃ a : ℤ → ℝ, ∀ z : Circle,
      ∑ k ∈ Finset.Icc (-(n : ℤ)) n, (a k : ℂ) * (z : ℂ) ^ k = ((S.eval (z : ℂ).re : ℝ) : ℂ) := by
  -- on the circle `z ^ n * S (Re z)` is a polynomial `A` in `z`, as `2 * z * Re z = z ^ 2 + 1`
  let A : ℝ[X] := ∑ k ∈ Finset.range (n + 1),
    C (S.coeff k) * ((C (1 / 2) * (X ^ 2 + 1)) ^ k * X ^ (n - k))
  have hA : A.natDegree < 2 * n + 1 := by
    refine Nat.lt_succ_of_le (natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_)
    have hk := Finset.mem_range.1 hk
    calc _ ≤ k * 2 + (n - k) := by compute_degree
      _ ≤ 2 * n := by omega
  have hAz (z : Circle) : aeval (z : ℂ) A = (z : ℂ) ^ n * ((S.eval (z : ℂ).re : ℝ) : ℂ) := by
    have hz : (1 / 2 : ℂ) * ((z : ℂ) ^ 2 + 1) = z * (z : ℂ).re := by
      linear_combination (z : ℂ) / 2 * Circle.coe_add_inv_coe z -
        (1 / 2 : ℂ) * mul_inv_cancel₀ (Circle.coe_ne_zero z)
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hS), Complex.ofReal_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk : n = k + (n - k) := by have := Finset.mem_range.1 hk; omega
    simp only [map_mul, map_pow, map_add, aeval_C, aeval_X, map_one, Complex.coe_algebraMap,
      Complex.ofReal_mul, Complex.ofReal_pow]
    rw [show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by push_cast; rfl, hz]
    conv_rhs => rw [hk, pow_add]
    ring
  refine ⟨fun j ↦ A.coeff (j + n).toNat, fun z ↦ ?_⟩
  have hz0 := Circle.coe_ne_zero z
  refine mul_left_cancel₀ (pow_ne_zero n hz0) ?_
  rw [← hAz, aeval_eq_sum_range' hA, Finset.sum_Icc_neg_natCast_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  beta_reduce
  rw [zpow_sub₀ hz0, zpow_natCast, zpow_natCast, sub_add_cancel, Int.toNat_natCast,
    Complex.real_smul]
  field_simp

end Polynomial

namespace TauCeti

open Polynomial

/-- On the unit circle, `reversedPoly n p` takes the value `zⁿ conj (p z)` when
`p.natDegree ≤ n`. -/
theorem eval_reversedPoly {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) (z : Circle) :
    (reversedPoly n p).eval (z : ℂ) = (z : ℂ) ^ n * conj (p.eval (z : ℂ)) := by
  rw [reversedPoly_def, eval_reflect_map_conj_circle hp]

end TauCeti
