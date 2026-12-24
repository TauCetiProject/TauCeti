/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Complex.Circle
-- The remaining imports are proof-only: sums over `Icc (-n) n`, the quotient by `X - C ζ` at a
-- root, polynomials from coefficient vectors, the circle (`conj z * z = 1` and phases), the
-- conjugate reflection, complex polynomials on the circle, polynomials fixed by conjugation and
-- Chebyshev polynomials at cosines.
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.Algebra.Polynomial.OfFn
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Analysis.Complex.Polynomial.Circle
import TauCeti.Analysis.Complex.Polynomial.ConjugateReflection
import TauCeti.Analysis.Complex.Polynomial.Conjugation

/-!
# The Fejér–Riesz theorem

A trigonometric polynomial `p z = ∑_{|k| ≤ n} a k z ^ k` that is nonnegative on the unit circle
and not identically zero there is `‖q z‖ ^ 2` on the circle for exactly one polynomial `q` of
degree at most `n` with no zero in the open unit disc and a constant coefficient `q.coeff 0` that
is real and positive. Here `0 < q.coeff 0` is the order of the `ComplexOrder` scope, in which
`0 < c` means that `c` is real and positive.

If the coefficients `a k` are real, then so are those of `q`. The trigonometric polynomials with
real coefficients that are real on the circle are the polynomials in `cos θ = Re z`, so the
squared moduli `‖q z‖ ^ 2` of the real polynomials `q` of degree at most `n` are the polynomials of
degree at most `n` in `Re z` that are nonnegative on `[-1, 1]`.

## Main statements

* `TauCeti.existsUnique_polynomial_fejerRiesz`: the Fejér–Riesz theorem, with uniqueness of the
  outer factor `q`.
* `TauCeti.existsUnique_real_polynomial_fejerRiesz`: for real coefficients the outer factor is a
  real polynomial.
* `TauCeti.exists_norm_aeval_sq_eq_eval_re`: a real polynomial `S` that is nonnegative on `[-1, 1]`
  is `S (Re z) = ‖q z‖ ^ 2` on the circle for a real polynomial `q` of degree at most that of `S`.
* `TauCeti.exists_eval_re_eq_norm_aeval_sq`: conversely, `‖q z‖ ^ 2` is a polynomial in `Re z` on
  the circle, of degree at most that of `q`.

## Implementation notes

We work with the polynomial `P = ∑ k, a k X ^ (k + n)`, so that `p z = conj z ^ n * P z` on the
circle. Since `p` is real there, `P` has degree at most `2 n` and equals its conjugate reflection
`X ^ (2 n) * conj P (1 / X)`, so its nonzero roots come in pairs `ζ`, `(conj ζ)⁻¹`. A root on the
circle has multiplicity at least two, since `p` has a minimum there. Existence goes by induction
on `n`, and only nonnegativity is carried through the induction: the degree bound follows from
it at each step. If the constant coefficient of `P` is `0`, divide out `X`. Otherwise write
`P = (X - C η) * ((X - C (conj η)⁻¹) * R)` for a root `η` with `1 ≤ ‖η‖`. On the circle `p` is
`‖z - η‖ ^ 2` times the twisted values of `C (-(conj η)⁻¹) * R` at index `n - 1`, which are
therefore nonnegative for `z ≠ η` and, by continuity, at `η`. Multiply the outer factor of that
polynomial by `X - C η`.
For uniqueness, `‖q‖ ^ 2` on the circle determines the product of `q` and its conjugate
reflection, and this product determines an outer factor `q` with real positive `q.coeff 0`
(`Polynomial.eq_of_mul_reflect_map_conj_eq`).

## References

* Michael A. Dritschel and James Rovnyak, *The operator Fejér–Riesz theorem*, arXiv:0903.3639,
  version 1 (March 2009), published in *A Glimpse at Hilbert Space Operators*, Birkhäuser, 2010:
  §1, p. 2 (the classical Fejér–Riesz theorem); Theorem 2.1, p. 4, and the remark on uniqueness
  after its proof, p. 7.
-/

public section

open Polynomial ComplexConjugate Filter Topology Set
open scoped ComplexOrder

namespace TauCeti

namespace FejerRiesz

/-- Nonnegative twisted values `conj z ^ n * P z` are real. -/
private lemma im_eq_zero_of_nonneg {n : ℕ} {P : ℂ[X]}
    (hnn : ∀ z : Circle, 0 ≤ conj (z : ℂ) ^ n * P.eval (z : ℂ)) (z : Circle) :
    (conj (z : ℂ) ^ n * P.eval (z : ℂ)).im = 0 :=
  (Complex.nonneg_iff.1 (hnn z)).2.symm

/-- Nonnegativity of `conj z ^ n * P z` on the circle minus one point extends to the whole
circle, by continuity. -/
private lemma nonneg_of_forall_ne {n : ℕ} {P : ℂ[X]} (η : ℂ)
    (h : ∀ z : Circle, (z : ℂ) ≠ η → 0 ≤ conj (z : ℂ) ^ n * P.eval (z : ℂ)) (z : Circle) :
    0 ≤ conj (z : ℂ) ^ n * P.eval (z : ℂ) := by
  by_cases hz : (z : ℂ) = η
  swap
  · exact h z hz
  -- the inequality holds on the dense set `{z}ᶜ`, so on its closure
  have hg : Continuous fun w : Circle ↦ conj (w : ℂ) ^ n * P.eval (w : ℂ) := by fun_prop
  exact le_on_closure (f := fun _ ↦ 0) (s := {z}ᶜ)
    (fun w hw ↦ h w fun h' ↦ mem_compl_singleton_iff.1 hw (Circle.coe_injective (h'.trans hz.symm)))
    continuousOn_const hg.continuousOn (dense_compl_singleton z z)

/-- On the circle, the twisted value of `(X - C η) * ((X - C (conj η)⁻¹) * R)` at index `n + 1` is
`‖z - η‖ ^ 2` times the twisted value of `C (-(conj η)⁻¹) * R` at index `n`. -/
private lemma conj_pow_mul_eval_eq {n : ℕ} {η : ℂ} (hη : η ≠ 0) (R : ℂ[X]) (z : Circle) :
    conj (z : ℂ) ^ (n + 1) * ((X - C η) * ((X - C (conj η)⁻¹) * R)).eval (z : ℂ) =
      ((‖(z : ℂ) - η‖ ^ 2 : ℝ) : ℂ) * (conj (z : ℂ) ^ n * (C (-(conj η)⁻¹) * R).eval (z : ℂ)) := by
  rw [← mul_assoc, eval_mul, eval_X_sub_C_mul_X_sub_C_inv_conj_circle hη]
  simp only [eval_mul, eval_C]
  linear_combination (-(conj η)⁻¹ * ((‖(z : ℂ) - η‖ ^ 2 : ℝ) : ℂ) * R.eval (z : ℂ) *
    conj (z : ℂ) ^ n) * Circle.conj_coe_mul_self z

/-- `P` has an outer factor of degree at most `n`: a polynomial `q` of degree at most `n` with no
zero in the open unit disc and `conj z ^ n * P z = ‖q z‖ ^ 2` on the circle. -/
private def HasOuterFactor (n : ℕ) (P : ℂ[X]) : Prop :=
  ∃ q : ℂ[X], q.natDegree ≤ n ∧ (∀ w : ℂ, ‖w‖ < 1 → q.eval w ≠ 0) ∧
    ∀ z : Circle, conj (z : ℂ) ^ n * P.eval (z : ℂ) = ((‖q.eval (z : ℂ)‖ ^ 2 : ℝ) : ℂ)

/-- The case `n = 0`: a positive constant is the square of the norm of its square root. -/
private lemma hasOuterFactor_zero {P : ℂ[X]} (hP0 : P ≠ 0)
    (hnn : ∀ z : Circle, 0 ≤ conj (z : ℂ) ^ 0 * P.eval (z : ℂ)) : HasOuterFactor 0 P := by
  have hP : P.natDegree ≤ 0 :=
    natDegree_le_two_mul_of_forall_im_eq_zero (im_eq_zero_of_nonneg hnn)
  rw [eq_C_of_natDegree_le_zero hP] at hP0 hnn ⊢
  set c := P.coeff 0
  have hc : 0 ≤ c := by simpa using hnn 1
  have hc0 : c ≠ 0 := fun h ↦ hP0 (by rw [h, C_0])
  have hcre : c = (c.re : ℂ) := Complex.eq_re_of_ofReal_le (r := 0) (by rwa [Complex.ofReal_zero])
  have hpos : 0 < c.re := lt_of_le_of_ne (Complex.nonneg_iff.1 hc).1
    (fun h ↦ hc0 (by rw [hcre, ← h, Complex.ofReal_zero]))
  refine ⟨C (Real.sqrt c.re : ℂ), by simp, fun w _ ↦ ?_, fun z ↦ ?_⟩
  · rw [eval_C]; exact_mod_cast (Real.sqrt_pos.2 hpos).ne'
  · rw [eval_C, eval_C, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt hpos.le, pow_zero, one_mul, ← hcre]

/-- Assume that each nonzero `P` with `conj z ^ n * P z ≥ 0` on the circle has an outer factor of
degree at most `n`. Then a nonzero `P` with `conj z ^ (n + 1) * P z ≥ 0` on the circle and
`P.coeff 0 = 0` has one of degree at most `n + 1`. -/
private lemma hasOuterFactor_of_coeff_zero {n : ℕ}
    (ih : ∀ P : ℂ[X], P ≠ 0 → (∀ z : Circle, 0 ≤ conj (z : ℂ) ^ n * P.eval (z : ℂ)) →
      HasOuterFactor n P)
    {P : ℂ[X]} (hP0 : P ≠ 0) (hnn : ∀ z : Circle, 0 ≤ conj (z : ℂ) ^ (n + 1) * P.eval (z : ℂ))
    (h0 : P.coeff 0 = 0) : HasOuterFactor (n + 1) P := by
  obtain ⟨P₁, rfl⟩ := X_dvd_iff.2 h0
  have heq : ∀ z : Circle,
      conj (z : ℂ) ^ (n + 1) * (X * P₁).eval (z : ℂ) = conj (z : ℂ) ^ n * P₁.eval (z : ℂ) := by
    intro z
    simp only [eval_mul, eval_X]
    linear_combination (conj (z : ℂ) ^ n * P₁.eval (z : ℂ)) * Circle.conj_coe_mul_self z
  obtain ⟨q, hq1, hq2, hq3⟩ :=
    ih P₁ (right_ne_zero_of_mul hP0) (fun z ↦ by rw [← heq]; exact hnn z)
  exact ⟨q, hq1.trans n.le_succ, hq2, fun z ↦ by rw [heq, hq3]⟩

/-- A polynomial `P` with `conj z ^ (n + 1) * P z ≥ 0` on the circle and nonzero constant
coefficient has a root `η` with `1 ≤ ‖η‖` such that `P = (X - C η) * ((X - C (conj η)⁻¹) * R)`
for a polynomial `R`. -/
private lemma exists_eq_mul_root_pair {n : ℕ} {P : ℂ[X]}
    (hnn : ∀ z : Circle, 0 ≤ conj (z : ℂ) ^ (n + 1) * P.eval (z : ℂ)) (h0 : P.coeff 0 ≠ 0) :
    ∃ (η : ℂ) (R : ℂ[X]), 1 ≤ ‖η‖ ∧ P = (X - C η) * ((X - C (conj η)⁻¹) * R) := by
  have hP := natDegree_le_two_mul_of_forall_im_eq_zero (im_eq_zero_of_nonneg hnn)
  have hrefl := reflect_map_conj_eq_of_forall_im_eq_zero (im_eq_zero_of_nonneg hnn)
  have htop : P.coeff (2 * (n + 1)) ≠ 0 := by
    rw [← Nat.sub_zero (2 * (n + 1)),
      coeff_sub_eq_conj_coeff_of_reflect_map_conj_eq hrefl (Nat.zero_le _)]
    exact (_root_.map_ne_zero _).2 h0
  have hdeg : P.degree ≠ 0 := by
    have h := natDegree_eq_of_le_of_coeff_ne_zero hP htop
    exact (natDegree_pos_iff_degree_pos.1 (by omega)).ne'
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root P hdeg
  have hζ0 : ζ ≠ 0 := by rintro rfl; exact h0 (by rw [coeff_zero_eq_eval_zero]; exact hζ)
  -- a root of norm at least `1`
  obtain ⟨η, hη1, hη⟩ : ∃ η : ℂ, 1 ≤ ‖η‖ ∧ P.IsRoot η := by
    by_cases h1 : 1 ≤ ‖ζ‖
    · exact ⟨ζ, h1, hζ⟩
    · refine ⟨(conj ζ)⁻¹, ?_, isRoot_inv_conj_of_reflect_map_conj_eq hP hrefl hζ⟩
      rw [norm_inv, Complex.norm_conj]
      exact one_le_inv₀ (norm_pos_iff.2 hζ0) |>.2 (not_le.1 h1).le
  suffices h' : (P /ₘ (X - C η)).IsRoot (conj η)⁻¹ from ⟨η, _, hη1, by
    rw [mul_divByMonic_eq_iff_isRoot.2 h', mul_divByMonic_eq_iff_isRoot.2 hη]⟩
  rcases hη1.lt_or_eq with hlt | heq
  · -- `η` and `(conj η)⁻¹` are distinct roots
    have h' := isRoot_inv_conj_of_reflect_map_conj_eq hP hrefl hη
    have hne : (conj η)⁻¹ - η ≠ 0 := by
      refine sub_ne_zero.2 fun h ↦ ?_
      have : ‖(conj η)⁻¹‖ = ‖η‖ := by rw [h]
      rw [norm_inv, Complex.norm_conj] at this
      have := inv_lt_one_of_one_lt₀ hlt
      linarith
    rw [← mul_divByMonic_eq_iff_isRoot.2 hη] at h'
    simp only [IsRoot.def, eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero] at h'
    exact h'.resolve_left hne
  · -- a root on the circle has multiplicity at least two
    -- `ζ'` is `η` as a point of the circle, so `(ζ' : ℂ)` is `η` by definition
    let ζ' : Circle := ⟨η, mem_sphere_zero_iff_norm.2 heq.symm⟩
    rw [Complex.inv_conj_eq_self_of_norm_eq_one heq.symm, IsRoot.def,
      eval_divByMonic_X_sub_C_self]
    exact eval_derivative_eq_zero_of_nonneg (ζ := ζ') hnn hη

/-- Assume that each nonzero `P` with `conj z ^ n * P z ≥ 0` on the circle has an outer factor of
degree at most `n`. Then a nonzero `P = (X - C η) * ((X - C (conj η)⁻¹) * R)` with `1 ≤ ‖η‖`
and `conj z ^ (n + 1) * P z ≥ 0` on the circle has one of degree at most `n + 1`. -/
private lemma hasOuterFactor_of_eq_mul {n : ℕ}
    (ih : ∀ P : ℂ[X], P ≠ 0 → (∀ z : Circle, 0 ≤ conj (z : ℂ) ^ n * P.eval (z : ℂ)) →
      HasOuterFactor n P)
    {P R : ℂ[X]} {η : ℂ} (hη : 1 ≤ ‖η‖) (hPR : P = (X - C η) * ((X - C (conj η)⁻¹) * R))
    (hP0 : P ≠ 0) (hnn : ∀ z : Circle, 0 ≤ conj (z : ℂ) ^ (n + 1) * P.eval (z : ℂ)) :
    HasOuterFactor (n + 1) P := by
  have hη0 : η ≠ 0 := norm_pos_iff.1 (by linarith)
  have hR0 : R ≠ 0 := by rintro rfl; exact hP0 (by rw [hPR, mul_zero, mul_zero])
  have hc : -(conj η)⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero ((_root_.map_ne_zero _).2 hη0))
  have hnn₁ : ∀ z : Circle, 0 ≤ conj (z : ℂ) ^ n * (C (-(conj η)⁻¹) * R).eval (z : ℂ) := by
    refine nonneg_of_forall_ne η fun z hz ↦ ?_
    have h := hnn z
    rw [hPR, conj_pow_mul_eval_eq hη0] at h
    have hpos : 0 < ‖(z : ℂ) - η‖ ^ 2 := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hz)) 2
    have hinv : (0 : ℂ) ≤ ((‖(z : ℂ) - η‖ ^ 2)⁻¹ : ℝ) := by exact_mod_cast (inv_pos.2 hpos).le
    have h' := mul_nonneg hinv h
    rwa [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one,
      one_mul] at h'
  obtain ⟨q, hq1, hq2, hq3⟩ := ih _ (mul_ne_zero (C_ne_zero.2 hc) hR0) hnn₁
  refine ⟨q * (X - C η), ?_, fun w hw ↦ ?_, fun z ↦ ?_⟩
  · exact (natDegree_mul_le).trans (add_le_add hq1 (natDegree_X_sub_C η).le)
  · simp only [eval_mul, eval_sub, eval_X, eval_C]
    refine mul_ne_zero (hq2 w hw) (sub_ne_zero.2 fun h ↦ ?_)
    rw [h] at hw
    linarith
  · rw [hPR, conj_pow_mul_eval_eq hη0, hq3]
    simp only [eval_mul, eval_sub, eval_X, eval_C, norm_mul]
    push_cast
    ring

/-- A nonzero polynomial `P` with `conj z ^ n * P z ≥ 0` on the circle has an outer factor of
degree at most `n`. -/
private lemma hasOuterFactor : ∀ (n : ℕ) (P : ℂ[X]), P ≠ 0 →
    (∀ z : Circle, 0 ≤ conj (z : ℂ) ^ n * P.eval (z : ℂ)) → HasOuterFactor n P
  | 0, _, hP0, hnn => hasOuterFactor_zero hP0 hnn
  | n + 1, P, hP0, hnn => by
    by_cases h0 : P.coeff 0 = 0
    · exact hasOuterFactor_of_coeff_zero (hasOuterFactor n) hP0 hnn h0
    · obtain ⟨η, R, hη, hPR⟩ := exists_eq_mul_root_pair hnn h0
      exact hasOuterFactor_of_eq_mul (hasOuterFactor n) hη hPR hP0 hnn

/-- The polynomial `∑ k, a k X ^ (k + n)` attached to a trigonometric polynomial. -/
private noncomputable def toPolynomial (n : ℕ) (a : ℤ → ℂ) : ℂ[X] :=
  ofFn (2 * n + 1) fun i ↦ a ((i : ℕ) - n)

/-- On the circle, the trigonometric polynomial is `conj z ^ n` times its attached polynomial. -/
private lemma conj_pow_mul_eval_toPolynomial (n : ℕ) (a : ℤ → ℂ) (z : Circle) :
    conj (z : ℂ) ^ n * (toPolynomial n a).eval (z : ℂ) =
      ∑ k ∈ Finset.Icc (-(n : ℤ)) n, a k * (z : ℂ) ^ k := by
  rw [toPolynomial, eval_ofFn, Finset.mul_sum, Finset.sum_Icc_neg_eq_sum_fin]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := Complex.zpow_mul_conj_zpow_of_mem_sphere
    (mem_sphere_zero_iff_norm.2 (Circle.norm_coe z)) ((i : ℕ) : ℤ) n
  rw [zpow_natCast, zpow_natCast, map_pow] at h
  rw [← h]
  ring

end FejerRiesz

open FejerRiesz

/-- **The Fejér–Riesz theorem**, existence. A trigonometric polynomial
`∑_{|k| ≤ n} a k z ^ k` that is nonnegative on the circle and not identically zero there is
`‖q z‖ ^ 2` on the circle for a polynomial `q` of degree at most `n` with no zero in the open
unit disc and a positive constant coefficient. -/
private theorem exists_polynomial_fejerRiesz (n : ℕ) (a : ℤ → ℂ)
    (hnonneg : ∀ z : Circle, 0 ≤ ∑ k ∈ Finset.Icc (-(n : ℤ)) n, a k * (z : ℂ) ^ k)
    (hne : ∃ z : Circle, ∑ k ∈ Finset.Icc (-(n : ℤ)) n, a k * (z : ℂ) ^ k ≠ 0) :
    ∃ q : ℂ[X], q.natDegree ≤ n ∧ (∀ w : ℂ, ‖w‖ < 1 → q.eval w ≠ 0) ∧ 0 < q.coeff 0 ∧
      ∀ z : Circle,
        ∑ k ∈ Finset.Icc (-(n : ℤ)) n, a k * (z : ℂ) ^ k = ((‖q.eval (z : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
  have hP0 : toPolynomial n a ≠ 0 := by
    obtain ⟨z, hz⟩ := hne
    intro h
    rw [← conj_pow_mul_eval_toPolynomial, h, eval_zero, mul_zero] at hz
    exact hz rfl
  obtain ⟨q₀, hq1, hq2, hq3⟩ :=
    hasOuterFactor n _ hP0 (fun z ↦ by rw [conj_pow_mul_eval_toPolynomial]; exact hnonneg z)
  have hc : q₀.coeff 0 ≠ 0 := by rw [coeff_zero_eq_eval_zero]; exact hq2 0 (by simp)
  obtain ⟨u, hu⟩ : ∃ u : Circle, (u : ℂ) * q₀.coeff 0 = ‖q₀.coeff 0‖ :=
    ⟨_, Circle.exp_neg_arg_mul_self _⟩
  refine ⟨C (u : ℂ) * q₀, (natDegree_C_mul_le _ _).trans hq1, fun w hw ↦ ?_, ?_, fun z ↦ ?_⟩
  · simp only [eval_mul, eval_C]
    exact mul_ne_zero (Circle.coe_ne_zero u) (hq2 w hw)
  · rw [coeff_C_mul, hu]
    exact_mod_cast norm_pos_iff.2 hc
  · rw [← conj_pow_mul_eval_toPolynomial, hq3]
    simp only [eval_mul, eval_C, norm_mul, Circle.norm_coe, one_mul]

/-- **The Fejér–Riesz theorem.** A trigonometric polynomial `∑_{|k| ≤ n} a k z ^ k` that is
nonnegative on the circle and not identically zero there is `‖q z‖ ^ 2` on the circle for exactly
one polynomial `q` of degree at most `n` with no zero in the open unit disc and `q.coeff 0` real
and positive. Nonnegativity and positivity in `ℂ` are those of the `ComplexOrder` scope: `0 ≤ c`
means that `c` is real and nonnegative, `0 < c` that it is real and positive. -/
theorem existsUnique_polynomial_fejerRiesz (n : ℕ) (a : ℤ → ℂ)
    (hnonneg : ∀ z : Circle, 0 ≤ ∑ k ∈ Finset.Icc (-(n : ℤ)) n, a k * (z : ℂ) ^ k)
    (hne : ∃ z : Circle, ∑ k ∈ Finset.Icc (-(n : ℤ)) n, a k * (z : ℂ) ^ k ≠ 0) :
    ∃! q : ℂ[X], q.natDegree ≤ n ∧ (∀ w : ℂ, ‖w‖ < 1 → q.eval w ≠ 0) ∧ 0 < q.coeff 0 ∧
      ∀ z : Circle,
        ∑ k ∈ Finset.Icc (-(n : ℤ)) n, a k * (z : ℂ) ^ k = ((‖q.eval (z : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨q, hq⟩ := exists_polynomial_fejerRiesz n a hnonneg hne
  refine ⟨q, hq, fun q' hq' ↦ ?_⟩
  obtain ⟨hq1, hq2, hq3, hq4⟩ := hq
  obtain ⟨hq'1, hq'2, hq'3, hq'4⟩ := hq'
  refine eq_of_mul_reflect_map_conj_eq hq'1 hq1 hq'2 hq2 ?_ ?_
  · rw [Complex.eq_coe_norm_of_nonneg hq3.le, Complex.conj_ofReal]
    exact mul_pos hq'3 (by exact_mod_cast norm_pos_iff.2 hq3.ne')
  · refine funext_on_circle fun z ↦ ?_
    rw [eval_mul_reflect_map_conj_circle hq'1, eval_mul_reflect_map_conj_circle hq1, ← hq'4, ← hq4]

/-- **The Fejér–Riesz theorem for real coefficients.** A trigonometric polynomial
`∑_{|k| ≤ n} a k z ^ k` with real coefficients that is nonnegative on the circle and not
identically zero there is `‖q z‖ ^ 2` on the circle for exactly one real polynomial `q` of degree
at most `n` with no complex zero in the open unit disc and `0 < q.coeff 0`. -/
theorem existsUnique_real_polynomial_fejerRiesz (n : ℕ) (a : ℤ → ℝ)
    (hnonneg : ∀ z : Circle, 0 ≤ ∑ k ∈ Finset.Icc (-(n : ℤ)) n, (a k : ℂ) * (z : ℂ) ^ k)
    (hne : ∃ z : Circle, ∑ k ∈ Finset.Icc (-(n : ℤ)) n, (a k : ℂ) * (z : ℂ) ^ k ≠ 0) :
    ∃! q : ℝ[X], q.natDegree ≤ n ∧ (∀ w : ℂ, ‖w‖ < 1 → aeval w q ≠ 0) ∧ 0 < q.coeff 0 ∧
      ∀ z : Circle, ∑ k ∈ Finset.Icc (-(n : ℤ)) n, (a k : ℂ) * (z : ℂ) ^ k =
        ((‖aeval (z : ℂ) q‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨q, ⟨hq1, hq2, hq3, hq4⟩, huniq⟩ :=
    existsUnique_polynomial_fejerRiesz n (fun k ↦ (a k : ℂ)) hnonneg hne
  have hev (w : ℂ) : (q.map (starRingEnd ℂ)).eval w = conj (q.eval (conj w)) := by
    rw [eval_map, ← eval₂_at_apply, Complex.conj_conj]
  -- the conjugate of `q` has the defining properties of `q`
  have hreal : q.map (starRingEnd ℂ) = q := by
    refine huniq _ ⟨natDegree_map_le.trans hq1, fun w hw ↦ ?_, ?_, fun z ↦ ?_⟩
    · rw [hev]
      exact (_root_.map_ne_zero _).2 (hq2 _ (by rwa [Complex.norm_conj]))
    · rwa [coeff_map, Complex.conj_eq_iff_im.2 (Complex.pos_iff.1 hq3).2.symm]
    · rw [hev, Complex.norm_conj, ← Circle.coe_inv_eq_conj, ← hq4,
        ← Complex.conj_eq_iff_im.2 (Complex.nonneg_iff.1 (hnonneg z)).2.symm]
      simp only [Circle.coe_inv_eq_conj, map_sum, map_mul, map_zpow₀, Complex.conj_ofReal]
  obtain ⟨r, rfl⟩ := exists_map_of_map_conj_eq hreal
  simp only [eval_map_algebraMap, natDegree_map, coeff_map, Complex.coe_algebraMap,
    Complex.zero_lt_real] at hq1 hq2 hq3 hq4 huniq
  exact ⟨r, ⟨hq1, hq2, hq3, hq4⟩, fun r' hr' ↦
    map_injective _ (algebraMap ℝ ℂ).injective <| huniq _ <| by simpa using hr'⟩

/-- A polynomial in `Re z` of degree at most `n` is a trigonometric polynomial of degree at most
`n` with real coefficients on the circle. -/
private lemma exists_sum_mul_zpow_eq_eval_re {n : ℕ} {S : ℝ[X]} (hS : S.natDegree ≤ n) :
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

/-- **The Fejér–Riesz theorem for polynomials in `cos θ`** (Riesz's lemma). A real polynomial `S`
that is nonnegative on `[-1, 1]` is `S (Re z) = ‖q z‖ ^ 2` on the circle for a real polynomial `q`
of degree at most that of `S`. -/
theorem exists_norm_aeval_sq_eq_eval_re {S : ℝ[X]} (hS : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ S.eval x) :
    ∃ q : ℝ[X], q.natDegree ≤ S.natDegree ∧
      ∀ z : Circle, ‖aeval (z : ℂ) q‖ ^ 2 = S.eval (z : ℂ).re := by
  rcases eq_or_ne S 0 with rfl | hS0
  · exact ⟨0, by simp⟩
  have hre (z : Circle) : (z : ℂ).re ∈ Icc (-1 : ℝ) 1 :=
    abs_le.1 ((Complex.abs_re_le_norm _).trans (Circle.norm_coe z).le)
  obtain ⟨a, ha⟩ := exists_sum_mul_zpow_eq_eval_re (le_refl S.natDegree)
  obtain ⟨q, ⟨hq, -, -, hqa⟩, -⟩ := existsUnique_real_polynomial_fejerRiesz S.natDegree a
    (fun z ↦ by rw [ha]; exact_mod_cast hS _ (hre z)) (by
      by_contra! h
      refine hS0 (eq_zero_of_infinite_isRoot S ((Icc_infinite (by norm_num : (-1 : ℝ) < 1)).mono
        fun x hx ↦ ?_))
      have := h (Circle.upperSemicircle ⟨x, hx⟩)
      rw [ha, Circle.re_upperSemicircle] at this
      exact_mod_cast this)
  exact ⟨q, hq, fun z ↦ by exact_mod_cast (hqa z).symm.trans (ha z)⟩

/-- On the circle, the squared modulus `‖q z‖ ^ 2` of a real polynomial `q` is a real polynomial
in `Re z` of degree at most that of `q`. -/
theorem exists_eval_re_eq_norm_aeval_sq (q : ℝ[X]) :
    ∃ S : ℝ[X], S.natDegree ≤ q.natDegree ∧
      ∀ z : Circle, S.eval (z : ℂ).re = ‖aeval (z : ℂ) q‖ ^ 2 := by
  -- the products `z ^ j * conj z ^ i` have real part `T (j - i) (Re z)`
  refine ⟨∑ i ∈ Finset.range (q.natDegree + 1), ∑ j ∈ Finset.range (q.natDegree + 1),
    C (q.coeff i * q.coeff j) * Chebyshev.T ℝ (j - i), ?_, fun z ↦ ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun i hi ↦ natDegree_sum_le_of_forall_le _ _
      fun j hj ↦ (natDegree_C_mul_le _ _).trans ?_
    rw [Chebyshev.natDegree_T]
    have := Finset.mem_range.1 hi
    have := Finset.mem_range.1 hj
    omega
  · have hT (i j : ℕ) : (conj (z : ℂ) ^ i * (z : ℂ) ^ j).re =
        (Chebyshev.T ℝ (j - i)).eval (z : ℂ).re := by
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
      rw [← Circle.coe_inv_eq_conj, ← Circle.exp_neg, ← Circle.coe_pow, ← Circle.coe_pow,
        ← Circle.coe_mul, ← Circle.exp_nsmul, ← Circle.exp_nsmul, ← Circle.exp_add,
        Circle.coe_exp, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re,
        Chebyshev.T_real_cos]
      congr 1
      push_cast
      ring
    have h : ((‖aeval (z : ℂ) q‖ ^ 2 : ℝ) : ℂ) = ∑ i ∈ Finset.range (q.natDegree + 1),
        ∑ j ∈ Finset.range (q.natDegree + 1),
          ((q.coeff i * q.coeff j : ℝ) : ℂ) * (conj (z : ℂ) ^ i * (z : ℂ) ^ j) := by
      rw [Complex.ofReal_pow, ← Complex.conj_mul', ← aeval_conj, aeval_eq_sum_range,
        aeval_eq_sum_range, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Complex.real_smul, Complex.ofReal_mul]
      ring
    rw [← Complex.ofReal_re (‖aeval (z : ℂ) q‖ ^ 2), h]
    simp only [Complex.re_sum, Complex.re_ofReal_mul, hT, eval_finsetSum, eval_mul, eval_C]

end TauCeti
