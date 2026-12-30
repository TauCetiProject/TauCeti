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
-- conjugate reflection and complex polynomials on the circle.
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

## Main statements

* `TauCeti.existsUnique_polynomial_fejerRiesz`: the Fejér–Riesz theorem, with uniqueness of the
  outer factor `q`.
* `TauCeti.exists_real_polynomial_fejerRiesz`: if moreover the trigonometric polynomial is
  invariant under `z ↦ z⁻¹`, then the outer factor `q` has real coefficients.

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

/-- **Real Fejér–Riesz factorization.** A nonnegative trigonometric polynomial, nonzero
somewhere on the circle and invariant under reflection, has a real outer factor of degree
at most `n` with positive constant coefficient and no roots in the open unit disc. -/
theorem exists_real_polynomial_fejerRiesz (n : ℕ) (a : ℤ → ℂ)
    (hnonneg : ∀ z : Circle, 0 ≤ ∑ k ∈ Finset.Icc (-(n : ℤ)) n, a k * (z : ℂ) ^ k)
    (hne : ∃ z : Circle, ∑ k ∈ Finset.Icc (-(n : ℤ)) n, a k * (z : ℂ) ^ k ≠ 0)
    (heven : ∀ z : Circle, ∑ k ∈ Finset.Icc (-(n : ℤ)) n, a k * (↑(z⁻¹) : ℂ) ^ k =
      ∑ k ∈ Finset.Icc (-(n : ℤ)) n, a k * (z : ℂ) ^ k) :
    ∃ r : ℝ[X], r.natDegree ≤ n ∧
      (∀ w : ℂ, ‖w‖ < 1 → (r.map (algebraMap ℝ ℂ)).eval w ≠ 0) ∧
      0 < r.coeff 0 ∧ ∀ z : Circle,
      ∑ k ∈ Finset.Icc (-(n : ℤ)) n, a k * (z : ℂ) ^ k =
        ((‖(r.map (algebraMap ℝ ℂ)).eval (z : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨q, ⟨hq1, hq2, hq3, hq4⟩, huniq⟩ := existsUnique_polynomial_fejerRiesz n a hnonneg hne
  have hev : ∀ w, (q.map (starRingEnd ℂ)).eval w = conj (q.eval (conj w)) := fun w ↦ by
    rw [eval_map, ← eval₂_at_apply, Complex.conj_conj]
  have hreal : q.map (starRingEnd ℂ) = q := by
    refine huniq _ ⟨natDegree_map_le.trans hq1, fun w hw ↦ ?_, ?_, fun z ↦ ?_⟩
    · rw [hev]
      exact (_root_.map_ne_zero _).2 (hq2 _ (by rwa [Complex.norm_conj]))
    · rw [coeff_map, Complex.conj_eq_iff_im.2 (Complex.pos_iff.1 hq3).2.symm]
      exact hq3
    · rw [hev, Complex.norm_conj, ← Circle.coe_inv_eq_conj, ← hq4, heven]
  obtain ⟨r, hr⟩ := exists_map_of_map_conj_eq hreal
  refine ⟨r, ?_, by rwa [hr], ?_, by rwa [hr]⟩
  · rw [← natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective r, hr]
    exact hq1
  · rw [← hr, coeff_map] at hq3
    simpa only [Complex.coe_algebraMap, Complex.zero_lt_real] using hq3

end TauCeti
