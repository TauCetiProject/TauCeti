/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.QuadraticDiscriminant
import TauCeti.Algebra.MvPolynomial.Equiv
import TauCeti.Algebra.Polynomial.Eval.Infinity
import TauCeti.Algebra.Polynomial.Homogenize.Basic
import TauCeti.Algebra.Polynomial.RealClosed.QuarticDecomposition
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NonzeroVectors
import TauCeti.RingTheory.MvPolynomial.LinearSubst

/-!
# Nonnegative ternary quartics with a nontrivial zero

Let `R` be an ordered real closed field. A ternary quartic form `f` over `R` that is nonnegative
on `R³` and vanishes at a nonzero point is a sum of three squares of quadratic forms
(Pfister–Scheiderer, Proposition 2.4, over `ℝ`).

After a linear change of variables the zero is `(1, 0, 0)`. Then `f` has degree at most two in
`x₀`: `f = p₂ x₀² + p₃ x₀ + p₄` with binary forms `p₂, p₃, p₄` in `x₁, x₂` of degrees `2, 3, 4`,
and nonnegativity of `f` gives `p₂ ≥ 0`, `p₄ ≥ 0` and `p₃² ≤ 4 p₂ p₄` pointwise. Setting `x₂ = 1`
turns these into polynomials in one variable, to which the quartic decomposition
`Polynomial.exists_quartic_decomposition` applies, and homogenizing its output gives
`f = ξ² + (h₁ + l₁ x₀)² + (h₂ + l₂ x₀)²` with binary forms `ξ, h₁, h₂` of degree two and
`l₁, l₂` of degree one.

## Main results

* `MvPolynomial.IsHomogeneous.exists_eq_sum_three_sq_of_eval_eq_zero`: a nonnegative ternary
  quartic form with a nontrivial zero is a sum of three squares of quadratic forms.

## References

* A. Pfister and C. Scheiderer, *An elementary proof of Hilbert's theorem on ternary quartics*,
  J. Algebra 371 (2012), 1–25 (arXiv:1009.3144v1), Proposition 2.4, p. 7. The paper attributes
  this case to an earlier article of Pfister.

The proof is adapted from B. Braams, `lean-POLY`, <https://github.com/bjbraams/lean-POLY>,
`POLY/Positivity/HilbertTernary.lean`.
-/

public section

open Polynomial (homogenize)
open scoped Matrix

namespace MvPolynomial

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A nonnegative ternary quartic form vanishing at `(1, 0, 0)` has degree at most two in the
variable `x₀`. -/
private theorem natDegree_finSuccEquiv_le_two {f : MvPolynomial (Fin 3) R}
    (hf : f.IsHomogeneous 4) (hnn : ∀ x, 0 ≤ eval x f) (h0 : eval (Pi.single 0 1) f = 0) :
    (finSuccEquiv R 2 f).natDegree ≤ 2 := by
  set F := finSuccEquiv R 2 f
  have hev (w : R) (s : Fin 2 → R) : eval (Fin.cons w s) f = (F.map (eval s)).eval w :=
    eval_eq_eval_mv_eval' s w f
  have hF4 : F.natDegree ≤ 4 := by
    rw [natDegree_finSuccEquiv]
    exact (degreeOf_le_totalDegree f 0).trans hf.totalDegree_le
  -- The coefficient of `x₀ ^ 4` is the value `f (1, 0, 0) = 0`.
  have hc4 : F.coeff 4 = 0 := by
    refine MvPolynomial.funext fun s ↦ ?_
    have hs : eval s (F.coeff 4) = eval 0 (F.coeff 4) := by
      simpa using ((hf.finSuccEquiv_coeff_isHomogeneous 4 0 rfl).eval_smul 0 s).symm
    have hQ0 : F.map (eval 0) = 0 := Polynomial.funext fun w ↦ by
      have hw : (Fin.cons w 0 : Fin 3 → R) = w • Pi.single 0 1 := by
        ext j; refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp
      rw [← hev, Polynomial.eval_zero, hw, hf.eval_smul, h0, mul_zero]
    rw [hs, map_zero, ← Polynomial.coeff_map, hQ0, Polynomial.coeff_zero]
  have hF3 : F.natDegree ≤ 3 := Polynomial.natDegree_le_pred hF4 hc4
  -- A nonnegative polynomial in `x₀` cannot have odd degree three.
  have hc3 : F.coeff 3 = 0 := by
    refine MvPolynomial.funext fun s ↦ ?_
    rw [map_zero, ← Polynomial.coeff_map]
    by_contra h3
    have hd : (F.map (eval s)).natDegree = 3 :=
      le_antisymm (Polynomial.natDegree_map_le.trans hF3) (Polynomial.le_natDegree_of_ne_zero h3)
    obtain ⟨a, b, -, hab⟩ := Polynomial.exists_lt_and_eval_mul_eval_neg_of_odd_natDegree
      (by rw [hd]; decide)
    rw [← hev, ← hev] at hab
    exact hab.not_ge (mul_nonneg (hnn _) (hnn _))
  exact Polynomial.natDegree_le_pred hF3 hc3

/-- A nonnegative ternary quartic form `f` vanishing at `(1, 0, 0)` is `p₄ + p₃ x₀ + p₂ x₀ ^ 2`,
where `pⱼ` is the coefficient of `x₀ ^ (4 - j)` in `f`, and `p₂, p₄ ≥ 0` and `p₃ ^ 2 ≤ 4 p₂ p₄`
pointwise. -/
private theorem finSuccEquiv_eq_and_forall_discrim_le {f : MvPolynomial (Fin 3) R}
    (hf : f.IsHomogeneous 4) (hnn : ∀ x, 0 ≤ eval x f) (h0 : eval (Pi.single 0 1) f = 0) :
    finSuccEquiv R 2 f = .C ((finSuccEquiv R 2 f).coeff 0) +
      .C ((finSuccEquiv R 2 f).coeff 1) * .X + .C ((finSuccEquiv R 2 f).coeff 2) * .X ^ 2 ∧
    ∀ s, 0 ≤ eval s ((finSuccEquiv R 2 f).coeff 2) ∧ 0 ≤ eval s ((finSuccEquiv R 2 f).coeff 0) ∧
      eval s ((finSuccEquiv R 2 f).coeff 1) ^ 2 ≤
        4 * eval s ((finSuccEquiv R 2 f).coeff 2) * eval s ((finSuccEquiv R 2 f).coeff 0) := by
  set F := finSuccEquiv R 2 f with hFdef
  have hF : F = .C (F.coeff 0) + .C (F.coeff 1) * .X + .C (F.coeff 2) * .X ^ 2 := by
    conv_lhs => rw [F.as_sum_range' 3 (Nat.lt_succ_of_le (natDegree_finSuccEquiv_le_two hf hnn h0))]
    simp [Finset.sum_range_succ, ← Polynomial.C_mul_X_pow_eq_monomial]
  refine ⟨hF, fun s ↦ ?_⟩
  -- The quadratic in `x₀` at the point `(x₁, x₂) = s` is nonnegative.
  set a := eval s (F.coeff 2)
  set b := eval s (F.coeff 1)
  set c := eval s (F.coeff 0)
  have h (w : R) : 0 ≤ a * (w * w) + b * w + c := by
    have := hnn (Fin.cons w s)
    rw [eval_eq_eval_mv_eval', ← hFdef, hF] at this
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X] at this
    linear_combination this
  have hd := discrim_le_zero h
  have h1 := h 1
  have hm := h (-1)
  have hc := h 0
  rw [discrim] at hd
  simp only [mul_one, mul_zero, add_zero, zero_add, mul_neg, neg_neg] at h1 hm hc
  refine ⟨?_, hc, by linarith⟩
  by_contra! ha
  nlinarith [sq_nonneg b, mul_neg_of_neg_of_pos ha (by linarith : 0 < c)]

variable [IsRealClosed R]

/-- For a nonnegative ternary quartic form `f` vanishing at `(1, 0, 0)`, the coefficients
`p₂, p₃, p₄` of `x₀ ^ 2, x₀, 1` in `f` are `p₂ = l₁ ^ 2 + l₂ ^ 2`, `p₃ = 2 (h₁ l₁ + h₂ l₂)` and
`p₄ = ξ ^ 2 + h₁ ^ 2 + h₂ ^ 2` for binary forms `l₁, l₂` of degree one and `h₁, h₂, ξ` of degree
two in `x₁, x₂`. -/
private theorem exists_binaryForm_decomposition {f : MvPolynomial (Fin 3) R}
    (hf : f.IsHomogeneous 4) (hnn : ∀ x, 0 ≤ eval x f) (h0 : eval (Pi.single 0 1) f = 0) :
    ∃ l₁ l₂ h₁ h₂ ξ : MvPolynomial (Fin 2) R, l₁.IsHomogeneous 1 ∧ l₂.IsHomogeneous 1 ∧
      h₁.IsHomogeneous 2 ∧ h₂.IsHomogeneous 2 ∧ ξ.IsHomogeneous 2 ∧
      (finSuccEquiv R 2 f).coeff 2 = l₁ ^ 2 + l₂ ^ 2 ∧
      (finSuccEquiv R 2 f).coeff 1 = C 2 * (h₁ * l₁ + h₂ * l₂) ∧
      (finSuccEquiv R 2 f).coeff 0 = ξ ^ 2 + h₁ ^ 2 + h₂ ^ 2 := by
  have hD := (finSuccEquiv_eq_and_forall_discrim_le hf hnn h0).2
  set p₂ := (finSuccEquiv R 2 f).coeff 2
  set p₃ := (finSuccEquiv R 2 f).coeff 1
  set p₄ := (finSuccEquiv R 2 f).coeff 0
  have hp₂ : p₂.IsHomogeneous 2 := hf.finSuccEquiv_coeff_isHomogeneous 2 2 rfl
  have hp₃ : p₃.IsHomogeneous 3 := hf.finSuccEquiv_coeff_isHomogeneous 1 3 rfl
  have hp₄ : p₄.IsHomogeneous 4 := hf.finSuccEquiv_coeff_isHomogeneous 0 4 rfl
  -- Dehomogenize at `x₂ = 1` and apply the quartic decomposition.
  set D : MvPolynomial (Fin 2) R → Polynomial R := fun p ↦ aeval ![Polynomial.X, 1] p
  have hDe (p : MvPolynomial (Fin 2) R) (t : R) : (D p).eval t = eval ![t, 1] p :=
    eval_aeval_X_one _ _
  obtain ⟨l₁, l₂, h₁, h₂, ξ, hl, h3, h4⟩ := Polynomial.exists_quartic_decomposition
    (p₂ := D p₂) (p₃ := D p₃) (p₄ := D p₄) hp₂.natDegree_aeval_X_one_le
    (fun t ↦ hDe p₂ t ▸ (hD _).1) (fun t ↦ hDe p₄ t ▸ (hD _).2.1)
    (fun t ↦ by simpa only [hDe] using (hD _).2.2)
  have hsq (a : Polynomial R) (t : R) : 0 ≤ (a ^ 2).eval t := by
    rw [Polynomial.eval_pow]; positivity
  have hsq₂ (a b : Polynomial R) (t : R) : 0 ≤ (a ^ 2 + b ^ 2).eval t := by
    rw [Polynomial.eval_add]; exact add_nonneg (hsq a t) (hsq b t)
  have hd₂ : (D p₂).natDegree ≤ 2 * 1 := hp₂.natDegree_aeval_X_one_le
  have hd₄ : (D p₄).natDegree ≤ 2 * 2 := hp₄.natDegree_aeval_X_one_le
  have dl₁ := Polynomial.natDegree_le_of_natDegree_sq_add_le (hsq l₂) (by rwa [hl])
  have dl₂ := Polynomial.natDegree_le_of_natDegree_sq_add_le (hsq l₁)
    (by rwa [show l₂ ^ 2 + l₁ ^ 2 = D p₂ by rw [← hl]; ring])
  have dξ := Polynomial.natDegree_le_of_natDegree_sq_add_le (hsq₂ h₁ h₂)
    (by rwa [show ξ ^ 2 + (h₁ ^ 2 + h₂ ^ 2) = D p₄ by rw [← h4]; ring])
  have dh₁ := Polynomial.natDegree_le_of_natDegree_sq_add_le (hsq₂ ξ h₂)
    (by rwa [show h₁ ^ 2 + (ξ ^ 2 + h₂ ^ 2) = D p₄ by rw [← h4]; ring])
  have dh₂ := Polynomial.natDegree_le_of_natDegree_sq_add_le (hsq₂ ξ h₁)
    (by rwa [show h₂ ^ 2 + (ξ ^ 2 + h₁ ^ 2) = D p₄ by rw [← h4]; ring])
  -- Homogenize the pieces; a form is the homogenization of its dehomogenization.
  have hL₁ := Polynomial.isHomogeneous_homogenize (n := 1) l₁
  have hL₂ := Polynomial.isHomogeneous_homogenize (n := 1) l₂
  have hH₁ := Polynomial.isHomogeneous_homogenize (n := 2) h₁
  have hH₂ := Polynomial.isHomogeneous_homogenize (n := 2) h₂
  have hΞ := Polynomial.isHomogeneous_homogenize (n := 2) ξ
  refine ⟨_, _, _, _, _, hL₁, hL₂, hH₁, hH₂, hΞ, ?_, ?_, ?_⟩
  · exact (Polynomial.homogenize_eq_of_isHomogeneous hp₂ rfl).symm.trans
      (Polynomial.homogenize_eq_of_isHomogeneous ((hL₁.pow 2).add (hL₂.pow 2))
        (by simp [dl₁, dl₂, hl, D]))
  · exact (Polynomial.homogenize_eq_of_isHomogeneous hp₃ rfl).symm.trans
      (Polynomial.homogenize_eq_of_isHomogeneous (((hH₁.mul hL₁).add (hH₂.mul hL₂)).C_mul 2)
        (by simp [dl₁, dl₂, dh₁, dh₂, map_ofNat, h3, D]))
  · exact (Polynomial.homogenize_eq_of_isHomogeneous hp₄ rfl).symm.trans
      (Polynomial.homogenize_eq_of_isHomogeneous (((hΞ.pow 2).add (hH₁.pow 2)).add (hH₂.pow 2))
        (by simp [dξ, dh₁, dh₂, h4, D]))

/-- A nonnegative ternary quartic form vanishing at `(1, 0, 0)` is a sum of three squares of
quadratic forms. -/
private theorem exists_eq_sum_three_sq_of_eval_single_eq_zero {f : MvPolynomial (Fin 3) R}
    (hf : f.IsHomogeneous 4) (hnn : ∀ x, 0 ≤ eval x f) (h0 : eval (Pi.single 0 1) f = 0) :
    ∃ q : Fin 3 → MvPolynomial (Fin 3) R, (∀ i, (q i).IsHomogeneous 2) ∧ f = ∑ i, q i ^ 2 := by
  obtain ⟨l₁, l₂, h₁, h₂, ξ, hl₁, hl₂, hh₁, hh₂, hξ, e₂, e₃, e₄⟩ :=
    exists_binaryForm_decomposition hf hnn h0
  -- The forms `ξ`, `h₁ + l₁ x₀` and `h₂ + l₂ x₀` in `x₀, x₁, x₂`.
  have hren (g : MvPolynomial (Fin 2) R) : finSuccEquiv R 2 (rename Fin.succ g) = .C g := by
    simpa only [finSuccEquiv'_zero, Fin.succAbove_zero] using finSuccEquiv'_rename_succAbove 0 g
  refine ⟨![rename Fin.succ ξ, rename Fin.succ h₁ + X 0 * rename Fin.succ l₁,
    rename Fin.succ h₂ + X 0 * rename Fin.succ l₂], fun i ↦ ?_, (finSuccEquiv R 2).injective ?_⟩
  · fin_cases i
    · exact hξ.rename_isHomogeneous
    · exact hh₁.rename_isHomogeneous.add ((isHomogeneous_X R 0).mul hl₁.rename_isHomogeneous)
    · exact hh₂.rename_isHomogeneous.add ((isHomogeneous_X R 0).mul hl₂.rename_isHomogeneous)
  · simp only [map_pow, map_add, map_mul, hren, finSuccEquiv_X_zero, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    rw [(finSuccEquiv_eq_and_forall_discrim_le hf hnn h0).1, e₂, e₃, e₄]
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring

/-- **Nonnegative ternary quartics with a nontrivial zero.** Over an ordered real closed field `R`,
a ternary quartic form that is nonnegative on `R³` and vanishes at a nonzero point is a sum of
three squares of quadratic forms (Pfister–Scheiderer, Proposition 2.4, over `ℝ`). -/
theorem IsHomogeneous.exists_eq_sum_three_sq_of_eval_eq_zero {f : MvPolynomial (Fin 3) R}
    (hf : f.IsHomogeneous 4) (hnn : ∀ x : Fin 3 → R, 0 ≤ eval x f) {v : Fin 3 → R} (hv : v ≠ 0)
    (h0 : eval v f = 0) :
    ∃ q : Fin 3 → MvPolynomial (Fin 3) R, (∀ i, (q i).IsHomogeneous 2) ∧ f = ∑ i, q i ^ 2 := by
  -- Move the zero to `(1, 0, 0)` by an invertible linear change of variables.
  obtain ⟨g, hg⟩ := TauCeti.exists_smul_eq_of_ne_zero
    (Pi.single_ne_zero_iff.2 one_ne_zero : Pi.single (0 : Fin 3) (1 : R) ≠ 0) hv
  have hgv : (g : Matrix (Fin 3) (Fin 3) R) *ᵥ Pi.single 0 1 = v := by
    rwa [Units.smul_def, Matrix.smul_eq_mulVec] at hg
  obtain ⟨q, hq, hfq⟩ := exists_eq_sum_three_sq_of_eval_single_eq_zero (hf.linearSubst g)
    (fun x ↦ (eval_linearSubst _ x f).symm ▸ hnn _) (by rw [eval_linearSubst, hgv, h0])
  refine ⟨fun i ↦ MvPolynomial.linearSubst (g⁻¹ : GL (Fin 3) R) (q i),
    fun i ↦ (hq i).linearSubst _, ?_⟩
  calc f = MvPolynomial.linearSubst (g⁻¹ : GL (Fin 3) R) (MvPolynomial.linearSubst g f) := by
        rw [← linearSubst_mul_apply, Units.mul_inv, linearSubst_one, AlgHom.id_apply]
    _ = _ := by simp only [hfq, map_sum, map_pow]

end MvPolynomial
