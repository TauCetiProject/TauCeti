/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.SmallDegreeVieta
import TauCeti.Algebra.MvPolynomial.Nonnegative
import TauCeti.Algebra.Polynomial.Degree.Operations
import TauCeti.Algebra.MvPolynomial.Equiv
import TauCeti.Algebra.Polynomial.Eval.Infinity
import TauCeti.Algebra.Polynomial.Homogenize.Basic
import TauCeti.Algebra.Polynomial.RealClosed.QuarticDecomposition
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NonzeroVectors
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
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

* `MvPolynomial.IsHomogeneous.exists_binaryForm_decomposition`: factor the three binary forms
  satisfying the pointwise inequalities above.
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

open scoped Matrix

namespace MvPolynomial

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A nonnegative ternary quartic form vanishing at `(1, 0, 0)` has degree at most two in the
variable `x₀`. -/
private theorem natDegree_finSuccEquiv_le_two {f : MvPolynomial (Fin 3) R}
    (hf : f.IsHomogeneous 4) (hnn : ∀ x, 0 ≤ eval x f) (h0 : eval (Pi.single 0 1) f = 0) :
    (finSuccEquiv R 2 f).natDegree ≤ 2 := by
  set F := finSuccEquiv R 2 f
  have hF4 : F.natDegree ≤ 4 := by
    rw [natDegree_finSuccEquiv]
    exact (degreeOf_le_totalDegree f 0).trans hf.totalDegree_le
  -- The coefficient of `x₀ ^ 4` is the value `f (1, 0, 0) = 0`.
  have hc4 : F.coeff 4 = 0 := by
    rw [(hf.finSuccEquiv_coeff_isHomogeneous 4 0 rfl).eq_C_constantCoeff, constantCoeff_eq,
      finSuccEquiv_coeff_coeff, Finsupp.cons_zero_eq_single_zero, hf.coeff_single_eq_eval 0,
      h0, map_zero]
  have hF3 : F.natDegree ≤ 3 := Polynomial.natDegree_le_pred hF4 hc4
  have he : Even F.natDegree := by
    rw [natDegree_finSuccEquiv]
    exact even_degreeOf_of_forall_eval_nonneg hnn 0
  obtain ⟨k, hk⟩ := he
  omega

variable [IsRealClosed R]

/-- Binary forms of degrees two, three and four satisfying the pointwise inequalities for a
nonnegative quadratic admit a decomposition by two linear and three quadratic forms. -/
theorem IsHomogeneous.exists_binaryForm_decomposition {p₂ p₃ p₄ : MvPolynomial (Fin 2) R}
    (hp₂ : p₂.IsHomogeneous 2) (hp₃ : p₃.IsHomogeneous 3) (hp₄ : p₄.IsHomogeneous 4)
    (hD : ∀ s, 0 ≤ eval s p₂ ∧ 0 ≤ eval s p₄ ∧ eval s p₃ ^ 2 ≤ 4 * eval s p₂ * eval s p₄) :
    ∃ l₁ l₂ h₁ h₂ ξ : MvPolynomial (Fin 2) R, l₁.IsHomogeneous 1 ∧ l₂.IsHomogeneous 1 ∧
      h₁.IsHomogeneous 2 ∧ h₂.IsHomogeneous 2 ∧ ξ.IsHomogeneous 2 ∧
      p₂ = l₁ ^ 2 + l₂ ^ 2 ∧ p₃ = C 2 * (h₁ * l₁ + h₂ * l₂) ∧
      p₄ = ξ ^ 2 + h₁ ^ 2 + h₂ ^ 2 := by
  -- Dehomogenize at `x₂ = 1` and apply the quartic decomposition.
  set D : MvPolynomial (Fin 2) R → Polynomial R := fun p ↦ MvPolynomial.aeval ![Polynomial.X, 1] p
  have hDe (p : MvPolynomial (Fin 2) R) (t : R) : (D p).eval t = eval ![t, 1] p :=
    eval_aeval_X_one _ _
  obtain ⟨l₁, l₂, h₁, h₂, ξ, hl, h3, h4⟩ := Polynomial.exists_quartic_decomposition
    (p₂ := D p₂) (p₃ := D p₃) (p₄ := D p₄) hp₂.natDegree_aeval_X_one_le
    (fun t ↦ hDe p₂ t ▸ (hD _).1) (fun t ↦ hDe p₄ t ▸ (hD _).2.1)
    (fun t ↦ by simpa only [hDe] using (hD _).2.2)
  -- Read off both pairs of degrees at once. The last square cannot cancel the first two.
  have hd₂ : (D p₂).natDegree ≤ 2 := hp₂.natDegree_aeval_X_one_le
  have hd₄ : (D p₄).natDegree ≤ 4 := hp₄.natDegree_aeval_X_one_le
  have hnn : 0 ≤ (ξ ^ 2 + h₁ ^ 2).leadingCoeff := by
    apply Polynomial.leadingCoeff_nonneg_of_forall_eval_nonneg
    intro x
    simp only [Polynomial.eval_add, Polynomial.eval_pow]
    positivity
  rw [← hl, Polynomial.natDegree_sq_add_sq] at hd₂
  rw [← h4, Polynomial.natDegree_le_iff_degree_le,
    Polynomial.degree_add_eq_of_leadingCoeff_nonneg hnn
      (by rw [Polynomial.leadingCoeff_pow]; exact sq_nonneg _),
    max_le_iff] at hd₄
  simp only [← Polynomial.natDegree_le_iff_degree_le, Polynomial.natDegree_sq_add_sq,
    Polynomial.natDegree_pow] at hd₄
  have dl₁ : l₁.natDegree ≤ 1 := by omega
  have dl₂ : l₂.natDegree ≤ 1 := by omega
  have dξ : ξ.natDegree ≤ 2 := by omega
  have dh₁ : h₁.natDegree ≤ 2 := by omega
  have dh₂ : h₂.natDegree ≤ 2 := by omega
  refine ⟨_, _, _, _, _, Polynomial.isHomogeneous_homogenize l₁,
    Polynomial.isHomogeneous_homogenize l₂, Polynomial.isHomogeneous_homogenize h₁,
    Polynomial.isHomogeneous_homogenize h₂, Polynomial.isHomogeneous_homogenize ξ, ?_, ?_, ?_⟩
  · rw [← Polynomial.homogenize_eq_of_isHomogeneous hp₂ hl.symm, Polynomial.homogenize_add]
    simp only [sq, Polynomial.homogenize_mul _ _ dl₁ dl₁, Polynomial.homogenize_mul _ _ dl₂ dl₂]
  · rw [← Polynomial.homogenize_eq_of_isHomogeneous hp₃ h3.symm, ← Polynomial.C_ofNat,
      Polynomial.homogenize_C_mul, Polynomial.homogenize_add, Polynomial.homogenize_mul _ _ dh₁ dl₁,
      Polynomial.homogenize_mul _ _ dh₂ dl₂]
  · rw [← Polynomial.homogenize_eq_of_isHomogeneous hp₄ h4.symm, Polynomial.homogenize_add,
      Polynomial.homogenize_add]
    simp only [sq, Polynomial.homogenize_mul _ _ dξ dξ, Polynomial.homogenize_mul _ _ dh₁ dh₁,
      Polynomial.homogenize_mul _ _ dh₂ dh₂]

/-- A nonnegative ternary quartic form vanishing at `(1, 0, 0)` is a sum of three squares of
quadratic forms. -/
private theorem exists_eq_sum_three_sq_of_eval_single_eq_zero {f : MvPolynomial (Fin 3) R}
    (hf : f.IsHomogeneous 4) (hnn : ∀ x, 0 ≤ eval x f) (h0 : eval (Pi.single 0 1) f = 0) :
    ∃ q : Fin 3 → MvPolynomial (Fin 3) R, (∀ i, (q i).IsHomogeneous 2) ∧ f = ∑ i, q i ^ 2 := by
  have hd := natDegree_finSuccEquiv_le_two hf hnn h0
  obtain ⟨l₁, l₂, h₁, h₂, ξ, hl₁, hl₂, hh₁, hh₂, hξ, e₂, e₃, e₄⟩ :=
    (hf.finSuccEquiv_coeff_isHomogeneous 2 2 rfl).exists_binaryForm_decomposition
      (hf.finSuccEquiv_coeff_isHomogeneous 1 3 rfl) (hf.finSuccEquiv_coeff_isHomogeneous 0 4 rfl)
      (finSuccEquiv_coeff_nonneg_and_discrim_le_zero hnn hd)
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
    rw [Polynomial.eq_quadratic_of_degree_le_two (Polynomial.degree_le_of_natDegree_le hd),
      e₂, e₃, e₄]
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
  calc f = MvPolynomial.linearSubst (g⁻¹ : GL (Fin 3) R) (MvPolynomial.linearSubst g f) :=
        by simpa only [linearSubstAlgEquiv_symm, linearSubstAlgEquiv_apply] using
          ((linearSubstAlgEquiv g).symm_apply_apply f).symm
    _ = _ := by simp only [hfq, map_sum, map_pow]

end MvPolynomial
