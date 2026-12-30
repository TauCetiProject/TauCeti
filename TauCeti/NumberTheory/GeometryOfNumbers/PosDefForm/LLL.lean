/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Triangular
public import TauCeti.NumberTheory.GeometryOfNumbers.PosDefForm.Basic
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.LLL.Existence
import TauCeti.Data.Fin.Basic
import TauCeti.NumberTheory.GeometryOfNumbers.PosDefForm.FormSpace

/-!
# Lenstra–Lenstra–Lovász reduction of positive definite forms

Every positive definite real matrix is uniquely `Nᵀ * diagonal d * N` with `N` upper unitriangular
and `d` positive. An integral change of variables bounds the entries of `N` and the successive
ratios `dᵢ / dᵢ₊₁`. A Lenstra–Lenstra–Lovász reduced basis of the lattice `ℤⁿ`, with the inner
product given by the form, has Gram–Schmidt coefficients at most `1 / 2` in absolute value, and its
squared residuals drop by at most a factor `2` from one index to the next. The coefficients are the
entries of `N` above the diagonal, and the squared residuals the entries of `d`, for the form in
that basis.

## Main results

* `TauCeti.PosDefForm.exists_actGL_eq_transpose_mul_diagonal_mul`: every form is integrally
  equivalent to some `Nᵀ * diagonal d * N` with `|Nᵢⱼ| ≤ 1 / 2` for `i < j` and `dᵢ ≤ 2 dᵢ₊₁`.

## References

* A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational coefficients*,
  Math. Ann. 261 (1982), 515–534.
-/

public section

open InnerProductSpace Matrix Module

namespace TauCeti.PosDefForm

variable {n : ℕ}

/-- **Lenstra–Lenstra–Lovász reduction of a positive definite form.** For every positive definite
`A` there is `U` in `GLₙ(ℤ)` with `UᵀAU = Nᵀ * diagonal d * N`, where `N` is upper unitriangular
with entries at most `1 / 2` in absolute value above the diagonal, and `d` is positive with
`dᵢ ≤ 2 dᵢ₊₁`. -/
theorem exists_actGL_eq_transpose_mul_diagonal_mul (A : PosDefForm n) :
    ∃ (U : GL (Fin n) ℤ) (N : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ),
      N.IsUpperUnitriangular ∧ (∀ i, 0 < d i) ∧ (∀ i j, i < j → |N i j| ≤ 1 / 2) ∧
        (∀ i j, i ⋖ j → d i ≤ 2 * d j) ∧ (actGL U A).val = Nᵀ * diagonal d * N := by
  obtain ⟨v, hspan, hv⟩ := (stdBasis A).linearIndependent.exists_isLLLReduced
  have hvℤ : LinearIndependent ℤ v := hv.linearIndependent.restrict_scalars' ℤ
  let b : Basis (Fin n) ℤ (stdLattice A) := (Basis.span hvℤ).map
    (LinearEquiv.ofEq _ _ (hspan.trans (stdLattice_eq_span A).symm))
  have hb (i : Fin n) : (b i : FormSpace A) = v i := by simp [b, Basis.span_apply]
  refine ⟨(stdLatticeBasis A).toGL ((stdLatticeBasis A).equiv b (.refl _)),
    gramSchmidtCoeffs (𝕜 := ℝ) v, fun i ↦ ‖gramSchmidt ℝ v i‖ ^ 2,
    isUpperUnitriangular_gramSchmidtCoeffs hv.linearIndependent,
    norm_gramSchmidt_sq_pos hv.linearIndependent, fun i j hij ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · rw [← lllCoefficient_eq_gramSchmidtCoeffs]
    exact hv.abs_lllCoefficient_le hij
  · exact hv.norm_gramSchmidt_sq_le_two_mul (Fin.val_add_one_eq_of_covBy hij)
  · simp only [coe_actGL_toGL_equiv, hb, gram_eq_conjTranspose_gramSchmidtCoeffs_mul,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id]

end TauCeti.PosDefForm
