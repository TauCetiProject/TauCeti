/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.Differential.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Polynomial
public import TauCeti.RingTheory.MvPolynomial.PolynomialOperator
import TauCeti.Analysis.MvPolynomial.PolynomialAction
import TauCeti.RepresentationTheory.ClassicalGroups.Differential.Analytic

/-!
# The differential of a symmetric power of the standard representation

On the forms of degree `d` in `n` variables, the model `TauCeti.symPowerRepEquivPolynomialRep` of
`Symᵈ(ℂⁿ)`, a matrix `g ∈ GLₙ(ℂ)` acts by the substitution `X j ↦ ∑ᵢ gᵢⱼ X i`. Its differential is
therefore the action of `𝔤𝔩ₙ(ℂ)` by derivations in which the matrix unit `Eᵢⱼ` acts by `X i ∂ⱼ`
(`TauCeti.polynomialOperator`).

## Main results

* `TauCeti.coe_symPowerRepEquivPolynomialRep_differential`: a matrix `X` acts on the forms of degree
  `d` through the differential of `Symᵈ(ℂⁿ)` by `∑ᵢⱼ Xᵢⱼ X i ∂ⱼ`.
* `TauCeti.coe_symPowerRepEquivPolynomialRep_differential_single`: the matrix unit `Eᵢⱼ` acts by
  `X i ∂ⱼ`.
-/

public section

open MvPolynomial Matrix
open scoped TensorProduct

namespace TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n d : ℕ}

/-- **The differential of `Symᵈ(ℂⁿ)` on forms**: in the polynomial model, a matrix `X` acts through
the differential of the `d`-th symmetric power of the standard representation by the derivation
`∑ᵢⱼ Xᵢⱼ X i ∂ⱼ`. -/
theorem coe_symPowerRepEquivPolynomialRep_differential (h : IsRationalRep (symPowerRep ℂ n d))
    (X : Matrix (Fin n) (Fin n) ℂ) (x : Sym[ℂ]^d(Fin n → ℂ)) :
    (symPowerRepEquivPolynomialRep ℂ n d (h.differential X x) : MvPolynomial (Fin n) ℂ) =
      ∑ i, ∑ j, X i j •
        polynomialOperator ℂ i j
          (symPowerRepEquivPolynomialRep ℂ n d x : MvPolynomial (Fin n) ℂ) := by
  ext s
  refine h.apply_differential_eq_of_hasDerivAt
    (lcoeff ℂ s ∘ₗ (homogeneousSubmodule (Fin n) ℂ d).subtype ∘ₗ
      (symPowerRepEquivPolynomialRep ℂ n d).toLinearEquiv.toLinearMap) x (fun c g hg ↦ ?_)
    (hasDerivAt_coeff_polynomialAction X _ s)
  rw [← hg, ← coe_symPowerRepEquivPolynomialRep_symPowerRep]
  simp only [LinearMap.comp_apply, lcoeff_apply, Submodule.subtype_apply,
    Representation.IntertwiningMap.toLinearMap_apply, Representation.Equiv.coe_toIntertwiningMap]

/-- **The matrix unit `Eᵢⱼ` acts on forms by `X i ∂ⱼ`** through the differential of the `d`-th
symmetric power of the standard representation. -/
@[simp]
theorem coe_symPowerRepEquivPolynomialRep_differential_single
    (h : IsRationalRep (symPowerRep ℂ n d)) (i j : Fin n) (x : Sym[ℂ]^d(Fin n → ℂ)) :
    (symPowerRepEquivPolynomialRep ℂ n d (h.differential (Matrix.single i j 1) x) :
        MvPolynomial (Fin n) ℂ) =
      polynomialOperator ℂ i j
        (symPowerRepEquivPolynomialRep ℂ n d x : MvPolynomial (Fin n) ℂ) := by
  rw [coe_symPowerRepEquivPolynomialRep_differential, Finset.sum_eq_single i,
    Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [Matrix.single_apply_of_col_ne _ _ hk.symm]
  · simp
  · intro k _ hk
    simp [Matrix.single_apply_of_row_ne hk.symm]
  · simp

end TauCeti
