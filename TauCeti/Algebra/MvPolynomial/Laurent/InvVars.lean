/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MvPolynomial.Laurent.FractionRing

/-!
# Inverting the variables of a rational function

For a domain `R` and any type `σ` of variables, the substitution `x_i ↦ x_i⁻¹` is an automorphism
`MvPolynomial.invVars` of the field `FractionRing (MvPolynomial σ R)` of rational functions, and it
is its own inverse. For a rational function `F` it is written `F(1/x)`. Reciprocity theorems for
multivariate generating functions compare the value of one series with the value of another at
`1/x`; an example is Stanley's reciprocity for P-partitions, `TauCeti.invVars_pPartitionRatFun`.

The substitution is defined on polynomials first, where it is injective
(`MvPolynomial.aeval_inv_X_injective`): it is the inclusion of the polynomials in the Laurent
polynomials, followed by the negation of the exponents.

## Main definitions

* `MvPolynomial.invVars`: the automorphism `F ↦ F(1/x)` of the field of rational functions.

## Main results

* `MvPolynomial.aeval_inv_X_injective`: a polynomial `p` is determined by `p(1/x)`.
* `MvPolynomial.invVars_algebraMap`: on a polynomial `p`, the automorphism evaluates `p` at the
  inverses of the variables. For a variable this is `MvPolynomial.invVars_algebraMap_X`, and for a
  monomial `MvPolynomial.invVars_algebraMap_monomial`.
* `TauCeti.LaurentRing.invVars_toPolynomialFractionRing`: on a Laurent polynomial, the automorphism
  negates the exponents. In particular, `x^γ` goes to `x^(-γ)` for every exponent vector `γ` of
  integers.
* `MvPolynomial.invVars_one_sub_monomial`, `MvPolynomial.invVars_prod_one_sub_monomial`: the values
  on `1 - x^d`, which is `-x^(-d) (1 - x^d)`, and on finite products of such factors. These products
  are the denominators of the generating functions of simplicial cones.
* `MvPolynomial.invVars_invVars`: it is an involution.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §§3.15 and 4.2.
-/

public section

namespace MvPolynomial

variable {σ R : Type*} [CommRing R] [IsDomain R]

open TauCeti

/-- Negating the exponents of a Laurent variable gives the inverse of the variable. -/
private theorem toPolynomialFractionRing_domCongr_neg_X (i : σ) :
    LaurentRing.toPolynomialFractionRing
        (AddMonoidAlgebra.domCongr R R (AddEquiv.neg (σ →₀ ℤ)) (LaurentRing.X i)) =
      (algebraMap (MvPolynomial σ R) (FractionRing (MvPolynomial σ R)) (X i))⁻¹ := by
  rw [LaurentRing.X_def, AddMonoidAlgebra.domCongr_single, AddEquiv.neg_apply,
    ← Finsupp.single_neg, LaurentRing.apply_single_single_one,
    LaurentRing.toPolynomialFractionRing_X, zpow_neg_one]

/-- **Substituting the inverses of the variables is injective** on polynomials. -/
theorem aeval_inv_X_injective : Function.Injective (aeval (R := R) fun i : σ =>
    (algebraMap (MvPolynomial σ R) (FractionRing (MvPolynomial σ R)) (X i))⁻¹) := by
  -- negate the exponents in the Laurent ring
  let e := AddMonoidAlgebra.domCongr R R (AddEquiv.neg (σ →₀ ℤ))
  have h : aeval (R := R) (fun i : σ =>
      (algebraMap (MvPolynomial σ R) (FractionRing (MvPolynomial σ R)) (X i))⁻¹) =
      (LaurentRing.toPolynomialFractionRing.comp e.toAlgHom).comp toLaurent :=
    algHom_ext fun i => by simp [e, toPolynomialFractionRing_domCongr_neg_X]
  rw [h]
  exact LaurentRing.toPolynomialFractionRing_injective.comp <| e.injective.comp toLaurent_injective

/-- The substitution `x_i ↦ x_i⁻¹` as an endomorphism of the field of rational functions. -/
private noncomputable def invVarsHom :
    FractionRing (MvPolynomial σ R) →ₐ[R] FractionRing (MvPolynomial σ R) :=
  IsFractionRing.liftAlgHom aeval_inv_X_injective

private theorem invVarsHom_algebraMap (p : MvPolynomial σ R) :
    invVarsHom (algebraMap _ _ p) = aeval (fun i : σ =>
      (algebraMap (MvPolynomial σ R) (FractionRing (MvPolynomial σ R)) (X i))⁻¹) p := by
  simp [invVarsHom]

private theorem invVarsHom_comp_invVarsHom :
    invVarsHom.comp invVarsHom = AlgHom.id R (FractionRing (MvPolynomial σ R)) := by
  have h : (invVarsHom.comp invVarsHom).comp (IsScalarTower.toAlgHom R (MvPolynomial σ R)
      (FractionRing (MvPolynomial σ R))) =
        (AlgHom.id R _).comp (IsScalarTower.toAlgHom R (MvPolynomial σ R) _) :=
    algHom_ext fun i => by simp [invVarsHom_algebraMap]
  exact IsLocalization.algHom_ext (nonZeroDivisors (MvPolynomial σ R)) h

/-- The **inversion of the variables** `F ↦ F(1/x)`: the automorphism of the field of rational
functions in the variables `σ` that sends every variable to its inverse. -/
noncomputable def invVars :
    FractionRing (MvPolynomial σ R) ≃ₐ[R] FractionRing (MvPolynomial σ R) :=
  AlgEquiv.ofAlgHom invVarsHom invVarsHom invVarsHom_comp_invVarsHom invVarsHom_comp_invVarsHom

/-- On a polynomial `p`, inverting the variables evaluates `p` at the inverses of the variables. -/
theorem invVars_algebraMap (p : MvPolynomial σ R) :
    invVars (algebraMap _ (FractionRing (MvPolynomial σ R)) p) = aeval (fun i : σ =>
      (algebraMap (MvPolynomial σ R) (FractionRing (MvPolynomial σ R)) (X i))⁻¹) p := by
  simp [invVars, invVarsHom_algebraMap]

/-- Inverting the variables sends a variable to its inverse. -/
@[simp]
theorem invVars_algebraMap_X (i : σ) :
    invVars (algebraMap (MvPolynomial σ R) (FractionRing (MvPolynomial σ R)) (X i)) =
      (algebraMap (MvPolynomial σ R) _ (X i))⁻¹ := by
  simp [invVars_algebraMap]

/-- Inverting the variables fixes the constants. -/
@[simp]
theorem invVars_algebraMap_C (r : R) :
    invVars (algebraMap (MvPolynomial σ R) (FractionRing (MvPolynomial σ R)) (C r)) =
      algebraMap (MvPolynomial σ R) _ (C r) := by
  rw [← algebraMap_eq, ← IsScalarTower.algebraMap_apply, AlgEquiv.commutes]

/-- Inverting the variables sends a monomial `x^d` to its inverse. -/
@[simp]
theorem invVars_algebraMap_monomial (d : σ →₀ ℕ) :
    invVars (algebraMap (MvPolynomial σ R) (FractionRing (MvPolynomial σ R)) (monomial d 1)) =
      (algebraMap (MvPolynomial σ R) _ (monomial d 1))⁻¹ := by
  rw [invVars_algebraMap, aeval_monomial, monomial_eq]
  simp [Finsupp.prod, map_prod, -prod_X_pow_eq_monomial]

/-- Inverting the variables in `1 - x^d` gives `-x^(-d) (1 - x^d)`. -/
theorem invVars_one_sub_monomial (d : σ →₀ ℕ) :
    invVars (1 - algebraMap (MvPolynomial σ R) (FractionRing (MvPolynomial σ R)) (monomial d 1)) =
      -(algebraMap (MvPolynomial σ R) _ (monomial d 1))⁻¹ *
        (1 - algebraMap (MvPolynomial σ R) _ (monomial d 1)) := by
  have h : algebraMap (MvPolynomial σ R) (FractionRing (MvPolynomial σ R)) (monomial d 1) ≠ 0 := by
    simp
  rw [map_sub, map_one, invVars_algebraMap_monomial]
  field_simp
  ring

/-- Inverting the variables in a finite product of factors `1 - x^(d_k)`, `k ∈ s`, gives
`(-1)^#s ∏_k x^(-d_k) ∏_k (1 - x^(d_k))`. -/
theorem invVars_prod_one_sub_monomial {ι : Type*} (s : Finset ι) (d : ι → σ →₀ ℕ) :
    invVars (∏ k ∈ s, (1 - algebraMap (MvPolynomial σ R) (FractionRing (MvPolynomial σ R))
        (monomial (d k) 1))) =
      (-1) ^ s.card * (∏ k ∈ s, algebraMap (MvPolynomial σ R) _ (monomial (d k) 1))⁻¹ *
        ∏ k ∈ s, (1 - algebraMap (MvPolynomial σ R) _ (monomial (d k) 1)) := by
  simp only [map_prod, invVars_one_sub_monomial, Finset.prod_mul_distrib, Finset.prod_neg,
    Finset.prod_inv_distrib]

/-- **Inverting the variables is an involution.** -/
@[simp↓] -- `↓`: otherwise a rule such as `LaurentRing.invVars_toPolynomialFractionRing` rewrites
-- the inner inversion first.
theorem invVars_invVars (F : FractionRing (MvPolynomial σ R)) : invVars (invVars F) = F := by
  simp [invVars, ← AlgHom.comp_apply, invVarsHom_comp_invVarsHom]

/-- Inverting the variables is its own inverse. -/
@[simp]
theorem invVars_symm : (invVars (σ := σ) (R := R)).symm = invVars :=
  AlgEquiv.ext fun F => (AlgEquiv.symm_apply_eq _).mpr (invVars_invVars F).symm

end MvPolynomial

namespace TauCeti.LaurentRing

open MvPolynomial

variable {σ R : Type*} [CommRing R] [IsDomain R]

/-- On Laurent polynomials, inverting the variables negates the exponents. -/
@[simp]
theorem invVars_toPolynomialFractionRing (p : LaurentRing R σ) :
    invVars (toPolynomialFractionRing p) =
      toPolynomialFractionRing
        (AddMonoidAlgebra.domCongr R R (AddEquiv.neg (σ →₀ ℤ)) p) := by
  have h : (invVars (σ := σ) (R := R)).toAlgHom.comp toPolynomialFractionRing =
      toPolynomialFractionRing.comp
        (AddMonoidAlgebra.domCongr R R (AddEquiv.neg (σ →₀ ℤ))).toAlgHom :=
    algHom_ext fun i => by simp [toPolynomialFractionRing_domCongr_neg_X]
  exact congr($h p)

/-- Inverting the variables sends a Laurent monomial `r x^γ`, with `γ` an exponent vector of
integers, to `r x^(-γ)`. -/
example (γ : σ →₀ ℤ) (r : R) :
    invVars (toPolynomialFractionRing (AddMonoidAlgebra.single γ r)) =
      toPolynomialFractionRing (AddMonoidAlgebra.single (-γ) r) := by
  simp

/-- Inverting the variables twice in a Laurent polynomial cancels, before
`invVars_toPolynomialFractionRing` can rewrite the inner inversion. -/
example (p : LaurentRing R σ) :
    invVars (invVars (toPolynomialFractionRing p)) = toPolynomialFractionRing p := by
  simp

end TauCeti.LaurentRing
