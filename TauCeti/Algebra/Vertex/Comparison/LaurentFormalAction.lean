/-
Copyright (c) 2026 Fedor K. Popov and Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, Jin-Cheng Guu
-/
module

public import TauCeti.Algebra.Polynomial.Laurent.FormalFunction

/-!
# Finite Laurent action in exponent and mode conventions

A family `f : ℤ → M` represents the formal series `∑ₙ f n z^n`. Its mode `p` is
`f (-p - 1)` and its residue is `f (-1)`, namely mode zero. The conversions between
finite scalar coefficient families and Laurent polynomials are mutually inverse.
The scoped convolution action and formal derivative agree with this dictionary.
Only the scalar family has finite support; the vector family is arbitrary.
The conversion and action work over semirings, and differentiation over rings.

This comparison adapts Fedor K. Popov's Apache-2.0 Lean_VOA FormalCalculus source at
72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1, preserving its copyright and authorship.
We thank Fedor K. Popov for the formalization and Leonardo Rastelli for the underlying
mathematics. The source's Claude disclosure is retained in the reference below.

## References

* Fedor Popov and Leonardo Rastelli, with Claude (Anthropic),
  Vertex Operator Algebras in Lean, v1.1, Chapter 2, printed pages 51–53,
  Definition 2.7, Proposition 2.8, Definition 2.10 and Theorems 2.11–2.12.
* Lean_VOA, `VOA/Maintained/Foundations/Foundations/FormalCalculus.lean`,
  revision 72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1, `mode_eq_res`,
  `lpSMul`, `res_lpSMul_deriv` (Apache-2.0).
-/

public section
noncomputable section

open scoped LaurentPolynomial MonoidAlgebra

namespace TauCeti.LaurentFormalActionComparison

section Conversion

variable {R : Type*} [Semiring R]

/-- Convert a finite scalar coefficient family to its Laurent polynomial. -/
def toLaurentPolynomial (g : ℤ → R) (hg : (Function.support g).Finite) : R[T;T⁻¹] :=
  (AddMonoidAlgebra.coeffLinearEquiv R).symm (Finsupp.ofSupportFinite g hg)

/-- Conversion preserves the entire scalar exponent family. -/
@[simp]
theorem coeff_toLaurentPolynomial (g : ℤ → R) (hg : (Function.support g).Finite) :
    (toLaurentPolynomial g hg).coeff = Finsupp.ofSupportFinite g hg := by
  simp [toLaurentPolynomial]

/-- Recovering the exponent family after conversion is the first inverse identity. -/
theorem coe_coeff_toLaurentPolynomial (g : ℤ → R) (hg : (Function.support g).Finite) :
    ((toLaurentPolynomial g hg).coeff : ℤ → R) = g := by
  simp

/-- Converting the finite exponent family of a Laurent polynomial is the other inverse. -/
@[simp]
theorem toLaurentPolynomial_coeff (g : R[T;T⁻¹]) :
    toLaurentPolynomial g.coeff g.coeff.hasFiniteSupport = g := by
  apply LaurentPolynomial.ext
  intro n
  exact congrFun (coe_coeff_toLaurentPolynomial g.coeff g.coeff.hasFiniteSupport) n

/-- The full dictionary between finite scalar exponent families and Laurent polynomials. -/
def finiteCoefficientsEquivLaurent :
    {g : ℤ → R // (Function.support g).Finite} ≃ R[T;T⁻¹] where
  toFun g := toLaurentPolynomial g.val g.property
  invFun g := ⟨g.coeff, g.coeff.hasFiniteSupport⟩
  left_inv g := Subtype.ext (coe_coeff_toLaurentPolynomial g.val g.property)
  right_inv g := toLaurentPolynomial_coeff g

/-- The equivalence sends a finite coefficient family to its Laurent polynomial. -/
@[simp] theorem finiteCoefficientsEquivLaurent_apply
    (g : {g : ℤ → R // (Function.support g).Finite}) :
    finiteCoefficientsEquivLaurent g = toLaurentPolynomial g.val g.property := (rfl)

/-- The inverse equivalence returns the original Laurent coefficient family. -/
@[simp] theorem coe_finiteCoefficientsEquivLaurent_symm_apply (g : R[T;T⁻¹]) :
    ((finiteCoefficientsEquivLaurent (R := R)).symm g : ℤ → R) = g.coeff := (rfl)

/-- The formal derivative of `∑ₙ f n z^n`, with coefficient `(n + 1) • f (n + 1)`. -/
def derivativeCoefficients {M : Type*} [AddCommGroup M] (f : ℤ → M) : ℤ → M :=
  fun n ↦ (n + 1) • f (n + 1)

/-- The coefficient formula of the formal derivative. -/
@[simp] theorem derivativeCoefficients_apply {M : Type*} [AddCommGroup M]
    (f : ℤ → M) (n : ℤ) : derivativeCoefficients f n = (n + 1) • f (n + 1) := (rfl)

section Families

variable {M : Type*} [AddCommMonoid M] [Module R M]

/-- The coefficient at `n` of the Laurent action is the finite convolution `∑ₖ g k • f (n - k)`. -/
theorem toLaurentPolynomial_smul_apply (g : ℤ → R) (hg : (Function.support g).Finite)
    (f : ℤ → M) (n : ℤ) :
    (toLaurentPolynomial g hg • f) n = ∑ᶠ k : ℤ, g k • f (n - k) := by
  classical
  rw [AddMonoidAlgebra.smul_apply_addAction, coeff_toLaurentPolynomial]
  simp only [Finsupp.ofSupportFinite_support, Finsupp.ofSupportFinite_coe,
    vadd_eq_add, neg_add_eq_sub]
  exact (finsum_eq_sum_of_support_subset (fun k : ℤ ↦ g k • f (n - k))
    (s := hg.toFinset) fun k hk ↦ by
    apply hg.mem_toFinset.mpr
    rw [Function.mem_support]
    intro h
    exact hk (by simp [h])).symm

/-- At mode `p`, the Laurent action is the finite convolution in indices `-(p + k) - 1`. -/
theorem toLaurentPolynomial_smul_apply_mode (g : ℤ → R) (hg : (Function.support g).Finite)
    (f : ℤ → M) (p : ℤ) :
    (toLaurentPolynomial g hg • f) (-p - 1) =
      ∑ᶠ k : ℤ, g k • f (-(p + k) - 1) := by
  rw [toLaurentPolynomial_smul_apply]
  exact finsum_congr fun k ↦ congrArg (fun i ↦ g k • f i) (by omega)

/-- The residue of `T^p • f` is mode `p` of `f`, namely `f (-p - 1)`. -/
theorem T_smul_apply_neg_one (R : Type*) [Semiring R] [Module R M] (f : ℤ → M) (p : ℤ) :
    ((LaurentPolynomial.T p : R[T;T⁻¹]) • f) (-1) = f (-p - 1) := by
  rw [LaurentPolynomial.T, AddMonoidAlgebra.single_smul_apply]
  simp only [vadd_eq_add, neg_add_eq_sub, one_smul]
  congr 1
  omega

end Families

end Conversion

/-- Exponent differentiation becomes multiplication by −p at the preceding mode. -/
theorem derivativeCoefficients_mode {M : Type*} [AddCommGroup M] (f : ℤ → M) (p : ℤ) :
    derivativeCoefficients f (-p - 1) = (-p) • f (-(p - 1) - 1) := by
  simp only [derivativeCoefficients]
  rw [show -p - 1 + 1 = -p by omega, show -(p - 1) - 1 = -p by omega]

section ScalarDerivative

variable {R : Type*} [Ring R]

/-- Scalar exponent differentiation agrees with the native Laurent derivative. -/
theorem coeff_derivative_toLaurentPolynomial (g : ℤ → R)
    (hg : (Function.support g).Finite) :
    ((LaurentPolynomial.derivative (toLaurentPolynomial g hg)).coeff : ℤ → R) =
      derivativeCoefficients g := by
  funext n
  rw [LaurentPolynomial.coeff_derivative]
  simp only [coeff_toLaurentPolynomial, Finsupp.ofSupportFinite_coe, derivativeCoefficients]
  simp only [zsmul_eq_mul', Int.cast_add, Int.cast_one]

/-- The derivative of a finitely supported scalar family has finite support. -/
theorem derivativeCoefficients_support_finite (g : ℤ → R)
    (hg : (Function.support g).Finite) :
    (Function.support (derivativeCoefficients g)).Finite := by
  rw [← coeff_derivative_toLaurentPolynomial g hg]
  exact (LaurentPolynomial.derivative (toLaurentPolynomial g hg)).coeff.hasFiniteSupport

/-- The scalar derivative commutes with the finite-family conversion. -/
theorem toLaurentPolynomial_derivativeCoefficients (g : ℤ → R)
    (hg : (Function.support g).Finite) :
    toLaurentPolynomial (derivativeCoefficients g) (derivativeCoefficients_support_finite g hg) =
      LaurentPolynomial.derivative (toLaurentPolynomial g hg) := by
  apply (AddMonoidAlgebra.coeffLinearEquiv R).injective
  apply Finsupp.ext
  intro n
  simpa only [AddMonoidAlgebra.coeffLinearEquiv_apply, coeff_toLaurentPolynomial,
    Finsupp.ofSupportFinite_coe] using
      (congrFun (coeff_derivative_toLaurentPolynomial g hg) n).symm

/-- Formal residue integration by parts: `Res_z (g · f') = -Res_z (g' · f)`.
The residue is coefficient `-1`. The scalar family `g` has finite support; `f` is arbitrary. -/
theorem finsum_smul_derivativeCoefficients_eq_neg {M : Type*} [AddCommGroup M] [Module R M]
    (g : ℤ → R) (hg : (Function.support g).Finite) (f : ℤ → M) :
    (∑ᶠ k : ℤ, g k • derivativeCoefficients f (-1 - k)) =
      -(∑ᶠ k : ℤ, derivativeCoefficients g k • f (-1 - k)) := by
  rw [← toLaurentPolynomial_smul_apply g hg,
    ← toLaurentPolynomial_smul_apply (derivativeCoefficients g)
    (derivativeCoefficients_support_finite g hg), toLaurentPolynomial_derivativeCoefficients]
  exact LaurentPolynomial.apply_neg_one_smul_eq_neg_derivative_smul
    (toLaurentPolynomial g hg) f

end ScalarDerivative

end TauCeti.LaurentFormalActionComparison
