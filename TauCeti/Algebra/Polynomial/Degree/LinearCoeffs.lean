/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Prod

/-!
# Polynomials with a prescribed space of linear coefficients

`LinearMap.toLinearPolynomial` represents a pair `(f, a)` by `f + ι(a) X` for a linear map
`ι : R →ₗ[R] A`. This separates the choice of scalar inclusion from the coefficient
calculations shared by formal and analytic logarithmic primitives. The construction
generalizes `TauCeti.logLaurentToPolynomial` from
`TauCeti.RingTheory.LaurentSeries.LogarithmicPolynomial`.
-/

public section

open Polynomial

namespace LinearMap

variable {R A : Type*} [Semiring R] [Semiring A] [Module R A] (ι : R →ₗ[R] A)

/-- Form the polynomial with constant coefficient `f` and linear coefficient `ι a`. -/
noncomputable def toLinearPolynomial : A × R →ₗ[R] A[X] :=
  (AddMonoidAlgebra.lsingle 0).coprod ((AddMonoidAlgebra.lsingle 1).comp ι)

theorem toLinearPolynomial_apply (F : A × R) :
    toLinearPolynomial ι F = C F.1 + C (ι F.2) * X := by
  simp [toLinearPolynomial, single_eq_monomial, C_mul_X_eq_monomial]

@[simp]
theorem coeff_zero_toLinearPolynomial (F : A × R) : (toLinearPolynomial ι F).coeff 0 = F.1 := by
  simp [toLinearPolynomial_apply]

@[simp]
theorem coeff_one_toLinearPolynomial (F : A × R) : (toLinearPolynomial ι F).coeff 1 = ι F.2 := by
  simp [toLinearPolynomial_apply]

theorem natDegree_toLinearPolynomial_le (F : A × R) : (toLinearPolynomial ι F).natDegree ≤ 1 := by
  rw [toLinearPolynomial_apply, add_comm]
  exact natDegree_linear_le

@[simp]
theorem toLinearPolynomial_mk_zero (f : A) : toLinearPolynomial ι (f, 0) = C f := by
  simp [toLinearPolynomial_apply]

@[simp]
theorem toLinearPolynomial_zero_one (h : ι 1 = 1) : toLinearPolynomial ι (0, 1) = X := by
  simp [toLinearPolynomial_apply, h]

variable {ι}

/-- The pair is determined by its polynomial whenever the scalar inclusion is injective. -/
theorem toLinearPolynomial_injective (h : Function.Injective ι) :
    Function.Injective (toLinearPolynomial ι) := by
  intro F G heq
  refine Prod.ext ?_ (h ?_)
  · simpa using congrArg (fun p : A[X] ↦ p.coeff 0) heq
  · simpa using congrArg (fun p : A[X] ↦ p.coeff 1) heq

/-- The image consists of polynomials of degree at most one with linear coefficient
in the image of `ι`. -/
theorem mem_range_toLinearPolynomial_iff {p : A[X]} :
    p ∈ LinearMap.range (toLinearPolynomial ι) ↔
      p.natDegree ≤ 1 ∧ p.coeff 1 ∈ LinearMap.range ι := by
  refine ⟨?_, fun ⟨hp, a, ha⟩ ↦ ⟨(p.coeff 0, a), ?_⟩⟩
  · rintro ⟨F, rfl⟩
    exact ⟨natDegree_toLinearPolynomial_le ι F, F.2, (coeff_one_toLinearPolynomial ι F).symm⟩
  · rw [toLinearPolynomial_apply, ha, add_comm]
    exact (eq_X_add_C_of_natDegree_le_one hp).symm

/-- Mapping the coefficients acts on both components of the pair when the two
coefficient maps commute with the chosen scalar inclusions. -/
theorem map_toLinearPolynomial {S B : Type*} [Semiring S] [Semiring B] [Module S B]
    {κ : S →ₗ[S] B} (f : A →+* B) (g : R → S) (h : ∀ a, f (ι a) = κ (g a)) (F : A × R) :
    (toLinearPolynomial ι F).map f = toLinearPolynomial κ (Prod.map f g F) := by
  simp [toLinearPolynomial_apply, h]

end LinearMap
