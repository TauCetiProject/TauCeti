/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Linear forms as Euclidean polynomials

`TauCeti.linearForm η` represents the inner product with `η` as a multivariate polynomial
on a real Euclidean space with any finite coordinate type. Its evaluation is `⟪η, x⟫`, and
it is homogeneous of degree one, so its powers can be used to construct homogeneous polynomials.

Adapted from lean-SFVK (<https://github.com/bjbraams/lean-SFVK>),
`SFVK/Spheres/Basic/Zonal.lean`.
-/

public section

open scoped InnerProductSpace

namespace TauCeti

/-- The linear form `x ↦ ⟪η, x⟫` as a polynomial on a finite-dimensional real Euclidean space. -/
noncomputable def linearForm {ι : Type*} [Fintype ι] (η : EuclideanSpace ℝ ι) : MvPolynomial ι ℝ :=
  ∑ i, MvPolynomial.C (η i) * MvPolynomial.X i

/-- The linear form is `∑ᵢ ηᵢ Xᵢ`. -/
theorem linearForm_def {ι : Type*} [Fintype ι] (η : EuclideanSpace ℝ ι) :
    linearForm η = ∑ i, MvPolynomial.C (η i) * MvPolynomial.X i := by
  rw [linearForm]

/-- Evaluation of the linear form at `x` is the inner product `⟪η, x⟫`. -/
@[simp]
theorem eval_linearForm {ι : Type*} [Fintype ι] (η x : EuclideanSpace ℝ ι) :
    MvPolynomial.eval (fun i ↦ x i) (linearForm η) = ⟪η, x⟫_ℝ := by
  simp [linearForm_def, PiLp.inner_apply, mul_comm]

/-- The linear form is homogeneous of degree `1`. -/
theorem isHomogeneous_linearForm {ι : Type*} [Fintype ι] (η : EuclideanSpace ℝ ι) :
    (linearForm η).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦
    (MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X ℝ j)

/-- The linear form of `a eᵢ` is `a Xᵢ`. -/
@[simp]
theorem linearForm_single {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (a : ℝ) :
    linearForm (EuclideanSpace.single i a) = MvPolynomial.C a * MvPolynomial.X i := by
  rw [linearForm_def, Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
  simp

end TauCeti
