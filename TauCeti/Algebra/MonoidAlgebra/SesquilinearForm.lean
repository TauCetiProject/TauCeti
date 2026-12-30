/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Star
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Star.BigOperators
public import TauCeti.RepresentationTheory.PermutationForm

/-!
# The sesquilinear form on a monoid algebra with orthonormal basis

Let `R` be a commutative star semiring and `X` a type. The free module `R[X]` has the
sesquilinear form `⟨f', f⟩ = ∑ x, f x * star (f' x)`, for which the basis `X` is orthonormal. It
is conjugate linear in the first argument, as the inner product of Mathlib. It is the bilinear
form `TauCeti.permutationForm` with the coefficients of the first argument conjugated.
The form is Hermitian,
and it is definite over a star-ordered ring with proper star (for instance `ℝ` and `ℂ`).

## Main definitions

* `MonoidAlgebra.sesqForm`: the sesquilinear form on `R[X]`.

## Main results

* `MonoidAlgebra.star_sesqForm`: the form is Hermitian.
* `MonoidAlgebra.sesqForm_self_nonneg`: the form is positive semidefinite over a star-ordered ring.
* `MonoidAlgebra.sesqForm_self_eq_zero`: the form is definite.
-/

public section

open scoped MonoidAlgebra

namespace MonoidAlgebra

variable {R X : Type*} [CommSemiring R] [StarRing R]

/-- The sesquilinear form `⟨f', f⟩ = ∑ x, f x * star (f' x)` on `R[X]`, conjugate linear in the
first argument `f'`. It is `TauCeti.permutationForm` applied to the conjugate of `f'`. -/
noncomputable def sesqForm : R[X] →ₗ⋆[R] R[X] →ₗ[R] R where
  toFun f' := TauCeti.permutationForm R X (MonoidAlgebra.map (starRingEnd R : R →+ R) f')
  map_add' _ _ := by ext; simp [MonoidAlgebra.coeff_map]
  map_smul' _ _ := by ext; simp [MonoidAlgebra.coeff_map]

/-- The form is `TauCeti.permutationForm` with the coefficients of the first argument conjugated. -/
theorem sesqForm_eq_permutationForm (f' f : R[X]) :
    sesqForm f' f =
      TauCeti.permutationForm R X (MonoidAlgebra.map (starRingEnd R : R →+ R) f') f :=
  (rfl)

theorem sesqForm_apply (f' f : R[X]) :
    sesqForm f' f = f.coeff.sum fun x r ↦ r * star (f'.coeff x) := by
  rw [sesqForm_eq_permutationForm, TauCeti.permutationForm_comm, TauCeti.permutationForm_apply]
  simp [MonoidAlgebra.coeff_map, starRingEnd_apply]

@[simp]
theorem sesqForm_single_right (f' : R[X]) (x : X) (r : R) :
    sesqForm f' (single x r) = r * star (f'.coeff x) := by
  simp [sesqForm_apply]

/-- The form is Hermitian. -/
@[simp]
theorem star_sesqForm (f' f : R[X]) : star (sesqForm f' f) = sesqForm f f' := by
  classical
  rw [sesqForm_apply, sesqForm_apply, star_finsuppSum]
  exact Finsupp.sum_congr_of_eq_on_union (by simp [mul_comm]) (by simp) (by simp)

@[simp]
theorem sesqForm_single_left (x : X) (r : R) (f : R[X]) :
    sesqForm (single x r) f = f.coeff x * star r := by
  rw [← star_sesqForm, sesqForm_single_right, star_mul, star_star]

/-- The form is positive semidefinite over a star-ordered ring. -/
theorem sesqForm_self_nonneg [PartialOrder R] [StarOrderedRing R] (f : R[X]) :
    0 ≤ sesqForm f f := by
  rw [sesqForm_apply, Finsupp.sum]
  exact Finset.sum_nonneg fun x _ ↦ mul_star_self_nonneg (f.coeff x)

/-- The form is definite over a star-ordered ring with proper star. This applies to `ℝ` and to `ℂ`
with the order of the scope `ComplexOrder`. -/
@[simp]
theorem sesqForm_self_eq_zero [PartialOrder R] [StarOrderedRing R] [IsProperStar R] {f : R[X]} :
    sesqForm f f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rw [sesqForm_apply, Finsupp.sum,
    Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ mul_star_self_nonneg (f.coeff x)] at h
  ext x
  by_contra hx
  exact hx (by simpa using h x (Finsupp.mem_support_iff.2 hx))

end MonoidAlgebra
