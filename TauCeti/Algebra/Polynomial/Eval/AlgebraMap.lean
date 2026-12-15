/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Action.Units

/-!
# Evaluation at a central scalar

For an `R`-algebra `S`, possibly noncommutative, the element `algebraMap R S t` is central, so
evaluating polynomials with coefficients in `S` at it is a ring homomorphism `S[X] →+* S`. Over a
noncommutative ring evaluation at an arbitrary point is not multiplicative, so Mathlib's
`Polynomial.evalRingHom` is only available over commutative rings.

The value at `algebraMap R S t` expands as a sum of the coefficients of `p` weighted by the powers
of `t`. The algebra homomorphism `Polynomial.evalAlgebraMapAlgHom` gives the same evaluation.
The algebra endomorphism `Polynomial.scale` replaces the indeterminate by a scalar multiple.
Evaluating after this substitution amounts to multiplying the evaluation point by the scalar.
-/

public section

noncomputable section

namespace Polynomial

variable {R : Type*} (S : Type*) [CommSemiring R] [Semiring S] [Algebra R S]

/-- Evaluation at the central element `algebraMap R S t`, as a ring homomorphism. -/
def evalAlgebraMapRingHom (t : R) : S[X] →+* S :=
  eval₂RingHom' (RingHom.id S) (algebraMap R S t) fun a ↦ Algebra.commute_algebraMap_right t a

@[simp]
theorem evalAlgebraMapRingHom_apply (t : R) (p : S[X]) :
    evalAlgebraMapRingHom S t p = p.eval (algebraMap R S t) :=
  eval₂_id

variable {S} in
/-- Evaluation at `algebraMap R S t` sends the monomial `a X ^ n` to `t ^ n • a`. -/
theorem evalAlgebraMapRingHom_monomial (t : R) (n : ℕ) (a : S) :
    evalAlgebraMapRingHom S t (monomial n a) = t ^ n • a := by
  rw [evalAlgebraMapRingHom_apply, eval_monomial, ← map_pow, ← Algebra.commutes, ← Algebra.smul_def]

/-- Evaluating a polynomial at the image of a scalar `t` combines its coefficients with the powers
of `t`. -/
theorem eval_algebraMap_eq_sum_range (p : S[X]) (t : R) :
    p.eval (algebraMap R S t) = ∑ i ∈ Finset.range (p.natDegree + 1), t ^ i • p.coeff i := by
  rw [eval_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← map_pow, Algebra.smul_def, Algebra.commutes]

end Polynomial

namespace Polynomial

variable {R : Type*} [Semiring R]

section

variable {𝕜 : Type*} [CommSemiring 𝕜] [Algebra 𝕜 R]

/-- Evaluation at a central scalar as an algebra homomorphism. -/
def evalAlgebraMapAlgHom (t : 𝕜) : R[X] →ₐ[𝕜] R where
  toRingHom := evalAlgebraMapRingHom R t
  commutes' s := by
    rw [algebraMap_apply]
    simp [evalAlgebraMapRingHom_apply]

theorem evalAlgebraMapAlgHom_apply (t : 𝕜) (p : R[X]) :
    evalAlgebraMapAlgHom t p = p.eval (algebraMap 𝕜 R t) :=
  evalAlgebraMapRingHom_apply R t p

/-- Substitute a scalar multiple of the indeterminate in a polynomial. -/
def scale (t : 𝕜) : R[X] →ₐ[𝕜] R[X] :=
  eval₂AlgHom CAlgHom (t • X) (fun _ ↦ (commute_X _).symm.smul_right t)

theorem scale_apply (t : 𝕜) (p : R[X]) : scale t p = p.comp (t • X) :=
  -- The application of `eval₂AlgHom` at `t • X` is polynomial composition by definition.
  (rfl)

@[simp] theorem evalAlgebraMapAlgHom_C (t : 𝕜) (x : R) : evalAlgebraMapAlgHom t (C x) = x := by
  rw [evalAlgebraMapAlgHom_apply, eval_C]

@[simp] theorem evalAlgebraMapAlgHom_X (t : 𝕜) :
    evalAlgebraMapAlgHom t (X : R[X]) = algebraMap 𝕜 R t := by
  rw [evalAlgebraMapAlgHom_apply, eval_X]

@[simp] theorem scale_C (t : 𝕜) (x : R) : scale t (C x) = C x := by
  simp [scale_apply]

@[simp] theorem scale_X (t : 𝕜) : scale t (X : R[X]) = t • X := by
  simp [scale_apply]

/-- Evaluation at `t` after rescaling by `s` is evaluation at `s * t`. -/
@[simp] theorem evalAlgebraMapAlgHom_scale (s t : 𝕜) (p : R[X]) :
    evalAlgebraMapAlgHom t (scale s p) = evalAlgebraMapAlgHom (s * t) p := by
  have he : (evalAlgebraMapAlgHom t).comp (scale s) =
      (evalAlgebraMapAlgHom (s * t) : R[X] →ₐ[𝕜] R) := by
    apply Polynomial.algHom_ext'
    · ext x
      simp
    · simp [Algebra.smul_def]
  simpa only [AlgHom.comp_apply] using DFunLike.congr_fun he p

/-- Rescaling by `s` multiplies the coefficient of order `i` by `s ^ i`. -/
@[simp] theorem coeff_scale (s : 𝕜) (p : R[X]) (i : ℕ) :
    (scale s p).coeff i = s ^ i • p.coeff i := by
  simp only [scale_apply, Algebra.smul_def, algebraMap_apply, comp_C_mul_X_coeff, map_pow]
  rw [← map_pow, Algebra.commutes]

/-- Two rescalings compose by multiplication of the parameters. -/
@[simp]
theorem scale_scale (s t : 𝕜) (p : R[X]) : scale s (scale t p) = scale (t * s) p := by
  ext i
  simp only [coeff_scale, mul_pow, mul_smul, smul_comm (s ^ i) (t ^ i)]

/-- Rescaling by one fixes every polynomial. -/
@[simp]
theorem scale_one (p : R[X]) : scale (1 : 𝕜) p = p := by
  ext i
  simp

end

/-- Rescaling by a nonzero scalar in a semifield is undone by its inverse. -/
theorem scale_inv_scale {𝕜 : Type*} [Semifield 𝕜] [Algebra 𝕜 R] (s : 𝕜) (hs : s ≠ 0)
    (p : R[X]) : scale s⁻¹ (scale s p) = p := by
  rw [scale_scale, mul_inv_cancel₀ hs, scale_one]

/-- Rescaling by a nonzero scalar cancels rescaling by its inverse. -/
theorem scale_scale_inv {𝕜 : Type*} [Semifield 𝕜] [Algebra 𝕜 R] (s : 𝕜) (hs : s ≠ 0)
    (p : R[X]) : scale s (scale s⁻¹ p) = p := by
  rw [scale_scale, inv_mul_cancel₀ hs, scale_one]

end Polynomial
