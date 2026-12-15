/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import TauCeti.Algebra.Polynomial.Rescale

/-!
# Evaluation at a central scalar

For an `R`-algebra `S`, possibly noncommutative, the element `algebraMap R S t` is central, so
evaluating polynomials with coefficients in `S` at it is a ring homomorphism `S[X] →+* S`. Over a
noncommutative ring evaluation at an arbitrary point is not multiplicative, so Mathlib's
`Polynomial.evalRingHom` is only available over commutative rings.

The value at `algebraMap R S t` expands as a sum of the coefficients of `p` weighted by the powers
of `t`. The algebra homomorphism `Polynomial.evalAlgebraMapAlgHom` gives the same evaluation.
The algebra endomorphism `Polynomial.rescale` replaces the indeterminate by a scalar multiple.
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
def evalAlgebraMapAlgHom (t : 𝕜) : R[X] →ₐ[𝕜] R :=
  eval₂AlgHom (AlgHom.id 𝕜 R) (algebraMap 𝕜 R t) (fun a ↦ Algebra.commute_algebraMap_right t a)

theorem evalAlgebraMapAlgHom_apply (t : 𝕜) (p : R[X]) :
    evalAlgebraMapAlgHom t p = p.eval (algebraMap 𝕜 R t) :=
  eval₂_id

@[simp] theorem evalAlgebraMapAlgHom_C (t : 𝕜) (x : R) : evalAlgebraMapAlgHom t (C x) = x := by
  rw [evalAlgebraMapAlgHom_apply, eval_C]

@[simp] theorem evalAlgebraMapAlgHom_X (t : 𝕜) :
    evalAlgebraMapAlgHom t (X : R[X]) = algebraMap 𝕜 R t := by
  rw [evalAlgebraMapAlgHom_apply, eval_X]

/-- Evaluation at `t` after rescaling by `s` is evaluation at `s * t`. -/
@[simp] theorem evalAlgebraMapAlgHom_rescale (s t : 𝕜) (p : R[X]) :
    evalAlgebraMapAlgHom t (rescale s p) = evalAlgebraMapAlgHom (s * t) p := by
  have he : (evalAlgebraMapAlgHom t).comp (rescale s) =
      (evalAlgebraMapAlgHom (s * t) : R[X] →ₐ[𝕜] R) := by
    apply Polynomial.algHom_ext'
    · ext x
      simp
    · simp [Algebra.smul_def]
  simpa only [AlgHom.comp_apply] using DFunLike.congr_fun he p

end

end Polynomial
