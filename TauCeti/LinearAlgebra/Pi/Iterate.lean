/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Powers and polynomials of precomposition with a self-map

For a map `φ : ι → ι`, precomposition `f ↦ f ∘ φ` is the endomorphism `LinearMap.funLeft R M φ` of
the module `ι → M`. Its powers are precomposition with the iterates of `φ`, and a polynomial in it
is the corresponding linear combination of these. The shifts of sequences indexed by `ℕ` and by `ℤ`
are the cases `φ n = n + 1`.

## Main results

* `LinearMap.funLeft_pow`: `funLeft R M φ ^ i = funLeft R M φ^[i]`.
* `Polynomial.aeval_funLeft_apply`: `(p(funLeft R M φ) f) x = ∑ pᵢ • f (φ^[i] x)`.
* `Polynomial.aeval_funLeft_mul_X_apply`: the values of `(p X)(T) f` are those of `p(T) f` at `T x`.
* `Polynomial.aeval_funLeft_comp_apply`: the action of `P(T)` on the coefficients `ℓ ∘ u` of an
  equivariant map `u : α → V`.
-/

public section

/-- The `i`-th power of precomposition with `φ` is precomposition with the `i`-th iterate of `φ`. -/
theorem LinearMap.funLeft_pow (R M : Type*) {ι : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (φ : ι → ι) (i : ℕ) : funLeft R M φ ^ i = funLeft R M φ^[i] := by
  induction i with
  | zero => ext; simp [funLeft_apply]
  | succ i ih => rw [pow_succ, ih, Function.iterate_succ', funLeft_comp, Module.End.mul_eq_comp]

open Polynomial in
/-- A polynomial `p` in precomposition with `φ` sends `f` to `x ↦ ∑ pᵢ • f (φ^[i] x)`. -/
theorem Polynomial.aeval_funLeft_apply {R M ι : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] (p : R[X]) (φ : ι → ι) (f : ι → M) (x : ι) :
    aeval (LinearMap.funLeft R M φ) p f x =
      ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i • f (φ^[i] x) := by
  simp [aeval_eq_sum_range, LinearMap.funLeft_pow, LinearMap.funLeft_apply]

namespace Polynomial

variable {k M α : Type*} [CommSemiring k] [AddCommMonoid M] [Module k M]

open scoped Polynomial

/-- Multiplying a polynomial `p` by `X` evaluates the function `p(T) f` at `T x`. -/
theorem aeval_funLeft_mul_X_apply (T : α → α) (p : k[X]) (f : α → M) (x : α) :
    aeval (LinearMap.funLeft k M T) (p * X) f x = aeval (LinearMap.funLeft k M T) p f (T x) := by
  rw [mul_comm, map_mul, aeval_X, mul_apply_eq_comp, LinearMap.funLeft_apply]

/-- Let `u : α → V` be equivariant for a self-map `T` of `α` and an endomorphism `A` of `V`. Then
`P(T)` maps the function `ℓ ∘ u`, for a linear map `ℓ`, to `x ↦ ℓ (P(A) (u x))`. -/
theorem aeval_funLeft_comp_apply {V : Type*} [AddCommMonoid V] [Module k V]
    {A : Module.End k V} {T : α → α} {u : α → V} (h : ∀ x, u (T x) = A (u x)) (ℓ : V →ₗ[k] M)
    (p : k[X]) (x : α) :
    aeval (LinearMap.funLeft k M T) p (fun x ↦ ℓ (u x)) x = ℓ (aeval A p (u x)) := by
  induction p using Polynomial.induction_on generalizing x with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, aeval_funLeft_mul_X_apply, ih, h, map_mul _ _ X,
      aeval_X, mul_apply_eq_comp]

end Polynomial
