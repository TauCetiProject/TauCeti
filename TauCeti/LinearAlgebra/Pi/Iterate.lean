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
