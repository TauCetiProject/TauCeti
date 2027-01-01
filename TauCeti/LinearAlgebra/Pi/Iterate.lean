/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Pi

/-!
# Powers and polynomials of precomposition with a self-map

For a map `φ : ι → ι`, precomposition `f ↦ f ∘ φ` is the endomorphism `LinearMap.funLeft R M φ` of
the module `ι → M`. Its powers are precomposition with the iterates of `φ`, and a polynomial in it
is the corresponding linear combination of these. The shifts of sequences indexed by `ℕ` and by `ℤ`
are the cases `φ n = n + 1`.

## Main results

* `LinearMap.funLeft_pow`: `funLeft R M φ ^ i = funLeft R M φ^[i]`.
* `LinearMap.piMap_comp_funLeft_pow_apply`: the powers of the block monomial endomorphism
  `piMap B ∘ₗ funLeft R U π`, which precomposes with `π` and then applies `B a` at `a`.
* `Polynomial.aeval_funLeft_apply`: `(p(funLeft R M φ) f) x = ∑ pᵢ • f (φ^[i] x)`.
-/

public section

/-- The `i`-th power of precomposition with `φ` is precomposition with the `i`-th iterate of `φ`. -/
theorem LinearMap.funLeft_pow (R M : Type*) {ι : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (φ : ι → ι) (i : ℕ) : funLeft R M φ ^ i = funLeft R M φ^[i] := by
  induction i with
  | zero => ext; simp [funLeft_apply]
  | succ i ih => rw [pow_succ, ih, Function.iterate_succ', funLeft_comp, Module.End.mul_eq_comp]

/-- The powers of the block monomial endomorphism `piMap B ∘ₗ funLeft R U π`: the `k`-th power
sends `u` to the function whose value at `a` is `B a (B (π a) (⋯ B (π^[k-1] a) (u (π^[k] a))))`. -/
theorem LinearMap.piMap_comp_funLeft_pow_apply {R U α : Type*} [Semiring R] [AddCommMonoid U]
    [Module R U] (π : α → α) (B : α → Module.End R U) (k : ℕ) (u : α → U) (a : α) :
    ((piMap B ∘ₗ funLeft R U π) ^ k) u a =
      ((List.range k).map fun i ↦ B (π^[i] a)).prod (u (π^[k] a)) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', List.prod_range_succ']
    simp only [mul_apply_eq_comp, comp_apply, coe_piMap, Pi.map_apply, funLeft_apply, ih,
      Function.iterate_zero, id_eq, Function.iterate_succ_apply]

open Polynomial in
/-- A polynomial `p` in precomposition with `φ` sends `f` to `x ↦ ∑ pᵢ • f (φ^[i] x)`. -/
theorem Polynomial.aeval_funLeft_apply {R M ι : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] (p : R[X]) (φ : ι → ι) (f : ι → M) (x : ι) :
    aeval (LinearMap.funLeft R M φ) p f x =
      ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i • f (φ^[i] x) := by
  simp [aeval_eq_sum_range, LinearMap.funLeft_pow, LinearMap.funLeft_apply]
