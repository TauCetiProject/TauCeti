/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Laurent.RatFunc
public import TauCeti.QuantumGroups.QuantumInteger.Laurent.Binomial

/-!
# Quantum binomial coefficients at powers of the variable

Over any field the quantum binomial coefficient `[n choose r]_u` at `u ≠ 0` is the value at `u` of a
Laurent polynomial with integer coefficients. So if `u` is the image of a unit under a ring
homomorphism to the field, then `[n choose r]_u` is in the image of this homomorphism. For the
rational functions in `T` and `u = T^m` it is a Laurent polynomial in `T`.

## Main results

* `RingHom.map_laurentEval_laurentQuantumBinomial`: a ring homomorphism `f` to a field maps the
  value of the Laurent quantum binomial coefficient at a unit `u` to `[n choose r]_(f u)`.
* `TauCeti.quantumBinomial_ratFunc_X_zpow_mem_range_laurentToRatFunc`: `[n choose r]_(T^m)` is a
  Laurent polynomial in `T`, for every integer `m`.
-/

public section

open scoped LaurentPolynomial

namespace TauCeti

/-- A ring homomorphism `f` to a field maps the value of the Laurent quantum binomial coefficient at
a unit `u` to the quantum binomial coefficient at `f u`. -/
theorem _root_.RingHom.map_laurentEval_laurentQuantumBinomial {R K : Type*} [Ring R] [Field K]
    (f : R →+* K) (u : Rˣ) (n r : ℕ) :
    f (laurentEval u (laurentQuantumBinomial n r)) = quantumBinomial (f u) n r := by
  rw [RingHom.map_laurentEval, laurentEval_laurentQuantumBinomial]
  simp

/-- The quantum binomial coefficients at an integer power of `T` are Laurent polynomials in `T`. -/
theorem quantumBinomial_ratFunc_X_zpow_mem_range_laurentToRatFunc (k : Type*) [CommRing k]
    [IsDomain k] (m : ℤ) (n r : ℕ) :
    quantumBinomial ((RatFunc.X : RatFunc k) ^ m) n r ∈ (laurentToRatFunc k).range := by
  have h := (laurentToRatFunc k).toRingHom.map_laurentEval_laurentQuantumBinomial
    (LaurentPolynomial.isUnit_T m).unit n r
  have hu : (laurentToRatFunc k).toRingHom (LaurentPolynomial.isUnit_T (R := k) m).unit =
      RatFunc.X ^ m := laurentToRatFunc_T k m
  rw [hu] at h
  exact ⟨_, h⟩

end TauCeti
