/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Laurent.RatFunc
public import TauCeti.QuantumGroups.QuantumInteger.Binomial

import TauCeti.QuantumGroups.QuantumInteger.Laurent.Binomial

/-!
# Quantum binomial coefficients at powers of the variable

Over any field the quantum binomial coefficient `[n choose r]_u` at `u ≠ 0` is the value at `u` of a
Laurent polynomial with integer coefficients. So if `u` is the image of a unit under a ring
homomorphism to the field, then `[n choose r]_u` is in the image of this homomorphism. For the
rational functions in `T` and `u = T^m` it is a Laurent polynomial in `T`.

## Main results

* `TauCeti.quantumBinomial_ratFunc_X_zpow_mem_range_laurentToRatFunc`: `[n choose r]_(T^m)` is a
  Laurent polynomial in `T`, for every integer `m`.
-/

public section

open scoped LaurentPolynomial

namespace TauCeti

/-- The quantum binomial coefficients at an integer power of `T` are Laurent polynomials in `T`. -/
theorem quantumBinomial_ratFunc_X_zpow_mem_range_laurentToRatFunc (k : Type*) [CommRing k]
    [IsDomain k] (m : ℤ) (n r : ℕ) :
    quantumBinomial ((RatFunc.X : RatFunc k) ^ m) n r ∈ (laurentToRatFunc k).range := by
  -- Instance search finds another `ℤ`-algebra structure on the rational functions than the one of a
  -- ring, which is used in `laurentEval_laurentQuantumBinomial`.
  let _ : Algebra ℤ (RatFunc k) := Ring.toIntAlgebra _
  let f := (laurentToRatFunc k).toRingHom
  let u := (LaurentPolynomial.isUnit_T (R := k) m).unit
  have hu : (Units.map (f : k[T;T⁻¹] →* RatFunc k) u : RatFunc k) = RatFunc.X ^ m :=
    laurentToRatFunc_T k m
  have h := f.map_laurentEval u (laurentQuantumBinomial n r)
  rw [laurentEval_laurentQuantumBinomial, hu] at h
  exact ⟨_, h⟩

end TauCeti
