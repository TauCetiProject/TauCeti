/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Primitive
public import TauCeti.Algebra.AlgebraicGroup.Tangent.OneParameter

/-!
# Invariant vector fields on primitive elements

A primitive element `f` of a commutative bialgebra `H` is a homomorphism from the corresponding
affine monoid to the additive group `𝔾ₐ`. The left-invariant derivation `D` attached to a tangent
vector `d` at the identity differentiates `f` into a constant, the differential of `f` along `d`:

```text
D f = d(f),     D² f = 0.
```

So `f` is linear along the exponential curve of `d`, when `D` is locally nilpotent:
`f (exp (t d)) = d(f) t`.

## Main results

* `Bialgebra.IsPrimitiveElem.leftInvariantDerivation_apply`: `D f = d(f)`.
* `Bialgebra.IsPrimitiveElem.iterate_leftInvariantDerivation_eq_zero`: `Dⁿ f = 0` for `n ≥ 2`.
* `Bialgebra.IsPrimitiveElem.expPointPolynomial_apply`: `f (exp (t d)) = d(f) t` as polynomials
  in `t`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 10 and 14.
-/

public section

open Polynomial TauCeti TauCeti.Bialgebra

namespace Bialgebra.IsPrimitiveElem

variable {R H : Type*} [CommRing R] [CommRing H] [Bialgebra R H] {f : H}

/-- **An invariant vector field differentiates a primitive element into a constant**, its
differential at the identity: `D f = d(f)`. -/
theorem leftInvariantDerivation_apply (hf : IsPrimitiveElem R f)
    (d : Derivation R H (CounitAlgebra R H R)) :
    leftInvariantDerivation d f = algebraMap R H (CounitAlgebra.algEquivSelf R H R (d f)) := by
  rw [TauCeti.Bialgebra.leftInvariantDerivation_apply, hf.comul_eq_tmul_add_tmul, map_add]
  simp only [LinearMap.tensorComponent_tmul, LinearMap.comp_apply, Derivation.coeFn_coe,
    Derivation.map_one_eq_zero, map_zero, zero_smul, AlgEquiv.toLinearMap_apply, add_zero,
    Algebra.algebraMap_eq_smul_one]

/-- The second and higher iterates of an invariant vector field kill a primitive element. -/
theorem iterate_leftInvariantDerivation_eq_zero (hf : IsPrimitiveElem R f)
    (d : Derivation R H (CounitAlgebra R H R)) {n : ℕ} (hn : 2 ≤ n) :
    (leftInvariantDerivation d)^[n] f = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Function.iterate_add_apply, Function.iterate_succ_apply, Function.iterate_one,
    hf.leftInvariantDerivation_apply, Derivation.map_algebraMap, iterate_map_zero]

/-- **A primitive element is linear along an exponential curve**: `f (exp (t d)) = d(f) t`, as
polynomials in `t`. -/
theorem expPointPolynomial_apply [Algebra ℚ H] (hf : IsPrimitiveElem R f)
    (d : Derivation R H (CounitAlgebra R H R))
    (hd : ∀ h, ∃ n, (leftInvariantDerivation d)^[n] h = 0) :
    expPointPolynomial d hd f = C (CounitAlgebra.algEquivSelf R H R (d f)) * X := by
  ext n
  rw [coeff_C_mul_X]
  match n with
  | 0 => simp [coeff_expPointPolynomial, hf.counit_eq_zero]
  | 1 => rw [ite_eq_left rfl, coeff_one_expPointPolynomial]
  | n + 2 =>
    rw [ite_eq_right (by lia), coeff_expPointPolynomial,
      hf.iterate_leftInvariantDerivation_eq_zero d (by lia), smul_zero, map_zero]

end Bialgebra.IsPrimitiveElem
