/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import TauCeti.Data.Nat.Prime.Basic
import TauCeti.NumberTheory.ArithmeticFunction.LFunction
import TauCeti.AlgebraicGeometry.EllipticCurve.LocalPolynomial.Transport
import TauCeti.AlgebraicGeometry.EllipticCurve.Weierstrass

/-!
# The local factors of an elliptic curve over `ℚ` are `p`-adic

Mathlib defines the L-function `WeierstrassCurve.LFunction` of a Weierstrass curve over a number
field as an Euler product over the height one primes `v` of the ring of integers, with the local
factor at `v` computed over the adic completion `ℚ_v` and its integers `O_v`. Over `ℚ`, local
computations are usually made over the `p`-adic numbers `ℚ_[p]` and `ℤ_[p]` instead. Mathlib
identifies the two (`Rat.HeightOneSpectrum.adicCompletion.padicEquiv` and
`Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv`, for `p` the rational prime of `v`),
but `localPolynomial` is defined through a minimal equation picked by choice, so its values over the
two models are not definitionally related.

For an elliptic curve, the local polynomial is invariant under isomorphisms of discrete valuation
rings (`WeierstrassCurve.localPolynomial_map_ringEquiv`), and this file applies that to Mathlib's
identification. The local polynomial and the local Euler factor at `v` are those over `ℤ_[p]`, and
the L-function of an elliptic curve over `ℚ` is the Euler product over the primes `p` of its
`p`-adic local factors.

## Main results

* `WeierstrassCurve.map_baseChange_adicCompletion_padicEquiv`: the base change of `E` to `ℚ_[p]` is
  the image of its base change to `ℚ_v` under Mathlib's identification `ℚ_v ≃ ℚ_[p]`.
* `WeierstrassCurve.localPolynomial_baseChange_adicCompletion`: the local polynomial of `E` over
  the completion of `ℚ` at `v` is its local polynomial over `ℚ_[p]`.
* `WeierstrassCurve.localEulerFactor_baseChange_adicCompletion`: the same for the local Euler
  factor.
* `WeierstrassCurve.LFunction_eq_eulerProduct_padic`: the L-function of an elliptic curve over `ℚ`
  is the Euler product of its local factors over `ℤ_[p]`, indexed by the primes `p`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], Appendix C.16.
-/

public section

namespace WeierstrassCurve

open IsDedekindDomain NumberField ArithmeticFunction Rat.HeightOneSpectrum

variable (E : WeierstrassCurve ℚ) (v : HeightOneSpectrum (𝓞 ℚ))

/-- The base change of `E` to `ℚ_[p]` is the image of its base change to the completion `ℚ_v`
under Mathlib's isomorphism `ℚ_v ≃ ℚ_[p]`, which is a `ℚ`-algebra map. -/
theorem map_baseChange_adicCompletion_padicEquiv :
    (E.baseChange (v.adicCompletion ℚ)).map
        ((adicCompletion.padicEquiv v : v.adicCompletion ℚ ≃+* ℚ_[primesEquiv v]) :
          v.adicCompletion ℚ →+* ℚ_[primesEquiv v]) =
      E.baseChange ℚ_[primesEquiv v] :=
  map_baseChange E (adicCompletion.padicEquiv v : v.adicCompletion ℚ →ₐ[ℚ] ℚ_[primesEquiv v])

variable [E.IsElliptic]

/-- **The local polynomial at a finite place of `ℚ` is the `p`-adic one.** For an elliptic curve `E`
over `ℚ` and a finite place `v` of `ℚ` with rational prime `p`, the local polynomial of `E` over the
completion `ℚ_v`, which is the local factor used by `WeierstrassCurve.LFunction`, is its local
polynomial over `ℚ_[p]`. -/
theorem localPolynomial_baseChange_adicCompletion :
    (E.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ) =
      (E.baseChange ℚ_[primesEquiv v]).localPolynomial ℤ_[primesEquiv v] := by
  rw [← map_baseChange_adicCompletion_padicEquiv]
  exact (localPolynomial_map_ringEquiv (adicCompletionIntegers.padicIntEquiv v).toRingEquiv
    (fun r ↦ by simp [adicCompletionIntegers.coe_padicIntEquiv_apply]) _).symm

/-- **The local Euler factor at a finite place of `ℚ` is the `p`-adic one.** For an elliptic curve
`E` over `ℚ` and a finite place `v` of `ℚ` with rational prime `p`, the local Euler factor of `E`
over the completion `ℚ_v` is its local Euler factor over `ℚ_[p]`. -/
theorem localEulerFactor_baseChange_adicCompletion :
    (E.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ) =
      (E.baseChange ℚ_[primesEquiv v]).localEulerFactor ℤ_[primesEquiv v] := by
  rw [← map_baseChange_adicCompletion_padicEquiv]
  exact (localEulerFactor_map_ringEquiv (adicCompletionIntegers.padicIntEquiv v).toRingEquiv
    (fun r ↦ by simp [adicCompletionIntegers.coe_padicIntEquiv_apply]) _).symm

/-- **The L-function of an elliptic curve over `ℚ` is a product of `p`-adic local factors.** It is
the Euler product, over the primes `p`, of the local Euler factors of `E` over `ℤ_[p]`. -/
theorem LFunction_eq_eulerProduct_padic :
    E.LFunction =
      eulerProduct fun p : Nat.Primes ↦ (E.baseChange ℚ_[p]).localEulerFactor ℤ_[p] := by
  rw [LFunction]
  simp_rw [localEulerFactor_baseChange_adicCompletion]
  exact eulerProduct_comp_equiv primesEquiv fun p : Nat.Primes ↦
    (E.baseChange ℚ_[p]).localEulerFactor ℤ_[p]

end WeierstrassCurve

end
