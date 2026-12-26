/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.RingTheory.PowerSeries.Weierstrass.CyclotomicAway

import TauCeti.NumberTheory.Cyclotomic.Basic
import TauCeti.NumberTheory.Cyclotomic.Irreducible
import TauCeti.NumberTheory.Padics.FractionField

/-!
# Inverting `X` in `ℤ_p⟦X⟧ ⧸ ((1 + X) ^ p - 1)` gives `ℚ_p(ζ_p)`

For a prime `p`, the ring `ℤ_p⟦X⟧ ⧸ ((1 + X) ^ p - 1)` is the completed group ring of the cyclic
group of order `p` over `ℤ_p`. It is also the degree-zero `p`-complete complex K-theory
`KU⁰(BC_p)`, with `X` the Euler class `[L] - 1` of a faithful complex line bundle `L`, and the
coefficient ring of the Tate construction of `KU` with trivial `C_p`-action is obtained from it
by inverting `X`. This file identifies the result with the cyclotomic field `ℚ_p(ζ_p)`, the class
of `X` going to `ζ_p - 1` (`TauCeti.awayQuotientEquivCyclotomicField`). In
particular it is a field, so it is nonzero, and its degree over `ℚ_p` is `p - 1`. For `p = 2`
the relation reads `X (2 + X) = 0`, so `X = -2` after inverting `X`, and the result is `ℚ_2`.

This is the case `O = ℤ_p`, `K = ℚ_p` of
`TauCeti.awayQuotientEquivAdjoinRootCyclotomic`, combined with the irreducibility of
`Φ_p` over `ℚ_p` (`TauCeti.irreducible_cyclotomic_prime_pow_ratPadic`), which identifies
`ℚ_p[X] ⧸ (Φ_p)` with `ℚ_p(ζ_p)` (`IsPrimitiveRoot.adjoinRootCyclotomicEquiv`).

## Main definitions

* `TauCeti.awayQuotientEquivCyclotomicField`: the isomorphism
  `(ℤ_p⟦X⟧ ⧸ ((1 + X) ^ p - 1))[1/X] ≃ₐ[ℤ_p] ℚ_p(ζ_p)`.

## References

* J. P. C. Greenlees and H. Sadofsky, *The Tate spectrum of `v_n`-periodic complex oriented
  theories*, Math. Z. 222 (1996), Corollary 2.4.
-/

public section

noncomputable section

open Polynomial

namespace TauCeti

variable (p : ℕ) [Fact p.Prime]

/-- **Inverting `X` in `ℤ_p⟦X⟧ ⧸ ((1 + X) ^ p - 1)` gives the cyclotomic field `ℚ_p(ζ_p)`**, the
class of `X` corresponding to `ζ_p - 1`. -/
def awayQuotientEquivCyclotomicField :
    Localization.Away (Ideal.Quotient.mk (Ideal.span {((1 + PowerSeries.X) ^ p - 1 :
      PowerSeries ℤ_[p])}) PowerSeries.X) ≃ₐ[ℤ_[p]] CyclotomicField p ℚ_[p] :=
  (awayQuotientEquivAdjoinRootCyclotomic p ℚ_[p]
    (by simp [PadicInt.maximalIdeal_eq_span_p] :
      (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p])).trans
    (((IsCyclotomicExtension.zeta_spec p ℚ_[p] (CyclotomicField p ℚ_[p])).adjoinRootCyclotomicEquiv
      ℚ_[p] (by simpa using irreducible_cyclotomic_prime_pow_ratPadic p 1)).restrictScalars ℤ_[p])

/-- The isomorphism sends the class of `X` to `ζ_p - 1`. -/
@[simp]
theorem awayQuotientEquivCyclotomicField_algebraMap_mk_X :
    awayQuotientEquivCyclotomicField p (algebraMap _ _ (Ideal.Quotient.mk
      (Ideal.span {(1 + PowerSeries.X) ^ p - 1}) (PowerSeries.X : PowerSeries ℤ_[p]))) =
      IsCyclotomicExtension.zeta p ℚ_[p] (CyclotomicField p ℚ_[p]) - 1 := by
  simp [awayQuotientEquivCyclotomicField]

/-- The isomorphism sends the class of a polynomial `q` to `q(ζ_p - 1)`. By Weierstrass division
by `Φ_p(1 + X)`, every element of the localization has the form `q(X) / X ^ n` for a polynomial
`q`, so these images, together with the invertibility of `X`, determine the isomorphism. -/
@[simp]
theorem awayQuotientEquivCyclotomicField_algebraMap_mk_coe (q : ℤ_[p][X]) :
    awayQuotientEquivCyclotomicField p (algebraMap _ _ (Ideal.Quotient.mk
      (Ideal.span {(1 + PowerSeries.X) ^ p - 1}) (q : PowerSeries ℤ_[p]))) =
      aeval (IsCyclotomicExtension.zeta p ℚ_[p] (CyclotomicField p ℚ_[p]) - 1) q := by
  simp [awayQuotientEquivCyclotomicField, ← aeval_algHom_apply]

/-- The inverse isomorphism sends `ζ_p` to `1 + X`. -/
@[simp]
theorem awayQuotientEquivCyclotomicField_symm_zeta :
    (awayQuotientEquivCyclotomicField p).symm
      (IsCyclotomicExtension.zeta p ℚ_[p] (CyclotomicField p ℚ_[p])) =
      1 + algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {(1 + PowerSeries.X) ^ p - 1})
        (PowerSeries.X : PowerSeries ℤ_[p])) := by
  simp [awayQuotientEquivCyclotomicField]

end TauCeti
