/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
public import TauCeti.AlgebraicGeometry.WeilDivisor.Dedekind.Basic
public import TauCeti.RingTheory.DedekindDomain.RamifiedResiduePullback
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# The order of vanishing in an extension of Dedekind domains

Let `B` be a Dedekind domain integral over a Dedekind domain `A`, with fraction fields `L` and
`K`. For a height one prime `w` of `B` lying over `v = under A w`, the order of vanishing at `w`
of a nonzero element of `K` is the ramification index `e(w/v)` times its order at `v`. This is
the additive form of Mathlib's `IsDedekindDomain.HeightOneSpectrum.valuation_liesOver`, stated
for `TauCeti.AlgebraicGeometry.WeilDivisor.adicOrd`. In terms of divisors, the
ramification-weighted restriction `TauCeti.ramifiedResiduePullback` with identity residue maps
carries principal divisors of `K` to principal divisors of `L`: this is the degree-one case of
the boundary square for the localization sequences of `A` and `B`.

## Main results

* `TauCeti.AlgebraicGeometry.WeilDivisor.adicOrd_unitsMap_algebraMap`:
  `ord_w(x) = e(w/v) · ord_v(x)`.
* `TauCeti.ramifiedResiduePullback_principalDivisor`: in degree one with integer coefficients
  the ramification-weighted restriction carries principal divisors of `K` to principal divisors
  of `L`.

## References

* C. A. Weibel, *The K-book*, Remark III.6.3.1.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

variable {A B : Type*} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
  [Algebra A B] [Algebra.IsIntegral A B] [Module.IsTorsionFree A B]
  (K L : Type*) [Field K] [Field L] [Algebra A K] [IsFractionRing A K] [Algebra B L]
  [IsFractionRing B L] [Algebra K L] [Algebra A L] [IsScalarTower A K L] [IsScalarTower A B L]

namespace TauCeti.AlgebraicGeometry.WeilDivisor

/-- The order of vanishing at a prime `w` of `B` of a nonzero element of `K`, viewed in `L`, is
the ramification index of `w` over `A` times its order at the prime `under A w`. -/
theorem adicOrd_unitsMap_algebraMap (x : Kˣ) (w : HeightOneSpectrum B) :
    adicOrd B L w (.ofMul (Units.map (algebraMap K L) x)) =
      w.asIdeal.ramificationIdx A * adicOrd A K (w.under A) (.ofMul x) := by
  simp [← valuation_liesOver L (w.under A) w, WithZero.log_pow]

end TauCeti.AlgebraicGeometry.WeilDivisor

namespace TauCeti

open AlgebraicGeometry.WeilDivisor

/-- **The degree-one boundary square.** With integer coefficients and identity residue maps,
`TauCeti.ramifiedResiduePullback` carries the principal divisor of a nonzero element `x` of `K`
to the principal divisor of `x` in `L`: a uniformizer at `v` acquires order `e(w/v)` at each
prime `w` over `v`. -/
theorem ramifiedResiduePullback_principalDivisor (x : Kˣ) :
    ramifiedResiduePullback (fun _ : HeightOneSpectrum B ↦ AddMonoidHom.id ℤ)
        ((OrderSystem.ofDedekindDomain A K).principalDivisor (.ofMul x)).toDFinsupp =
      ((OrderSystem.ofDedekindDomain B L).principalDivisor
        (.ofMul (Units.map (algebraMap K L) x))).toDFinsupp := by
  ext w
  simp only [ramifiedResiduePullback_apply, Finsupp.toDFinsupp_coe, AddMonoidHom.id_apply,
    ← coeff_eq_apply, OrderSystem.coeff_principalDivisor, OrderSystem.ofDedekindDomain_ord,
    nsmul_eq_mul]
  exact (adicOrd_unitsMap_algebraMap K L x w).symm

end TauCeti
