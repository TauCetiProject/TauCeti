/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
public import TauCeti.AlgebraicGeometry.WeilDivisor.Dedekind.Basic
import TauCeti.RingTheory.DedekindDomain.PrimesAbove

/-!
# The order of vanishing in an extension of Dedekind domains

Let `B` be a Dedekind domain integral over a Dedekind domain `A`, with fraction fields `L` and
`K`. For a height one prime `w` of `B` lying over `v = under A w`, the order of vanishing at `w`
of a nonzero element of `K` is the ramification index `e(w/v)` times its order at `v`. This is
the additive form of Mathlib's `IsDedekindDomain.HeightOneSpectrum.valuation_liesOver`, stated
for `TauCeti.AlgebraicGeometry.WeilDivisor.adicOrd`.

## Main results

* `TauCeti.AlgebraicGeometry.WeilDivisor.adicOrd_unitsMap_algebraMap`:
  `ord_w(x) = e(w/v) · ord_v(x)`.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

namespace TauCeti.AlgebraicGeometry.WeilDivisor

variable {A B : Type*} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
  [Algebra A B] [Algebra.IsIntegral A B] [Module.IsTorsionFree A B]
  (K L : Type*) [Field K] [Field L] [Algebra A K] [IsFractionRing A K] [Algebra B L]
  [IsFractionRing B L] [Algebra K L] [Algebra A L] [IsScalarTower A K L] [IsScalarTower A B L]

/-- The order of vanishing at a prime `w` of `B` of a nonzero element of `K`, viewed in `L`, is
the ramification index of `w` over `A` times its order at the prime `under A w`. -/
theorem adicOrd_unitsMap_algebraMap (x : Kˣ) (w : HeightOneSpectrum B) :
    adicOrd B L w (.ofMul (Units.map (algebraMap K L) x)) =
      w.asIdeal.ramificationIdx A * adicOrd A K (w.under A) (.ofMul x) := by
  simp [← valuation_liesOver L (w.under A) w, WithZero.log_pow]

end TauCeti.AlgebraicGeometry.WeilDivisor
