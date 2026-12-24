/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfiniteAdeleRing
public import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import TauCeti.Algebra.Ring.Invertible

/-!
# The inverse of two in the adeles

If two is invertible in a field `K`, it is invertible in the infinite adele ring of `K` and, for a
Dedekind domain `R` with fraction field `K`, in the finite adele ring of `R`: in both cases the
inverse is `⅟2` of `K` transported along `algebraMap`. For a number field, `⅟2` of `K` is
Mathlib's `invertibleTwo` for fields of characteristic zero.

## Main results

* `NumberField.InfiniteAdeleRing.instInvertibleTwo`: two is invertible in `InfiniteAdeleRing K`.
* `IsDedekindDomain.FiniteAdeleRing.instInvertibleTwo`: two is invertible in
  `FiniteAdeleRing R K`.
* `IsDedekindDomain.FiniteAdeleRing.invOf_two_eq_algebraMap`: `⅟2` of `FiniteAdeleRing R K` is
  the image of `⅟2` of `K`.

## Attribution

`IsDedekindDomain.FiniteAdeleRing.invOf_two_eq_algebraMap` is a step of the Fourier coefficient
computation of `integral_gaussian_fourierCoeff_eq_mul_normDensity` in
`src/Lib/SiegelWeil/OneVector/SiegelClassSum.lean` of
https://github.com/leanprover-community/riemann-hypothesis
at commit `bc0e48a9c6` (Apache 2.0), which descends from
https://github.com/lsernau/grh-lean (Copyright 2026 Anthropic, PBC).
-/

public section
noncomputable section

namespace NumberField.InfiniteAdeleRing

variable (K : Type*) [Field K] [Invertible (2 : K)]

/-- Two is invertible in the infinite adele ring of a field `K` in which two is invertible, with
inverse the image of `⅟2` in `K`. -/
instance instInvertibleTwo : Invertible (2 : InfiniteAdeleRing K) :=
  IsScalarTower.invertibleAlgebraCoeNat K (InfiniteAdeleRing K) 2

end NumberField.InfiniteAdeleRing

namespace IsDedekindDomain.FiniteAdeleRing

variable (R : Type*) [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K]
  [Algebra R K] [IsFractionRing R K] [Invertible (2 : K)]

/-- Two is invertible in the finite adele ring of a Dedekind domain whose fraction field `K` has
two invertible, with inverse the image of `⅟2` in `K`. -/
instance instInvertibleTwo : Invertible (2 : FiniteAdeleRing R K) :=
  IsScalarTower.invertibleAlgebraCoeNat K (FiniteAdeleRing R K) 2

/-- `⅟2` of the finite adele ring is the image of `⅟2` of `K`. -/
theorem invOf_two_eq_algebraMap :
    (⅟2 : FiniteAdeleRing R K) = algebraMap K (FiniteAdeleRing R K) ⅟2 :=
  invOf_eq_right_inv (TauCeti.two_mul_map_invOf_two (algebraMap K (FiniteAdeleRing R K)))

end IsDedekindDomain.FiniteAdeleRing
