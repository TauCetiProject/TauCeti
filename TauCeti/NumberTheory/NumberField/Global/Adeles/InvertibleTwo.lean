/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfiniteAdeleRing
public import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing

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
-/

public section
noncomputable section

namespace NumberField.InfiniteAdeleRing

variable (K : Type*) [Field K] [Invertible (2 : K)]

/-- Two is invertible in the infinite adele ring of a field `K` in which two is invertible, with
inverse the image of `⅟2` in `K`. -/
instance instInvertibleTwo : Invertible (2 : InfiniteAdeleRing K) :=
  (Invertible.map (algebraMap K (InfiniteAdeleRing K)) (2 : K)).copy _ (map_ofNat _ 2).symm

end NumberField.InfiniteAdeleRing

namespace IsDedekindDomain.FiniteAdeleRing

variable (R : Type*) [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K]
  [Algebra R K] [IsFractionRing R K] [Invertible (2 : K)]

/-- Two is invertible in the finite adele ring of a Dedekind domain whose fraction field `K` has
two invertible, with inverse the image of `⅟2` in `K`. -/
instance instInvertibleTwo : Invertible (2 : FiniteAdeleRing R K) :=
  (Invertible.map (algebraMap K (FiniteAdeleRing R K)) (2 : K)).copy _ (map_ofNat _ 2).symm

end IsDedekindDomain.FiniteAdeleRing
