/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Smooth.Fiberwise
public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Algebra.AlgebraicGroup.Torus.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.Torus.Splitting

/-!
# Tori over a ring

A torus over a commutative ring `R` is a smooth affine group scheme over `R` whose geometric fibres
are tori, that is, an affine group with the property
`smoothFiberwiseCommHopfAlgPropertyOver torusCommHopfAlgProperty R`. This file deduces properties of
the group from its geometric fibres.

## Main results

* `TauCeti.smoothFiberwiseCommHopfAlgPropertyOver.torus_fiber`: all fibres of a torus over `R` are
  tori, also over fields that are not algebraically closed.
* `TauCeti.smoothFiberwiseCommHopfAlgPropertyOver.isCocomm_of_torus`: a torus over an integral
  domain is commutative.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Definition 3.1.1.
-/

public section

open TensorProduct

universe u

namespace TauCeti.smoothFiberwiseCommHopfAlgPropertyOver

variable {R : Type u} [CommRing R] {Q : FiniteTypeCommHopfAlgCat.{u, u} R}
  (hQ : smoothFiberwiseCommHopfAlgPropertyOver torusCommHopfAlgProperty R Q)

include hQ

/-- The fibre of a torus over `R` at any field `k` is a torus over `k`, which need not be split. -/
theorem torus_fiber (k : Type u) [Field k] [Algebra R k] :
    torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.baseChange (K := k) Q) :=
  .of_torus_baseChange k (AlgebraicClosure k) _ <|
    (hQ.baseChange k).geometricFiber (AlgebraicClosure k)

/-- A torus over an integral domain is commutative: its coordinate algebra is cocommutative. -/
theorem isCocomm_of_torus [IsDomain R] : Coalgebra.IsCocomm R Q := by
  have := hQ.smooth
  have : Coalgebra.IsCocomm (FractionRing R) (FractionRing R ⊗[R] Q) :=
    torusCommHopfAlgProperty.isCocomm _ _ (hQ.torus_fiber (FractionRing R))
  exact Coalgebra.IsCocomm.of_baseChange_of_flat (K := FractionRing R)

end TauCeti.smoothFiberwiseCommHopfAlgPropertyOver
