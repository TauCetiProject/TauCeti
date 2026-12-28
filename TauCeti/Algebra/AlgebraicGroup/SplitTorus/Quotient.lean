/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.QuotientGroup
import TauCeti.Algebra.AlgebraicGroup.Torus.Characterization
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# Quotients of split tori

A quotient of a split torus over a field is a split torus. In coordinates: a finite-type commutative
Hopf algebra which embeds into the coordinate algebra of a split torus is itself the coordinate
algebra of a split torus. In particular the image of a homomorphism from a split torus to an affine
group is a split torus.

For tori which need not split, see `TauCeti.torusCommHopfAlgProperty.of_injective`.

## Main results

* `TauCeti.splitTorusCommHopfAlgProperty.of_injective`: a quotient of a split torus is a split
  torus.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 12.9(c).
-/

public section

open CategoryTheory

namespace TauCeti

universe u

/-- **A quotient of a split torus over a field is a split torus.** The quotient is presented by an
injective morphism of finite-type coordinate Hopf algebras. -/
theorem splitTorusCommHopfAlgProperty.of_injective {k : Type u} [Field k]
    {H K : FiniteTypeCommHopfAlgCat.{u, u} k} (hK : splitTorusCommHopfAlgProperty k K)
    (f : H ⟶ K) (hf : Function.Injective (FiniteTypeCommHopfAlgCat.toBialgHom f)) :
    splitTorusCommHopfAlgProperty k H := by
  have hf' : Function.Injective
      ((FiniteTypeCommHopfAlgCat.toBialgHom f).toAlgHom.toRingHom : H →+* K) := by
    simpa using hf
  have : IsReduced K := (hK.torus.geometricallyReduced k K).isReduced
  have : ConnectedSpace (PrimeSpectrum K) := (hK.torus.geometricallyConnected k K).connectedSpace
  have : IsReduced H := isReduced_of_injective _ hf'
  have : ConnectedSpace (PrimeSpectrum H) :=
    RingHom.connectedSpace_primeSpectrum_of_injective _ hf'
  exact .of_groupLikeSetSpan_eq_top H <| (DiagonalizableGroup.groupLikeSpannedProperty_iff k H).1 <|
    .of_injective k H K f hf hK.groupLikeSpanned

end TauCeti
