/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Image.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.Characterization
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.QuotientGroup
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Quotient
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# Quotients of algebraic tori

An injection of coordinate Hopf algebras into that of a torus presents another torus.
In particular the image of a homomorphism from a torus to an affine group is a torus
(`TauCeti.torusCommHopfAlgProperty.quotient_ker`).
We use the characterization by geometric connectedness, geometric reducedness and
multiplicative type, and the quotient theorem for diagonalizable groups over the
algebraic closure.

A quotient of a split torus is a split torus, over any field. This needs no passage to the algebraic
closure, since a reduced connected diagonalizable group is a split torus.

## Main results

* `TauCeti.torusCommHopfAlgProperty.of_injective`: a quotient of a torus is a torus.
* `TauCeti.torusCommHopfAlgProperty.quotient_ker`: the image of a homomorphism from a torus is a
  torus.
* `TauCeti.splitTorusCommHopfAlgProperty.of_injective`: a quotient of a split torus is a split
  torus.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 12.9(c).
-/

public section

open CategoryTheory

namespace TauCeti

universe u

/-- A quotient of a torus over a field is a torus. The quotient is presented by an
injective morphism of finite-type coordinate Hopf algebras. -/
theorem torusCommHopfAlgProperty.of_injective {k : Type u} [Field k]
    {H K : FiniteTypeCommHopfAlgCat.{u, u} k} (hK : torusCommHopfAlgProperty k K)
    (f : H ⟶ K) (hf : Function.Injective (FiniteTypeCommHopfAlgCat.toBialgHom f)) :
    torusCommHopfAlgProperty k H := by
  rw [iff_multiplicativeType_and_geometricallyConnected_and_geometricallyReduced]
  exact ⟨hK.multiplicativeType.of_injective f hf,
    geometricallyConnectedCommHopfAlgProperty.of_injective
      f.hom.hom.toAlgHom hf hK.geometricallyConnected,
    geometricallyReducedCommHopfAlgProperty.of_injective
      f.hom.hom.toAlgHom hf hK.geometricallyReduced⟩

/-- The image of a homomorphism `f` from a torus is a torus. -/
theorem torusCommHopfAlgProperty.quotient_ker {k : Type u} [Field k]
    {H T : FiniteTypeCommHopfAlgCat.{u, u} k} (hT : torusCommHopfAlgProperty k T)
    (f : H.obj ⟶ T.obj) :
    torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H (HopfIdeal.ker f.hom)) :=
  hT.of_injective (ObjectProperty.homMk (CommHopfAlgCat.imageι f))
    (CommHopfAlgCat.imageι_injective f)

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
