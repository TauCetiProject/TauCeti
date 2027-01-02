/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.Characterization
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.QuotientGroup
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Comap
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Image.Basic
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Quotient
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# Quotients of algebraic tori

An injection of coordinate Hopf algebras into that of a torus presents another torus.
In particular this applies to the image factor of any homomorphism out of a torus.
We use the characterization by geometric connectedness, geometric reducedness and
multiplicative type, and the quotient theorem for diagonalizable groups over the
algebraic closure.

A quotient of a split torus is a split torus, over any field. This needs no passage to the algebraic
closure, since a reduced connected diagonalizable group is a split torus.

## Main results

* `TauCeti.torusCommHopfAlgProperty.of_injective`: a quotient of a torus is a torus.
* `TauCeti.TorusCommHopfAlgCat.ofHopfIdeal` and `TauCeti.TorusCommHopfAlgCat.quotientMap`: a closed
  subgroup which is a torus, as an object of the category of tori, and the maps between them.
* `TauCeti.torusCommHopfAlgProperty.quotient_comap`: the image of a torus is a torus.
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

/-- **The image of a torus is a torus.** Here `f` is the coordinate map of a homomorphism
`Spec K → Spec H`, and `I` cuts out a torus of `Spec K`. -/
theorem torusCommHopfAlgProperty.quotient_comap {k : Type u} [Field k]
    {H K : FiniteTypeCommHopfAlgCat.{u, u} k}
    {I : HopfIdeal k K.obj}
    (hI : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient K I)) (f : H ⟶ K) :
    torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H (I.comap f.hom.hom)) := by
  rw [← CommHopfAlgCat.ker_comp_mkQuotient]
  exact hI.of_injective
    (ObjectProperty.homMk (CommHopfAlgCat.imageι (f.hom ≫ CommHopfAlgCat.mkQuotient K.obj I)))
    (CommHopfAlgCat.imageι_injective _)

/-- A closed subgroup which is a torus, as an object of the category of tori. -/
@[expose]
noncomputable def TorusCommHopfAlgCat.ofHopfIdeal {k : Type u} [Field k]
    {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    {I : HopfIdeal k H.obj}
    (hI : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I)) :
    TorusCommHopfAlgCat k :=
  ⟨FiniteTypeCommHopfAlgCat.quotient H I, hI⟩

/-- Let `I` and `J` cut out tori of `Spec K` and `Spec H`, and let `f` be the coordinate map of a
homomorphism `Spec K → Spec H` which maps the first torus to the second. This is the coordinate map
of the homomorphism between the tori. -/
noncomputable def TorusCommHopfAlgCat.quotientMap
    {k : Type u} [Field k] {H K : FiniteTypeCommHopfAlgCat.{u, u} k} {f : H ⟶ K}
    {J : HopfIdeal k H.obj} {I : HopfIdeal k K.obj}
    (hJ : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H J))
    (hI : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient K I))
    (h : J.map f.hom.hom ≤ I) :
    ofHopfIdeal hJ ⟶ ofHopfIdeal hI :=
  ObjectProperty.homMk (ObjectProperty.homMk (CommHopfAlgCat.quotientMap J I f.hom h))

/-- The Hopf algebra morphism underlying `quotientMap` is the one induced by `f` on the
quotients. -/
@[simp]
theorem TorusCommHopfAlgCat.hom_hom_quotientMap
    {k : Type u} [Field k] {H K : FiniteTypeCommHopfAlgCat.{u, u} k} {f : H ⟶ K}
    {J : HopfIdeal k H.obj} {I : HopfIdeal k K.obj}
    (hJ : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H J))
    (hI : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient K I))
    (h : J.map f.hom.hom ≤ I) :
    (quotientMap hJ hI h).hom.hom = CommHopfAlgCat.quotientMap J I f.hom h :=
  (rfl)

end TauCeti
