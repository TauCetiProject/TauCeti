/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.Scheme.Connected.Component
import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
import TauCeti.RingTheory.Etale.Normal
import TauCeti.RingTheory.MvPolynomial.IntegrallyClosed

/-!
# Schemes smooth over a normal scheme are normal

A scheme smooth over a normal scheme is normal (Stacks, Lemma 10.163.9 (033C)): locally a smooth
morphism is an étale morphism to an affine space, and both polynomial rings and étale algebras over
a normal ring are normal.

The connected components of a locally Noetherian normal scheme are integral open subschemes, so
that a scheme smooth over a locally Noetherian normal scheme is covered by integral opens.

## Main results

* `RingHom.IsStandardSmooth.forall_isDomain_and_isIntegrallyClosed`: a standard
  smooth algebra over a normal ring is normal.
* `TauCeti.AlgebraicGeometry.IsNormalScheme.of_smooth`: a scheme smooth over a normal scheme is
  normal.
* `TauCeti.AlgebraicGeometry.IsNormalScheme.isIntegral_connectedComponentOpen`: connected
  components of locally Noetherian normal schemes are integral.
-/

public section

universe u

/-- A standard smooth algebra over a normal ring (one whose localizations at primes are integrally
closed domains) is normal. The standard smooth case of Stacks, Lemma 10.163.9 (033C). -/
@[stacks 033C "standard smooth case"]
theorem RingHom.IsStandardSmooth.forall_isDomain_and_isIntegrallyClosed {R S : Type*} [CommRing R]
    [CommRing S] {f : R →+* S} (hf : f.IsStandardSmooth)
    (hR : ∀ (p : Ideal R) [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p))
    (q : Ideal S) [q.IsPrime] :
    IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q) := by
  obtain ⟨n, g, -, hg⟩ := hf.exists_etale_mvPolynomial
  let := g.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin n) R) S := hg
  exact TauCeti.Algebra.Etale.forall_isDomain_and_isIntegrallyClosed (A := MvPolynomial (Fin n) R)
    (fun Q _ ↦ TauCeti.MvPolynomial.forall_isDomain_and_isIntegrallyClosed hR Q) q

namespace TauCeti.AlgebraicGeometry.IsNormalScheme

open _root_.AlgebraicGeometry

variable {X Y : Scheme.{u}}

/-- **A scheme smooth over a normal scheme is normal.** Stacks, Lemma 10.163.9 (033C). -/
@[stacks 033C "for schemes"]
theorem of_smooth (f : X ⟶ Y) [Smooth f] [IsNormalScheme Y] : IsNormalScheme X := by
  refine isNormalScheme_iff_forall_exists_affineOpens.mpr fun x ↦ ?_
  obtain ⟨U, hU, V, hV, hx, e, hf⟩ := Smooth.exists_isStandardSmooth f x
  refine ⟨⟨V, hV⟩, hx, (isNormalScheme_Spec_iff_forall_localization _).mpr ?_⟩
  exact hf.forall_isDomain_and_isIntegrallyClosed <|
    (isNormalScheme_Spec_iff_forall_localization _).mp <|
      isNormalScheme_iff_forall_affineOpens.mp ‹_› ⟨U, hU⟩

/-- The connected components of a locally Noetherian normal scheme are integral. -/
instance isIntegral_connectedComponentOpen [IsLocallyNoetherian X] [IsNormalScheme X] (x : X) :
    IsIntegral (X.connectedComponentOpen x) := by
  have : IrreducibleSpace (X.connectedComponentOpen x) :=
    irreducibleSpace_of_connected_of_isDomain_stalk _ fun _ ↦ inferInstance
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end TauCeti.AlgebraicGeometry.IsNormalScheme
