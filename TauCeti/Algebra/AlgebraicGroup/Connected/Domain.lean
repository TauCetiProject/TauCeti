/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Connected.Irreducible
import Mathlib.RingTheory.Spectrum.Prime.Topology
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero

/-!
# Connected finite-type Hopf algebras in characteristic zero are domains

Let `H` be a finite-type commutative Hopf algebra over a field `k` of characteristic zero. If the
prime spectrum of `H` is connected, then `H` is an integral domain: connectedness makes `Spec H`
irreducible (`CommHopfAlgCat.irreducibleSpace_primeSpectrum_of_connectedSpace`), while Cartier's
theorem (`TauCeti.HopfAlgebra.isReduced_of_charZero`) makes `H` reduced, so the nilradical `(⊥)`
is prime.

## Main declarations

* `TauCeti.HopfAlgebra.isDomain_of_connectedSpace`: a connected finite-type commutative Hopf
  algebra over a characteristic-zero field is an integral domain.
-/

public section

namespace TauCeti.HopfAlgebra

universe u v

/-- A connected finite-type commutative Hopf algebra over a field of characteristic zero is an
integral domain. -/
theorem isDomain_of_connectedSpace (k : Type u) [Field k] [CharZero k]
    (H : Type v) [CommRing H] [_root_.HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] : IsDomain H := by
  have : IrreducibleSpace (PrimeSpectrum H) :=
    _root_.CommHopfAlgCat.irreducibleSpace_primeSpectrum_of_connectedSpace k
      (H := _root_.CommHopfAlgCat.of k H)
  have : IsReduced H := isReduced_of_charZero k H
  have hbot : (⊥ : Ideal H).IsPrime := by
    simpa using PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mp
      (inferInstance : IrreducibleSpace (PrimeSpectrum H))
  exact IsDomain.of_bot_isPrime H

end TauCeti.HopfAlgebra
