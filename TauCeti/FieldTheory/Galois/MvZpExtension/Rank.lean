/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.MvZpExtension
import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicInt.Character

/-!
# Intrinsic rank of multivariate p-adic extensions

The cardinality of a coordinate system is determined by the topological generator rank
of the Galois group. This works across universes and includes the trivial extension,
where the prime can vary.
-/

public section

namespace TauCeti.MvZpExtension

universe u v

variable {p : ℕ} [Fact p.Prime] {ι : Type u} {K L : Type*}
    [Field K] [Field L] [Algebra K L] (E : MvZpExtension p ι K L)

include E in
/-- Two presentations of the same extension have equally many coordinates, even when
the primes and index universes are specified independently. -/
theorem lift_cardinalMk_eq {q : ℕ} [Fact q.Prime] {ι' : Type v} (E' : MvZpExtension q ι' K L) :
    Cardinal.lift.{v} (Cardinal.mk ι) = Cardinal.lift.{u} (Cardinal.mk ι') :=
  (E.galEquiv.symm.trans E'.galEquiv).lift_cardinalMk_eq_of_continuousMulEquiv_padicIntPi

end TauCeti.MvZpExtension
