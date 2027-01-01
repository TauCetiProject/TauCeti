/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import TauCeti.RepresentationTheory.Continuous.FiniteAdic
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.Topology.Algebra.Ring.Compact

/-!
# The Tate twists `ℤ_p(j)` as continuous adic representations

For an extension of fields `L / K`, a prime `p` and an integer `j`, the Tate twist `ℤ_p(j)` is the
module `ℤ_p` on which `Gal(L / K)` acts by the `j`-th power of the cyclotomic character of `L`. This
file shows that it is a continuous representation on a finitely generated `ℤ_p`-module, in the sense
of `TauCeti.finiteAdicRepresentations`.

## Main results

* `TauCeti.finiteAdicRepresentations_cyclotomicCharacter_zpow`: `ℤ_p(j)` is a continuous
  representation of `Gal(L / K)` for the `p`-adic topology.
-/

public section

namespace TauCeti

/-- The Tate twist `ℤ_p(j)`, that is, `ℤ_p` with `Gal(L / K)` acting by the `j`-th power of the
cyclotomic character of `L`, is a continuous representation for the `p`-adic topology. -/
theorem finiteAdicRepresentations_cyclotomicCharacter_zpow (K L : Type*) [Field K] [Field L]
    [Algebra K L] (p : ℕ) [Fact p.Prime] (j : ℤ) :
    finiteAdicRepresentations (Ideal.span {(p : ℤ_[p])}) (Rep.of (Representation.ofLinearCharacter
      (((cyclotomicCharacter L p).comp (MulSemiringAction.toRingAut Gal(L/K) L)) ^ j))) :=
  finiteAdicRepresentations_ofLinearCharacter
    (PadicInt.maximalIdeal_eq_span_p (p := p) ▸ IsLocalRing.isAdic_maximalIdeal ℤ_[p])
    (Units.continuous_val.comp ((cyclotomicCharacter.continuous p K L).zpow j))

end TauCeti
