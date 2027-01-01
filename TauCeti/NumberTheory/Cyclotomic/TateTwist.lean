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

Let `L / K` be an extension of fields, `p` a prime and `j` an integer. If `L` contains primitive
roots of unity of every `p`-power order, the Tate twist `ℤ_p(j)` is the module `ℤ_p` on which
`Gal(L / K)` acts by the `j`-th power of the cyclotomic character of `L`. This file shows that it is
a continuous representation on a finitely generated `ℤ_p`-module, in the sense of
`TauCeti.finiteAdicRepresentations`.

The result is stated for every `L`. If `L` lacks some of these roots of unity, Mathlib defines
`cyclotomicCharacter L p` to be trivial, so the representation is then `ℤ_p` with the trivial action
and not a Tate twist.

## Main results

* `TauCeti.finiteAdicRepresentations_cyclotomicCharacter_zpow`: the `j`-th power of
  `cyclotomicCharacter L p` is a continuous representation of `Gal(L / K)` for the `p`-adic
  topology.
-/

public section

namespace TauCeti

/-- The module `ℤ_p` with `Gal(L / K)` acting by the `j`-th power of `cyclotomicCharacter L p` is a
continuous representation for the `p`-adic topology. It is the Tate twist `ℤ_p(j)` if `L` contains
primitive roots of unity of every `p`-power order; otherwise Mathlib's character is trivial, and so
is the action. -/
theorem finiteAdicRepresentations_cyclotomicCharacter_zpow (K L : Type*) [Field K] [Field L]
    [Algebra K L] (p : ℕ) [Fact p.Prime] (j : ℤ) :
    finiteAdicRepresentations (Ideal.span {(p : ℤ_[p])}) (Rep.of (Representation.ofLinearCharacter
      (((cyclotomicCharacter L p).comp (MulSemiringAction.toRingAut Gal(L/K) L)) ^ j))) :=
  finiteAdicRepresentations_ofLinearCharacter
    (PadicInt.maximalIdeal_eq_span_p (p := p) ▸ IsLocalRing.isAdic_maximalIdeal ℤ_[p])
    (Units.continuous_val.comp ((cyclotomicCharacter.continuous p K L).zpow j))

end TauCeti
