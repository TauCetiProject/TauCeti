/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocallyCompact
import TauCeti.Topology.Algebra.Group.Units

/-!
# Second countability of finite ideles

`TauCeti.FiniteAdeleRing.instSecondCountableTopology` establishes second countability of the
finite adele ring from finite residue fields. The units instance then uses the embedding that
records both a unit and its inverse.
-/

public section

open scoped NumberField

namespace TauCeti.FiniteAdeleRing

/-- The finite adele ring of a number field is second countable. -/
instance instSecondCountableTopology (K : Type*) [Field K] [NumberField K] :
    SecondCountableTopology (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K) := by
  have (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) : Finite (𝓞 K ⧸ v.asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  infer_instance

/-- The finite ideles of a number field are second countable for the native units topology,
induced by `u ↦ (u, u⁻¹)`, not by the inclusion into the finite adele ring alone. -/
instance instSecondCountableTopologyUnits (K : Type*) [Field K] [NumberField K] :
    SecondCountableTopology (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K)ˣ := by
  infer_instance

end TauCeti.FiniteAdeleRing
