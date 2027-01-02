/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.FundamentalGroup
public import TauCeti.Algebra.AlgebraicGroup.SimplyConnected.Basic
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.AbsoluteRootData
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Semisimple.Basic
import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.SimplyConnected

/-!
# The symplectic group is simply connected

Over a field of characteristic zero, every central isogeny from a semisimple group to `Sp₂ₘ` is an
isomorphism, because the coroots span the cocharacter lattice of the diagonal torus.

## Main results

* `TauCeti.Symplectic.simplyConnectedSemisimpleCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra`:
  `Sp₂ₘ` is simply connected.

## References

* J. S. Milne, *Algebraic Groups* (2017), §21.4.
-/

public section

open CategoryTheory

namespace TauCeti.Symplectic

universe u

/-- The algebraic fundamental group of `Sp₂ₘ` is trivial. -/
instance subsingleton_fundamentalGroup_absoluteRootData (k : Type u) [Field k] (m : ℕ) :
    Subsingleton (absoluteRootData k m).fundamentalGroup :=
  Submodule.Quotient.subsingleton_iff.mpr <| by
    rw [rootDatum_absoluteRootData, corootSpan_diagonalRootDatum_eq_top]

/-- **The group `Sp₂ₘ` is simply connected** over a field of characteristic zero. -/
theorem simplyConnectedSemisimpleCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra
    (k : Type u) [Field k] [CharZero k] (m : ℕ) : simplyConnectedSemisimpleCommHopfAlgProperty k
      ⟨finiteTypeCoordinateHopfAlgebra k m,
        semisimpleCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra k m⟩ := by
  simp only [finiteTypeCoordinateHopfAlgebra_eq_of]
  exact (absoluteRootData k m).simplyConnected_of_subsingleton_fundamentalGroup

end TauCeti.Symplectic
