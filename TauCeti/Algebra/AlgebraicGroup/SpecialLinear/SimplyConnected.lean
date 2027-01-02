/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.FundamentalGroup
public import TauCeti.Algebra.AlgebraicGroup.SimplyConnected.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.AbsoluteRootData
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Semisimple.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Commutative
import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.SimplyConnected
import TauCeti.Algebra.Coalgebra.Cocommutative

/-!
# The special linear group is simply connected

Over a field of characteristic zero, every central isogeny from a semisimple group to `SL_n` is an
isomorphism, because the coroots span the cocharacter lattice of the diagonal torus.

## Main results

* `TauCeti.SpecialLinear.simplyConnectedSemisimpleCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra`:
  `SL_n` is simply connected.

## References

* J. S. Milne, *Algebraic Groups* (2017), §21.4.
-/

public section

open CategoryTheory

namespace TauCeti.SpecialLinear

universe u

/-- The algebraic fundamental group of `SL_{r+1}` is trivial. -/
instance subsingleton_fundamentalGroup_absoluteRootData (k : Type u) [Field k] (r : ℕ) :
    Subsingleton (absoluteRootData k r).fundamentalGroup :=
  Submodule.Quotient.subsingleton_iff.mpr <| by
    rw [rootDatum_absoluteRootData, corootSpan_diagonalRootDatum_eq_top]

/-- **The group `SL_n` is simply connected** over a field of characteristic zero. -/
theorem simplyConnectedSemisimpleCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra
    (k : Type u) [Field k] [CharZero k] (n : ℕ) : simplyConnectedSemisimpleCommHopfAlgProperty k
      ⟨finiteTypeCoordinateHopfAlgebra k n,
        semisimpleCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra k n⟩ := by
  simp only [finiteTypeCoordinateHopfAlgebra_eq_of]
  cases n with
  | zero =>
    -- The trivial group `SL₀` is a closed subgroup of the commutative group `GL₀`.
    have : Coalgebra.IsCocomm k (coordinateHopfAlgebra k 0) :=
      TauCeti.Coalgebra.IsCocomm.of_surjective
        (CommHopfAlgCat.mkQuotient _ (definingHopfIdeal k 0)).hom
        (CommHopfAlgCat.mkQuotient_surjective _ _)
    exact simplyConnectedSemisimpleCommHopfAlgProperty_of_isCocomm _
  | succ r => exact (absoluteRootData k r).simplyConnected_of_subsingleton_fundamentalGroup

end TauCeti.SpecialLinear
