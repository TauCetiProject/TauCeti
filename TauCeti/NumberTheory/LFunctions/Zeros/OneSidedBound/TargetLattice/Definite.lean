/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.FreeLevel
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.TargetLattice
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.DefiniteQuotient

/-!
# Classes and stabilisers of the level of a chain on a definite space

Let `D` be admissible data and `V` a definite framed hermitian space. At every `m`-fold twist `ξ`
the level `D.chainLevel blocks ξ` of a chain of lifts has finitely many classes, and every class
stabiliser is trivial, since the elements of the level reduce to the identity at the auxiliary
places. Hence the class inner product on the forms of that level, which defines
`D.chainTargetLattice`, is the unweighted sum over the classes of the pointwise inner products:
`TauCeti.FramedHermitianSpace.levelClassInnerProductSpace_inner_eq_doubleCosetClassSum` applies with
its stabiliser hypothesis discharged by `simp`.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.finite_quotient_chainLevel`: the level of a chain has
  finitely many classes.
* `TauCeti.OneSidedBound.AdmissibleData.mackeySubgroup_chainLevel_eq_bot`: its class stabilisers
  are trivial.

## References

* `New.Data.classAut_lastResidueLevel_eq_bot` in `New/Reduction/IntegralTargetForms.lean` of
  [lsernau/grh-lean][short-proof] (Apache 2.0, Copyright 2026 Anthropic, PBC).

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src
-/

public section
noncomputable section

open NumberField TauCeti.GlobalNumberFields
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "E" => P.hostField (22 * D.e)

variable [IsCMField (P.hostField (22 * D.e))]

local notation "Twists" => MFoldTwist (P.hostField (22 * D.e)) (D.p₀ * D.p₁ * D.N) (2 ^ D.e)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (V : FramedHermitianSpace (P.hostField (22 * D.e)) (1 : ι → ℤˣ)) (blocks : ι → ℕ)

local notation "Classes[" ξ "]" => DoubleCoset.Quotient
  (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι))
  (D.chainLevel blocks ξ : Set (finiteAdelicUnitaryGroup E ι))

/-- On a definite space, the level of a chain has finitely many classes. -/
instance finite_quotient_chainLevel (ξ : Twists) : Finite Classes[ξ] :=
  ((ThetaLift.isUnitaryLevel_lastLevel _ _ blocks).hasFiniteType_finiteRationalPoints
    V).finite_doubleCoset

/-- On a definite space, every class stabiliser of the level of a chain is trivial: the elements
of the level reduce to the identity at the auxiliary places. -/
@[simp] theorem mackeySubgroup_chainLevel_eq_bot (ξ : Twists) (g : finiteAdelicUnitaryGroup E ι) :
    mackeySubgroup g (D.chainLevel blocks ξ) V.finiteRationalPoints = ⊥ :=
  D.mackeySubgroup_lastLevel_eq_bot V ξ.modulus blocks g

end TauCeti.OneSidedBound.AdmissibleData
