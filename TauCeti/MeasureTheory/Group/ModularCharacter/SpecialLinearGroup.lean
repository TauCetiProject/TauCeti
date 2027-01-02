/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.ModularCharacter
public import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup
import TauCeti.GroupTheory.IsPerfect
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Perfect
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.MeasureTheory.Measure.Haar.Unimodular

/-!
# The special linear group is unimodular

Let `F` be a locally compact Hausdorff field. The group `SLₙ(F)` is perfect if `F` is infinite, and
finite otherwise, so its modular character is trivial. If `F` is moreover second countable, as every
local field is, then every Haar measure on `SLₙ(F)` is right invariant and invariant under
inversion.

## Main results

* `Matrix.SpecialLinearGroup.modularCharacter_eq_one`: `SLₙ(F)` is unimodular.
* `Matrix.SpecialLinearGroup.isMulRightInvariant_of_isHaarMeasure`,
  `Matrix.SpecialLinearGroup.isInvInvariant_of_isHaarMeasure`: its Haar measures are right invariant
  and invariant under inversion.

## References

* G. B. Folland, *A Course in Abstract Harmonic Analysis*, CRC Press, 1995, §2.4.
-/

public section

open MeasureTheory Measure

open scoped NNReal

namespace Matrix.SpecialLinearGroup

variable {F ι : Type*} [Field F] [TopologicalSpace F] [IsTopologicalRing F] [LocallyCompactSpace F]
  [T2Space F] [Fintype ι] [DecidableEq ι]

/-- **The special linear group over a locally compact Hausdorff field is unimodular.** It is perfect
if the field is infinite, and finite otherwise. -/
@[simp]
theorem modularCharacter_eq_one : (modularCharacter : SpecialLinearGroup ι F →* ℝ≥0) = 1 := by
  rcases finite_or_infinite F with _ | _
  · ext g : 1
    exact TauCeti.modularCharacter_eq_one_of_mem_of_isCompact (K := ⊤) (Set.toFinite _).isCompact
      (Subgroup.mem_top g)
  · exact Subsingleton.elim _ _

variable [SecondCountableTopology F] [MeasurableSpace (SpecialLinearGroup ι F)]
  [BorelSpace (SpecialLinearGroup ι F)] (μ : Measure (SpecialLinearGroup ι F)) [μ.IsHaarMeasure]

/-- Every Haar measure on the special linear group over a second countable locally compact
Hausdorff field is right invariant. -/
instance isMulRightInvariant_of_isHaarMeasure : μ.IsMulRightInvariant :=
  isMulRightInvariant_of_modularCharacter_eq_one μ fun g ↦ by
    rw [modularCharacter_eq_one, one_apply]

/-- Every Haar measure on the special linear group over a second countable locally compact
Hausdorff field is invariant under inversion. -/
instance isInvInvariant_of_isHaarMeasure : μ.IsInvInvariant :=
  isInvInvariant_of_isMulRightInvariant μ

end Matrix.SpecialLinearGroup
