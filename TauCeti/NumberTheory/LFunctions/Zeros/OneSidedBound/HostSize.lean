/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.CyclotomicClassNumber
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.LargeScale
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Ranks
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RootDiscr

/-!
# The root discriminant and class number of the host at admissible data

For admissible data `D` at the cutoff `x`, the cyclotomic host `E = E_{22e}` has root
discriminant between `x ^ 11` and `x ^ 12`, `AdmissibleData.rootDiscr_hostField_mem_Icc`, and
logarithmic class number at most `x ^ 30`, `AdmissibleData.log_classNumber_hostField_le`. The
lower bound comes from the dyadic subfield, `Parameters.pow_le_rootDiscr`, and both upper bounds
from the containing rational cyclotomic field of order `d * q₁ ≤ x ^ 12`.

## Provenance

The bounds follow `New.Data.log_classNumber_le` in `grh/src/New/Reduction/Data/Sizes.lean` and
`New.Data.rootDisc_mem_Icc` in `grh/src/New/Derivatives/Field/ChosenPlaces.lean` of
lsernau/grh-lean (`72fead1`), as adapted in TauCetiProject/TauCeti#50306 by sqrt-of-2.
-/

public section

open NumberField Real Set
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ}

/-- The root discriminant of the cyclotomic host of admissible data at the cutoff `x` lies
between `x ^ 11` and `x ^ 12`. -/
theorem rootDiscr_hostField_mem_Icc (D : AdmissibleData P vacuumBound x) :
    rootDiscr (P.hostField (22 * D.e)) ∈ Icc ((x : ℝ) ^ 11) ((x : ℝ) ^ 12) := by
  have hdiscr : (discr P.baseField).natAbs = P.d := by
    rw [P.discr_baseField, Int.natAbs_neg, Int.natAbs_natCast]
  refine ⟨P.pow_le_rootDiscr (P.isPrimitiveRoot_hostRoot _) D.chainLength_sq_mem.1
    (pow_mul' 2 22 D.e).ge, ?_⟩
  exact P.rootDiscr_le_pow_twelve P.baseField (P.hostField (22 * D.e)) hdiscr
    (P.max_pow_four_le_of_cutoffs D.constant_le D.log_b_pow_le)
    (by exact_mod_cast (dyadicTower_bounds D.length_mem.1 D.length_mem.2).2)

/-- The logarithmic class number of the cyclotomic host of admissible data at the cutoff `x`
is at most `x ^ 30`. -/
theorem log_classNumber_hostField_le (D : AdmissibleData P vacuumBound x) :
    log (classNumber (P.hostField (22 * D.e))) ≤ (x : ℝ) ^ 30 :=
  P.log_classNumber_hostField_le <| by
    exact_mod_cast (mul_comm (P.d : ℝ) _).symm.le.trans D.d_mul_q₁_le_pow_twelve

end TauCeti.OneSidedBound.AdmissibleData
