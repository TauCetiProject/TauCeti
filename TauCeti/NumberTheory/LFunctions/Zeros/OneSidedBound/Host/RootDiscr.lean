/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ConstantBound
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Host.Field
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RootDiscr

/-!
# The root discriminant of the host at the separated cutoffs

`Parameters.rootDiscr_hostField_mem_Icc_of_cutoffs`: at the separated cutoffs, the root
discriminant of the cyclotomic host lies between `x ^ 11` and `x ^ 12`. The lower bound is
`Parameters.pow_le_rootDiscr`, from the dyadic subfield, and the upper bound is
`Parameters.rootDiscr_le_pow_twelve`, from the containing rational cyclotomic field. It is used
for the archimedean scale in `OneSidedBound/JetScale/Host.lean` and for the field sizes of
admissible data in `OneSidedBound/Host/Size.lean`.

The bound follows `New.Data.rootDisc_mem_Icc` in `grh/src/New/Derivatives/Field/ChosenPlaces.lean`
of lsernau/grh-lean at `72fead1` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026
Anthropic, PBC).
-/

public section

open NumberField Real Set

namespace TauCeti.OneSidedBound.Parameters

/-- At the separated cutoffs, the root discriminant of the cyclotomic host lies between `x ^ 11`
and `x ^ 12`. The dyadic subfield gives the lower bound, and the containing rational cyclotomic
field the upper bound. -/
theorem rootDiscr_hostField_mem_Icc_of_cutoffs (P : Parameters) {vacuumBound : NNReal}
    {b x m s : ℕ} (hb : 10 ^ 12 * P.constantBound vacuumBound ≤ log (log (b : ℝ)))
    (hx : log (b : ℝ) ^ 100 ≤ (x : ℝ)) (hm : x ≤ m ^ 2) (hs : m ^ 22 ≤ 2 ^ s)
    (hdyadic : (2 : ℝ) ^ s ≤ 2 ^ 22 * (x : ℝ) ^ 11) :
    rootDiscr (P.hostField s) ∈ Icc ((x : ℝ) ^ 11) ((x : ℝ) ^ 12) :=
  ⟨P.pow_le_rootDiscr (P.isPrimitiveRoot_hostRoot s) hm hs,
    P.rootDiscr_le_pow_twelve P.baseField (P.hostField s) P.natAbs_discr_baseField
      (P.max_pow_four_le_of_cutoffs hb hx) hdyadic⟩

end TauCeti.OneSidedBound.Parameters
