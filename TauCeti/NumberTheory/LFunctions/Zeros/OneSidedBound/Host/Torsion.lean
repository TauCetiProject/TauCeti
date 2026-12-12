/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Host.Field
public import Mathlib.NumberTheory.NumberField.Units.Basic
import TauCeti.NumberTheory.Multiquadratic.Cyclotomic.Torsion

/-!
# Torsion units of the cyclotomic host

The torsion order of the host is exactly its cyclotomic level `q₁(s)`. Thus the chosen
primitive root is a generator of the entire torsion group, not just of the roots of its
own order. This identifies the modulus for congruences on weights of norm-one characters.

The torsion computation uses the classification of finite-order elements in a quadratic
cyclotomic compositum, corresponding to `New.Parameters.exists_zeta_pow_eq` in
`grh/src/New/Reduction/Data/FieldsAndPlaces.lean` of lsernau/grh-lean (`72fead1`).
-/

public section

open IntermediateField NumberField.Units

namespace TauCeti.OneSidedBound.Parameters

/-- The group of torsion units of the cyclotomic host has cardinality `q₁(s)`. -/
@[simp] theorem torsionOrder_hostField (P : Parameters) (s : ℕ) :
    torsionOrder (P.hostField s) = P.q₁ s := by
  have hlarge : 3 < P.d := (by decide : 3 < 64).trans P.sixty_four_lt_d
  refine (P.isPrimitiveRoot_hostRoot s).torsionOrder_eq_of_range_subset_sup_adjoin
    (algebraMap (P.hostField s) ℂ) (P.even_q₁ s) P.prime_d hlarge
    P.coe_baseRoot_sq_eq_oddPrimeDiscriminant ?_
  rintro _ ⟨z, rfl⟩
  rw [IntermediateField.algebraMap_apply, ← P.hostField_restrictScalars]
  exact (IntermediateField.mem_restrictScalars ℚ).2 z.property

end TauCeti.OneSidedBound.Parameters
