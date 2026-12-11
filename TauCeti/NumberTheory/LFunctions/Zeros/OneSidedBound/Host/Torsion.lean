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
  let E := P.hostField s
  let ι := algebraMap E ℂ
  have heven : Even (P.q₁ s) := even_iff_two_dvd.mpr (P.two_dvd_q₀.trans (P.q₀_dvd_q₁ s))
  have hlarge : 3 < P.d := (by decide : 3 < 64).trans P.sixty_four_lt_d
  have hD : Multiquadratic.oddPrimeDiscriminant P.d = -(P.d : ℤ) :=
    Multiquadratic.oddPrimeDiscriminant_of_mod_four_eq_three (by have := P.d_mod_eight; omega)
  have hx : (P.baseRoot : ℂ) ^ 2 = (Multiquadratic.oddPrimeDiscriminant P.d : ℂ) := by
    rw [P.coe_baseRoot_sq, hD]
    simp
  refine (P.isPrimitiveRoot_hostRoot s).torsionOrder_eq_of_range_subset_sup_adjoin
    ι heven P.prime_d hlarge hx ?_
  rintro _ ⟨z, rfl⟩
  rw [sup_comm, P.coe_baseRoot, ← P.baseField_eq_adjoin, IntermediateField.algebraMap_apply,
    P.coe_hostRoot, ← P.hostField_restrictScalars]
  exact (IntermediateField.mem_restrictScalars ℚ).2 z.property

end TauCeti.OneSidedBound.Parameters
