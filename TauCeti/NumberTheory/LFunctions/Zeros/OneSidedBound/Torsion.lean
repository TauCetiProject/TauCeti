/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.HostField
public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import TauCeti.NumberTheory.Multiquadratic.Cyclotomic.Torsion
import TauCeti.NumberTheory.NumberField.CMField.Basic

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

open IntermediateField NumberField NumberField.IsCMField NumberField.Units

namespace TauCeti.OneSidedBound.Parameters

/-- The group of torsion units of the cyclotomic host has cardinality `q₁(s)`. -/
@[simp] theorem torsionOrder_hostField (P : Parameters) (s : ℕ) :
    torsionOrder (P.hostField s) = P.q₁ s := by
  let E := P.hostField s
  let ι := algebraMap E ℂ
  have heven : Even (P.q₁ s) := even_iff_two_dvd.mpr
    ((dvd_pow_self 2 (Nat.succ_ne_zero s)).trans (P.two_pow_succ_dvd_q₁ s))
  have hlarge : 3 < P.d := (by decide : 3 < 64).trans P.sixty_four_lt_d
  have hD : Multiquadratic.oddPrimeDiscriminant P.d = -(P.d : ℤ) :=
    Multiquadratic.oddPrimeDiscriminant_of_mod_four_eq_three (by have := P.d_mod_eight; omega)
  have hx : (QuadraticAlgebra.sqrtRadicand (-(P.d : ℚ))) ^ 2 =
      (Multiquadratic.oddPrimeDiscriminant P.d : ℂ) := by
    rw [hD]
    simp [sq]
  refine (P.isPrimitiveRoot_hostRoot s).torsionOrder_eq_of_range_subset_sup_adjoin
    ι heven P.prime_d hlarge hx ?_
  rintro _ ⟨z, rfl⟩
  rw [sup_comm, ← P.baseField_eq_adjoin, IntermediateField.algebraMap_apply,
    P.coe_hostRoot, ← P.hostField_restrictScalars]
  exact (IntermediateField.mem_restrictScalars ℚ).2 z.property

/-- Every finite-order element of the host is a power of its chosen cyclotomic generator. -/
theorem exists_hostRoot_pow_eq_of_isOfFinOrder (P : Parameters) (s : ℕ)
    {z : P.hostField s} (hz : IsOfFinOrder z) : ∃ k < P.q₁ s, P.hostRoot s ^ k = z := by
  have : NeZero (orderOf z) := ⟨hz.orderOf_pos.ne'⟩
  have hdvd := dvd_torsionOrder_of_isPrimitiveRoot (IsPrimitiveRoot.orderOf z)
  rw [P.torsionOrder_hostField s] at hdvd
  exact (P.isPrimitiveRoot_hostRoot s).eq_pow_of_pow_eq_one (orderOf_dvd_iff_pow_eq_one.mp hdvd)

/-- Complex conjugation of the host inverts its chosen cyclotomic generator, corresponding to
`New.Parameters.star_zeta` in the upstream source cited above. -/
@[simp] theorem complexConj_hostRoot (P : Parameters) (s : ℕ) :
    complexConj (P.hostField s) (P.hostRoot s) = (P.hostRoot s)⁻¹ := by
  have hζ := P.isPrimitiveRoot_hostRoot s
  exact eq_inv_of_mul_eq_one_right
    (mul_complexConj_eq_one_of_pow_eq (NeZero.ne (P.q₁ s)) hζ.pow_eq_one (by simp))

end TauCeti.OneSidedBound.Parameters
