/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.HostField
public import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import TauCeti.NumberTheory.Multiquadratic.Cyclotomic.RootsOfUnity
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.NumberTheory.NumberField.Units.Torsion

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
  obtain ⟨z, hz⟩ := TauCeti.NumberField.Units.exists_isPrimitiveRoot_torsionOrder (K := E)
  have hz' := hz.map_of_injective ι.injective
  have hζ := (P.isPrimitiveRoot_hostRoot s).map_of_injective ι.injective
  have heven : Even (P.q₁ s) := even_iff_two_dvd.mpr
    ((dvd_pow_self 2 (Nat.succ_ne_zero s)).trans (P.two_pow_succ_dvd_q₁ s))
  have hlarge : 3 < P.d := (by decide : 3 < 64).trans P.sixty_four_lt_d
  have hD : Multiquadratic.oddPrimeDiscriminant P.d = -(P.d : ℤ) :=
    Multiquadratic.oddPrimeDiscriminant_of_mod_four_eq_three (by have := P.d_mod_eight; omega)
  have hx : (QuadraticAlgebra.sqrtRadicand (-(P.d : ℚ))) ^ 2 =
      (Multiquadratic.oddPrimeDiscriminant P.d : ℂ) := by
    rw [hD]
    simp [sq]
  have hmem : ι z ∈ ℚ⟮ι (P.hostRoot s)⟯ ⊔
      ℚ⟮QuadraticAlgebra.sqrtRadicand (-(P.d : ℚ))⟯ := by
    rw [sup_comm, ← P.baseField_eq_adjoin, IntermediateField.algebraMap_apply,
      P.coe_hostRoot, ← P.hostField_restrictScalars]
    exact z.property
  obtain ⟨k, _, hk⟩ := hζ.eq_pow_of_mem_sup_adjoin_of_sq_eq_oddPrimeDiscriminant
    heven P.prime_d hlarge hx (hz'.isOfFinOrder (torsionOrder_ne_zero E)) hmem
  have hdvd := hz'.dvd_of_pow_eq_one (P.q₁ s) (by
    rw [← hk, pow_right_comm]
    simp [hζ.pow_eq_one])
  exact Nat.dvd_antisymm hdvd (dvd_torsionOrder_of_isPrimitiveRoot (P.isPrimitiveRoot_hostRoot s))

/-- Complex conjugation of the host inverts its chosen cyclotomic generator. -/
@[simp] theorem complexConj_hostRoot (P : Parameters) (s : ℕ) :
    complexConj (P.hostField s) (P.hostRoot s) = (P.hostRoot s)⁻¹ := by
  have hζ := P.isPrimitiveRoot_hostRoot s
  exact eq_inv_of_mul_eq_one_right
    (mul_complexConj_eq_one_of_pow_eq (NeZero.ne (P.q₁ s)) hζ.pow_eq_one (by simp))

end TauCeti.OneSidedBound.Parameters
