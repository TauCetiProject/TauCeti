/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.HostField
public import TauCeti.NumberTheory.NumberField.CMField.Basic
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import TauCeti.NumberTheory.Multiquadratic.Cyclotomic.RootsOfUnity
import TauCeti.NumberTheory.NumberField.CMField.IntegralNormOne

/-!
# Relative norms of torsion in the cyclotomic host

The norm to the imaginary quadratic base kills the integral points of the norm-one torus
of the host. This makes the constant part of an infinity type trivial on those points:
the product over the embeddings over the quadratic base is a power of this relative norm.

The generator calculation is `New.Parameters.norm_zeta_eq_one` in
`New/Reduction/Data/FieldsAndPlaces.lean` of [lsernau/grh-lean][short-proof]. We use
`IsPrimitiveRoot.norm_eq_one` after the cyclotomic polynomial stays irreducible over the base.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/FieldsAndPlaces.lean
-/

public section

open IntermediateField NumberField NumberField.IsCMField TauCeti.Multiquadratic

namespace TauCeti.OneSidedBound.Parameters

/-- The cyclotomic generator has norm one to the imaginary quadratic base. -/
@[simp] theorem norm_hostRoot (P : Parameters) (s : ℕ) :
    Algebra.norm P.baseField (P.hostRoot s) = 1 := by
  have h := P.le_q₀.trans (Nat.le_of_dvd (P.q₁_pos s) (P.q₀_dvd_q₁ s))
  exact (P.isPrimitiveRoot_hostRoot s).norm_eq_one (by omega) (P.irreducible_cyclotomic_baseField s)

/-- An integral point of the norm-one torus of the cyclotomic host has relative norm one
also to the imaginary quadratic base. -/
theorem norm_eq_one_of_isIntegral_and_mul_complexConj_eq_one (P : Parameters) (s : ℕ)
    {z : P.hostField s} (hz : IsIntegral ℤ z) (hc : z * complexConj (P.hostField s) z = 1) :
    Algebra.norm P.baseField z = 1 := by
  have htor := (isOfFinOrder_iff_isIntegral_and_mul_complexConj_eq_one).2 ⟨hz, hc⟩
  let f := (P.hostField s).val
  have heven : Even (P.q₁ s) := even_iff_two_dvd.mpr (P.two_dvd_q₀.trans (P.q₀_dvd_q₁ s))
  have hd : P.d % 4 = 3 := by have := P.d_mod_eight; omega
  have hD : ((P.baseRoot : ℂ) ^ 2) = (oddPrimeDiscriminant P.d : ℂ) := by
    rw [oddPrimeDiscriminant_of_mod_four_eq_three hd]
    simpa only [map_pow, map_neg, map_natCast, Int.cast_neg, Int.cast_natCast,
      IntermediateField.algebraMap_apply] using congrArg (algebraMap P.baseField ℂ) P.baseRoot_sq
  have hfield : (P.hostField s).restrictScalars ℚ =
      ℚ⟮(P.hostRoot s : ℂ)⟯ ⊔ ℚ⟮(P.baseRoot : ℂ)⟯ := calc
    _ = P.baseField ⊔ ℚ⟮(P.hostRoot s : ℂ)⟯ := by rw [P.hostField_restrictScalars, P.coe_hostRoot]
    _ = _ := by
      rw [sup_comm]
      exact congrArg (ℚ⟮(P.hostRoot s : ℂ)⟯ ⊔ ·) (by rw [P.coe_baseRoot, P.baseField_eq_adjoin])
  have hmem : (z : ℂ) ∈ (P.hostField s).restrictScalars ℚ := z.property
  have hζ := (P.isPrimitiveRoot_hostRoot s).map_of_injective f.injective
  obtain ⟨k, _, hk⟩ := hζ.eq_pow_of_mem_sup_adjoin_of_sq_eq_oddPrimeDiscriminant
    heven P.prime_d (by have := P.sixty_four_lt_d; omega) hD (f.toMonoidHom.isOfFinOrder htor)
    (hfield ▸ hmem)
  have hz' : P.hostRoot s ^ k = z := f.injective ((map_pow f _ _).trans hk)
  rw [← hz', map_pow, norm_hostRoot, one_pow]

end TauCeti.OneSidedBound.Parameters
