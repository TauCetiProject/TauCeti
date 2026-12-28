/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Ideal
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.Global.Adeles.FiniteNorm

/-!
# Absolute values of Hecke characters on fractional ideals

The shift of a Hecke character determines the absolute values of its ideal character.
This extends the uniformizer formula to fractional ideals prime to the conductor.
The sign reversal between the shift and the ideal exponent comes from the reciprocal
in `NumberField.FiniteAdeleRing.absNorm_toFractionalIdeal_eq_inv_finprod_norm`.
-/

public section

open NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped nonZeroDivisors

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {K : Type*} [Field K] [NumberField K]

/-- At a local unit the finite component has absolute value one even at a ramified prime. -/
theorem norm_finiteComponent_of_valued_eq_one (χ : HeckeCharacter K)
    (v : HeightOneSpectrum (𝓞 K)) {u : (v.adicCompletion K)ˣ}
    (hu : Valued.v (u : v.adicCompletion K) = 1) :
    ‖(χ.finiteComponent v u : ℂ)‖ = 1 := by
  rw [finiteComponent_apply, norm_apply_eq_rpow_shift, IdeleClassGroup.ofAdicCompletion_apply,
    ideleClassNorm_mk, coe_ideleNorm_ofAdicCompletion]
  simp [FinitePlace.norm_adicCompletion_eq_absNorm_zpow v u.ne_zero, hu]

/-- The absolute value of the ideal character at a fractional ideal `I` prime to the
conductor is `N(I) ^ (-χ.shift)`. -/
theorem norm_idealCharacter (χ : HeckeCharacter K) (I : idealsPrimeTo χ.conductorModulus) :
    ‖(χ.idealCharacter I : ℂ)‖ =
      (FractionalIdeal.absNorm (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ).val : ℝ) ^ (-χ.shift) := by
  obtain ⟨a, rfl⟩ := toIdealsAway_surjective (K := K) _ I
  simp only [idealCharacter_apply_toIdealsAway, Units.val_mul, norm_mul,
    Units.val_inv_eq_inv_val, norm_inv, Units.coe_prod, norm_prod]
  -- The correction factors at conductor primes are values on local units.
  rw [Finset.prod_eq_one, inv_one, mul_one]
  · simp only [norm_apply_eq_rpow_shift, ideleClassNorm_mk, coe_ideleNorm_ofFiniteIdele,
      coe_toIdealsAway, NumberField.FiniteAdeleRing.absNorm_toFractionalIdeal_eq_inv_finprod_norm,
      NumberField.FiniteAdeleRing.norm_eq_finprod_of_unit, Real.rpow_neg_eq_inv_rpow, inv_inv]
  · intro v hv
    apply norm_finiteComponent_of_valued_eq_one
    simpa only [HeightOneSpectrum.coe_ideleFiniteCoord, IdeleGroup.coe_ofFiniteIdele] using
      adicOrd_eq_zero_iff.mp ((mem_finiteIdelesAway_iff _ _).mp a.property v hv)

end TauCeti.GlobalNumberFields.HeckeCharacter
