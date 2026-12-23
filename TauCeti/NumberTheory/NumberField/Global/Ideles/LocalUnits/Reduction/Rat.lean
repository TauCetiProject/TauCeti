/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocalUnits.Reduction.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocalUnits.Rat

/-!
# Reduction of rational local units

At the unique rational place above a prime `p`, reduction of local units
agrees with reduction of `p`-adic units modulo every power of `p`.
-/

public noncomputable section

open NumberField IsDedekindDomain

namespace TauCeti.GlobalNumberFields.LocalUnitsAt

variable (p : ℕ) [Fact p.Prime]

/-- Reduction at the unique rational place agrees with the usual reduction of
a `p`-adic unit, expressed using any integer representative. -/
theorem coe_reduction_ratLocalUnitsEquiv_symm_eq_mk (n : ℕ) (u : ℤ_[p]ˣ) {a : ℤ}
    (ha : PadicInt.toZModPow n u.val = (a : ZMod (p ^ n))) :
    (reduction ℚ p n ((ratLocalUnitsEquiv p).symm u)).val =
      Ideal.Quotient.mk _ (a : 𝓞 ℚ) := by
  rw [coe_reduction_eq_mk_iff]
  intro v
  rw [Subsingleton.elim v (ratPrimePlace p), ratLocalUnitsEquiv_symm_apply, map_intCast]
  have hd : (p : ℤ_[p]) ^ n ∣ u.val - a := by
    rw [← PadicInt.toZModPow_eq_iff_dvd_sub, map_intCast, ha]
  simpa only [map_pow, map_natCast, map_sub, map_intCast] using
    map_dvd (PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) (⟨p, Fact.out⟩ : Nat.Primes)) hd

end TauCeti.GlobalNumberFields.LocalUnitsAt
