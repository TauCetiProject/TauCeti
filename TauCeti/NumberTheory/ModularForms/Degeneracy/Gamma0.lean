/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Degeneracy.ConjScale
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Units

/-!
# The second degeneracy homomorphism for cyclic level

For positive `d` with `d M ∣ N`, conjugation by `diag(d, 1)` gives a second map `Γ₀(N) → Γ₀(M)`
alongside the inclusion. Both induce reduction on diamond labels, so pulling a diamond character
back along either homomorphism gives the same character.
-/

public noncomputable section

open Matrix CongruenceSubgroup
open scoped MatrixGroups

namespace TauCeti

variable {d M N : ℕ}

/-- The second degeneracy homomorphism `Γ₀(N) → Γ₀(M)`, given for positive `d` by
conjugation by `diag(d, 1)`. At `d = 0` it takes the diagonal part as in `conjScaleGamma0`. -/
def gamma0Degeneracy (h : d * M ∣ N) : Gamma0 N →* Gamma0 M :=
  (conjScaleGamma0 ((dvd_mul_right d M).trans h)).codRestrict _ fun g ↦ by
    have hd := mem_Gamma0_iff_dvd.mp (Gamma0_le_Gamma0_of_dvd h g.property)
    rw [Nat.cast_mul] at hd
    rw [mem_Gamma0_iff_dvd, coe_conjScaleGamma0]
    exact Int.dvd_ediv_of_mul_dvd hd

@[simp]
theorem coe_gamma0Degeneracy (h : d * M ∣ N) (g : Gamma0 N) :
    (gamma0Degeneracy h g : SL(2, ℤ)) = conjScaleGamma0 ((dvd_mul_right d M).trans h) g :=
  (rfl)

/-- The second degeneracy homomorphism reduces the diamond label. -/
@[simp]
theorem Gamma0Map_toHomUnits_gamma0Degeneracy (h : d * M ∣ N) (g : Gamma0 N) :
    (Gamma0Map M).toHomUnits (gamma0Degeneracy h g) =
      ZMod.unitsMap ((dvd_mul_left M d).trans h) ((Gamma0Map N).toHomUnits g) := by
  rw [← Gamma0Map_toHomUnits_of_dvd _ g
    (Gamma0_le_Gamma0_of_dvd ((dvd_mul_left M d).trans h) g.property)]
  ext
  simp [Gamma0Map_apply]

end TauCeti
