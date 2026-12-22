/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.PowerRayTower.Rational
import TauCeti.FieldTheory.IntermediateField.NormalSubfield.Basic
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RealCyclotomic.Ray

/-!
# The unit action on the real cyclotomic tower

For nonzero `p` and `ζ ^ (p ^ n) = 1`, the sum `ζ + ζ⁻¹` lies in the rational ray tower
for every base modulus. At base one and prime `p`, `ratRayTowerArtin p u` sends this
sum to `ζ ^ a + (ζ ^ a)⁻¹`, where `a` represents the residue of the `p`-adic unit `u`
modulo `p ^ n`.
-/

public section

open NumberField IntermediateField TauCeti.GlobalNumberFields

namespace TauCeti.ClassFieldTheory

variable (p : ℕ) [NeZero p] (n : ℕ) in
/-- The sum of a `pⁿ`-th root of unity and its inverse lies in every rational ray tower at `p`. -/
theorem add_inv_mem_rayTowerField_rat_of_pow_eq_one (𝔣 : Modulus ℚ)
    {ζ : SeparableClosure ℚ} (hζ : ζ ^ (p ^ n) = 1) : ζ + ζ⁻¹ ∈ rayTowerField p 𝔣 :=
  rayClassField_le_rayTowerField p 𝔣 n
    (rayClassField_mono (spanNat_dvd_rayTowerModulus p 𝔣 n)
      (add_inv_mem_rayClassField_spanNat_rat_of_pow_eq_one hζ))

variable (p : ℕ) [Fact p.Prime] (n : ℕ) in
/-- A local unit acts by its residue exponent on the sum of any `pⁿ`-th root and its inverse. -/
theorem ratRayTowerArtin_apply_add_inv_of_pow_eq_one (u : ℤ_[p]ˣ) {ζ : SeparableClosure ℚ}
    (hζ : ζ ^ (p ^ n) = 1) :
    (ratRayTowerArtin p u
      ⟨ζ + ζ⁻¹, add_inv_mem_rayTowerField_rat_of_pow_eq_one p n (Modulus.one ℚ) hζ⟩).val =
      ζ ^ (PadicInt.toZModPow n u.val).val + (ζ ^ (PadicInt.toZModPow n u.val).val)⁻¹ := by
  have d := spanNat_dvd_rayTowerModulus p (Modulus.one ℚ) n
  rw [ratRayTowerArtin_apply, ← PadicInt.coe_unitsToZModPow_apply]
  have hr := restrictNormalHom_eq_rayClassArtinEquiv_of_dvd d
    (rayClassField_le_rayTowerField p (Modulus.one ℚ) n)
    (restrictNormalHom_rayTowerUnitArtin p (Modulus.isCoprime_one_finitePart _)
      ((LocalUnitsAt.ratLocalUnitsEquiv p).symm u) n)
  rw [← restrictNormalOfLE_eq_restrictNormalHom, restrictNormalOfLE_eq_iff] at hr
  exact (hr ⟨_, add_inv_mem_rayClassField_spanNat_rat_of_pow_eq_one hζ⟩).trans
    (rayClassArtinEquiv_spanNat_rat_apply_add_inv_of_pow_eq_one hζ _
      (ratSpanNatEquivZMod_rayTowerUnitMap p n u))

end TauCeti.ClassFieldTheory
