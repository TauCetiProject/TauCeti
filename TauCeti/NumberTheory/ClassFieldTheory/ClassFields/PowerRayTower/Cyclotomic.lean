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
for every base modulus. For prime `p` and any base with finite part prime to `p`,
`rayTowerUnitArtin` sends this sum to `ζ ^ a + (ζ ^ a)⁻¹`, where `a` represents the residue
of the corresponding `p`-adic unit `u` modulo `p ^ n`. At base one this gives the action
of `ratRayTowerArtin p u`.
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

variable (p : ℕ) [Fact p.Prime]

/-- At every rational base prime to `p`, a local unit acts by its residue exponent on
the sum of any `pⁿ`-th root of unity and its inverse. -/
theorem rayTowerUnitArtin_apply_add_inv_of_pow_eq_one {𝔣 : Modulus ℚ}
    (hc : IsCoprime 𝔣.finitePart (Ideal.span {(p : 𝓞 ℚ)})) (n : ℕ) (u : ℤ_[p]ˣ)
    {ζ : SeparableClosure ℚ} (hζ : ζ ^ (p ^ n) = 1) :
    (rayTowerUnitArtin p hc ((LocalUnitsAt.ratLocalUnitsEquiv p).symm u)
      ⟨ζ + ζ⁻¹, add_inv_mem_rayTowerField_rat_of_pow_eq_one p n 𝔣 hζ⟩).val =
      ζ ^ (PadicInt.toZModPow n u.val).val + (ζ ^ (PadicInt.toZModPow n u.val).val)⁻¹ := by
  rw [← PadicInt.coe_unitsToZModPow_apply]
  have hr := restrictNormalHom_eq_rayClassArtinEquiv_of_dvd (spanNat_dvd_rayTowerModulus p 𝔣 n)
    (rayClassField_le_rayTowerField p 𝔣 n)
    (restrictNormalHom_rayTowerUnitArtin p hc ((LocalUnitsAt.ratLocalUnitsEquiv p).symm u) n)
  rw [← restrictNormalOfLE_eq_restrictNormalHom, restrictNormalOfLE_eq_iff] at hr
  exact (hr ⟨_, add_inv_mem_rayClassField_spanNat_rat_of_pow_eq_one hζ⟩).trans
    (rayClassArtinEquiv_spanNat_rat_apply_add_inv_of_pow_eq_one hζ _
      (ratSpanNatEquivZMod_rayTowerUnitMap p hc n u))

/-- At base one, `ratRayTowerArtin` acts on the sum of a `pⁿ`-th root of unity and its inverse
by the residue exponent. -/
theorem ratRayTowerArtin_apply_add_inv_of_pow_eq_one (n : ℕ) (u : ℤ_[p]ˣ)
    {ζ : SeparableClosure ℚ} (hζ : ζ ^ (p ^ n) = 1) :
    (ratRayTowerArtin p u
      ⟨ζ + ζ⁻¹, add_inv_mem_rayTowerField_rat_of_pow_eq_one p n (Modulus.one ℚ) hζ⟩).val =
      ζ ^ (PadicInt.toZModPow n u.val).val + (ζ ^ (PadicInt.toZModPow n u.val).val)⁻¹ := by
  rw [ratRayTowerArtin_apply]
  exact rayTowerUnitArtin_apply_add_inv_of_pow_eq_one p (Modulus.isCoprime_one_finitePart _) n u hζ

end TauCeti.ClassFieldTheory
