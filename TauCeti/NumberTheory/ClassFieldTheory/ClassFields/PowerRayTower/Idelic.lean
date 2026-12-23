/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.PowerRayTower.Limit
import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.IntegralUnits
import TauCeti.NumberTheory.NumberField.Global.Ideles.LocalUnits.Reduction.Relative

/-!
# Idelic description of the unit injection

For nonzero `p` prime to the base, reducing a tuple and applying the unit injection gives
the inverse ray class of its extension by one. With arithmetic Frobenius, the corresponding
tower automorphism restricts at each level to the inverse global Artin symbol.
-/

public noncomputable section

open NumberField IntermediateField
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.LocalUnitsAt

namespace TauCeti.ClassFieldTheory

section

variable {K : Type*} [Field K] [NumberField K] (p : ℕ) [NeZero p] {𝔣 : Modulus K}
  (hc : IsCoprime 𝔣.finitePart (Ideal.span {(p : 𝓞 K)}))

/-- The image of a local unit at level `n` is the inverse ray class of its idele. -/
theorem rayTowerUnitMap_reduction (u : LocalUnitsAt K p) (n : ℕ) :
    rayTowerUnitMap p hc n (reduction K p n u) =
      (rayClassQuotient (rayTowerModulus p 𝔣 n) (toIdele K p u))⁻¹ := by
  have d : rayTowerModulus p 𝔣 n ∣ Modulus.spanNat K (p ^ n) * 𝔣 := by rw [rayTowerModulus_def]
  rw [← classMap_rayClassQuotient d, ← map_inv, toIdele_apply,
    inv_rayClassQuotient_integralUnitIdele, unitsMap_integralAdelesToQuotient_toIntegralAdeles p hc,
    classMap_residueRayClass]
  apply rayTowerUnitMap_mk_eq_residueRayClass <;> simp

end

variable {K : Type} [Field K] [NumberField K] (p : ℕ) [NeZero p] {𝔣 : Modulus K}
  (hc : IsCoprime 𝔣.finitePart (Ideal.span {(p : 𝓞 K)}))

/-- The inverse Artin symbol in the finite Galois group. -/
theorem restrictNormalHom_rayTowerUnitInclusion_mk (u : LocalUnitsAt K p) (n : ℕ) :
    (inclusion (rayClassField_le_rayTowerField p 𝔣 n)).restrictNormalHom
        (rayTowerUnitInclusion p hc u) =
      (ideleClassArtinMap K (rayClassField (rayTowerModulus p 𝔣 n)) (toIdele K p u))⁻¹ := by
  simp only [rayTowerUnitInclusion_mk, restrictNormalHom_rayTowerUnitArtin,
    rayTowerUnitMap_reduction, map_inv, rayClassArtinEquiv_apply, rayClassArtinMap_rayClassQuotient]

/-- In the abelianization this is the inverse global Artin symbol of the unit idele. -/
theorem of_restrictNormalHom_rayTowerUnitInclusion_mk (u : LocalUnitsAt K p) (n : ℕ)
    (ι : rayClassField (rayTowerModulus p 𝔣 n) →ₐ[K] SeparableClosure K) :
    Group.Abelianization.of ((inclusion (rayClassField_le_rayTowerField p 𝔣 n)).restrictNormalHom
        (rayTowerUnitInclusion p hc u)) =
      (globalArtinMap K (rayClassField (rayTowerModulus p 𝔣 n)) ι
        (.ofMul (toIdele K p u))).toMul⁻¹ := by
  rw [restrictNormalHom_rayTowerUnitInclusion_mk, map_inv, of_ideleClassArtinMap K _ ι]

end TauCeti.ClassFieldTheory
