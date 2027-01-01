/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Multiplier.Corona.Basic
public import TauCeti.Analysis.CStarAlgebra.Projection.KZero.ExponentialMap.Exact
public import TauCeti.Analysis.CStarAlgebra.Projection.KZero.IndexMap.Exact
public import TauCeti.Analysis.Matrix.GeneralLinearGroup.Unitization.Unital

/-!
# The boundary maps of the corona extension

For a C⋆-algebra `B` with multiplier algebra `𝓜(ℂ, B)`, the corona extension
`0 → B → 𝓜(ℂ, B) → 𝓜(ℂ, B) ⧸ B → 0` has two boundary maps in K-theory, the index map
`K₁(𝓜(ℂ, B) ⧸ B) → K₀(B)` and the exponential map `K₀(𝓜(ℂ, B) ⧸ B) → K₁(B)`. The index map sends
the class of an invertible multiplier to zero.

## Main declarations

* `TauCeti.CoronaAlgebra.indexMap`: the index map of the corona extension.
* `TauCeti.CoronaAlgebra.exponentialMap`: the exponential map of the corona extension.
* `TauCeti.CoronaAlgebra.indexMap_comp_map_eq_zero`,
  `TauCeti.CoronaAlgebra.exponentialMap_comp_map_eq_zero`: both vanish on the classes that come from
  `𝓜(ℂ, B)`.
* `TauCeti.CoronaAlgebra.indexMap_ofUnits_map_mk_eq_zero`: invertible multipliers have index zero.

## References

* B. Blackadar, *K-Theory for Operator Algebras*, second edition, Cambridge University Press
  (1998), Sections 8.3, 9.3 and 12.2.
* J. Roe, *Lectures on K-Theory and Operator Algebras*, Chapter 12.
-/

public section

noncomputable section

open DoubleCentralizer TwoSidedIdeal.Quotient
open scoped MultiplierAlgebra

namespace TauCeti.CoronaAlgebra

variable {B : Type*} [NonUnitalCStarAlgebra B]

/-- `K₁(𝓜(ℂ, B) ⧸ B)` is commutative. This is the general instance for submonoids, stated here
because instance search does not find it within the default limit for the corona algebra. -/
instance : CommMonoid (UnitizationKOne ℂ (CoronaAlgebra B)) :=
  SubmonoidClass.toCommMonoid _

variable (B) in
/-- The **index map of the corona extension** `0 → B → 𝓜(ℂ, B) → 𝓜(ℂ, B) ⧸ B → 0`, a homomorphism
`K₁(𝓜(ℂ, B) ⧸ B) → K₀(B)`. -/
def indexMap : Additive (UnitizationKOne ℂ (CoronaAlgebra B)) →+ UnitizationKZero ℂ B :=
  UnitizationKOne.indexMap (coeHom (𝕜 := ℂ)) (mkStarAlgHom (coeTwoSidedIdeal ℂ B)) coe_injective
    (mkStarAlgHom_surjective _) (exact_coeHom_mkStarAlgHom B)

variable (B) in
/-- The **exponential map of the corona extension** `0 → B → 𝓜(ℂ, B) → 𝓜(ℂ, B) ⧸ B → 0`, a
homomorphism `K₀(𝓜(ℂ, B) ⧸ B) → K₁(B)`. -/
def exponentialMap : UnitizationKZero ℂ (CoronaAlgebra B) →+ Additive (UnitizationKOne ℂ B) :=
  UnitizationKZero.exponentialMap (coeHom (𝕜 := ℂ)) (mkStarAlgHom (coeTwoSidedIdeal ℂ B))
    coe_injective (mkStarAlgHom_surjective _) (exact_coeHom_mkStarAlgHom B)

/-- The index map of the corona extension is the general index map
`TauCeti.UnitizationKOne.indexMap` of the exact sequence `0 → B → 𝓜(ℂ, B) → 𝓜(ℂ, B) ⧸ B → 0`. -/
theorem indexMap_def :
    indexMap B = UnitizationKOne.indexMap (coeHom (𝕜 := ℂ)) (mkStarAlgHom (coeTwoSidedIdeal ℂ B))
      coe_injective (mkStarAlgHom_surjective _) (exact_coeHom_mkStarAlgHom B) :=
  (rfl)

/-- The exponential map of the corona extension is the general exponential map
`TauCeti.UnitizationKZero.exponentialMap` of the exact sequence
`0 → B → 𝓜(ℂ, B) → 𝓜(ℂ, B) ⧸ B → 0`. -/
theorem exponentialMap_def :
    exponentialMap B = UnitizationKZero.exponentialMap (coeHom (𝕜 := ℂ))
      (mkStarAlgHom (coeTwoSidedIdeal ℂ B)) coe_injective (mkStarAlgHom_surjective _)
      (exact_coeHom_mkStarAlgHom B) :=
  (rfl)

/-- The index map of the corona extension vanishes on the classes that come from `𝓜(ℂ, B)`. -/
theorem indexMap_comp_map_eq_zero :
    (indexMap B).comp (MonoidHom.toAdditive
      (UnitizationKOne.map (mkStarAlgHom (coeTwoSidedIdeal ℂ B)))) = 0 := by
  rw [indexMap_def]
  exact UnitizationKOne.indexMap_comp_map_eq_zero _ _ _

/-- The exponential map of the corona extension vanishes on the classes that come from
`𝓜(ℂ, B)`. -/
theorem exponentialMap_comp_map_eq_zero :
    (exponentialMap B).comp (UnitizationKZero.map (mkStarAlgHom (coeTwoSidedIdeal ℂ B))) = 0 := by
  rw [exponentialMap_def]
  exact UnitizationKZero.exponentialMap_comp_map_eq_zero _ _ _

/-- The class in the corona algebra of an invertible multiplier has index zero. -/
theorem indexMap_ofUnits_map_mk_eq_zero (u : 𝓜(ℂ, B)ˣ) :
    indexMap B (.ofMul (UnitizationKOne.ofUnits ℂ _
      (Units.map (mkUnitalStarAlgHom (coeTwoSidedIdeal ℂ B)) u))) = 0 := by
  have h := DFunLike.congr_fun indexMap_comp_map_eq_zero (.ofMul (UnitizationKOne.ofUnits ℂ _ u))
  rw [AddMonoidHom.comp_apply, zero_apply, MonoidHom.toAdditive_apply_apply, toMul_ofMul] at h
  rwa [← UnitizationKOne.map_ofUnits, toNonUnitalStarAlgHom_mkUnitalStarAlgHom]

end TauCeti.CoronaAlgebra
