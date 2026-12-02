/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Cone.Homotopy
public import TauCeti.Analysis.CStarAlgebra.Homotopy.KTheory

/-!
# `K`-theory of cones

The cone `CStarCone A = C₀((0, 1], A)` of a C⋆-algebra `A` is contractible, so its nonunital
`K`-groups vanish: `K₀(CA) = 0` and `K₁(CA) = 0` (OperatorKTheory K2.3, cone contractibility).
Consequently every star homomorphism factoring through a cone induces zero on `K₀` and `K₁`; in
particular so does the inclusion `SA → CA` of the suspension, and the cone quotient
`CA → A` induces zero, so in the `K`-theory of the extension `0 → SA → CA → A → 0` the middle
groups vanish.

## Main declarations

* `TauCeti.CStarCone.subsingleton_unitizationKZero`, `subsingleton_unitizationKOne`:
  `K₀(CA) = 0` and `K₁(CA) = 0`.
* `TauCeti.CStarCone.unitizationKZero_map_eq_zero_of_eq_comp`,
  `unitizationKOne_map_eq_one_of_eq_comp`: star homomorphisms factoring through a cone induce zero.
* `TauCeti.CStarSuspension.unitizationKZero_map_toCone`, `unitizationKOne_map_toCone`,
  `TauCeti.CStarCone.unitizationKZero_map_evalOne`, `unitizationKOne_map_evalOne`: the maps of the
  cone extension on `K`-theory.

## References

* B. Blackadar, *K-Theory for Operator Algebras*, 2nd ed., Theorem 8.2.2 and Corollary 8.2.3.
-/

public section

namespace TauCeti

namespace CStarCone

variable (A : Type*) [NonUnitalCStarAlgebra A]

/-- **`K₀` of a cone vanishes.** -/
theorem subsingleton_unitizationKZero : Subsingleton (UnitizationKZero ℂ (CStarCone A)) :=
  (isContractibleCStarAlgebra A).subsingleton_unitizationKZero

/-- **`K₁` of a cone vanishes.** -/
theorem subsingleton_unitizationKOne : Subsingleton (UnitizationKOne ℂ (CStarCone A)) :=
  (isContractibleCStarAlgebra A).subsingleton_unitizationKOne

variable {A} {B D : Type*} [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra D]

/-- A star homomorphism factoring through the cone `CStarCone A` induces zero on `K₀`. -/
theorem unitizationKZero_map_eq_zero_of_eq_comp {φ : B →⋆ₙₐ[ℂ] D} (α : B →⋆ₙₐ[ℂ] CStarCone A)
    (β : CStarCone A →⋆ₙₐ[ℂ] D) (h : φ = β.comp α) : UnitizationKZero.map φ = 0 := by
  have := subsingleton_unitizationKZero A
  ext x
  rw [h, UnitizationKZero.map_comp, AddMonoidHom.comp_apply,
    Subsingleton.elim (UnitizationKZero.map α x) 0, map_zero, AddMonoidHom.zero_apply]

/-- A star homomorphism factoring through the cone `CStarCone A` induces the trivial map on
`K₁`. -/
theorem unitizationKOne_map_eq_one_of_eq_comp {φ : B →⋆ₙₐ[ℂ] D} (α : B →⋆ₙₐ[ℂ] CStarCone A)
    (β : CStarCone A →⋆ₙₐ[ℂ] D) (h : φ = β.comp α) : UnitizationKOne.map φ = 1 := by
  have := subsingleton_unitizationKOne A
  ext x
  rw [h, UnitizationKOne.map_comp, MonoidHom.comp_apply,
    Subsingleton.elim (UnitizationKOne.map α x) 1, map_one, MonoidHom.one_apply]

variable (A)

/-- The cone quotient `CStarCone A → A` induces zero on `K₀`. -/
theorem unitizationKZero_map_evalOne : UnitizationKZero.map (evalOne (A := A)) = 0 :=
  unitizationKZero_map_eq_zero_of_eq_comp (.id ℂ _) evalOne rfl

/-- The cone quotient `CStarCone A → A` induces the trivial map on `K₁`. -/
theorem unitizationKOne_map_evalOne : UnitizationKOne.map (evalOne (A := A)) = 1 :=
  unitizationKOne_map_eq_one_of_eq_comp (.id ℂ _) evalOne rfl

end CStarCone

namespace CStarSuspension

variable (A : Type*) [NonUnitalCStarAlgebra A]

/-- The inclusion `SA → CA` of the suspension into the cone induces zero on `K₀`. -/
theorem unitizationKZero_map_toCone : UnitizationKZero.map (toCone (A := A)) = 0 :=
  CStarCone.unitizationKZero_map_eq_zero_of_eq_comp toCone (.id ℂ _) rfl

/-- The inclusion `SA → CA` of the suspension into the cone induces the trivial map on `K₁`. -/
theorem unitizationKOne_map_toCone : UnitizationKOne.map (toCone (A := A)) = 1 :=
  CStarCone.unitizationKOne_map_eq_one_of_eq_comp toCone (.id ℂ _) rfl

end CStarSuspension

end TauCeti
