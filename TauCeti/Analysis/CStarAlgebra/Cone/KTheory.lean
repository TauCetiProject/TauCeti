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
`K`-groups vanish: `K₀(CA) = 0` and `K₁(CA) = 0`. Consequently the maps of the extension
`0 → SA → CA → A → 0` on `K`-theory are zero: the inclusion `SA → CA` of the suspension is
null-homotopic, and the cone quotient `CA → A` factors through the contractible cone.

## Main declarations

* `TauCeti.CStarCone.subsingleton_unitizationKZero`, `subsingleton_unitizationKOne`:
  `K₀(CA) = 0` and `K₁(CA) = 0`.
* `TauCeti.CStarSuspension.unitizationKZero_map_toCone`, `unitizationKOne_map_toCone`,
  `TauCeti.CStarCone.unitizationKZero_map_evalOne`, `unitizationKOne_map_evalOne`: the maps of the
  cone extension on `K`-theory.

## References

* Bruce Blackadar, *Operator Algebras: Theory of C*-Algebras and von Neumann Algebras*,
  II.5.5.11.
-/

public section

namespace TauCeti

namespace CStarCone

variable (A : Type*) [NonUnitalCStarAlgebra A]

/-- **`K₀` of a cone vanishes.** -/
instance subsingleton_unitizationKZero : Subsingleton (UnitizationKZero ℂ (CStarCone A)) :=
  (isContractibleCStarAlgebra A).subsingleton_unitizationKZero

/-- **`K₁` of a cone vanishes.** -/
instance subsingleton_unitizationKOne : Subsingleton (UnitizationKOne ℂ (CStarCone A)) :=
  (isContractibleCStarAlgebra A).subsingleton_unitizationKOne

/-- The cone quotient `CStarCone A → A` induces zero on `K₀`. -/
@[simp]
theorem unitizationKZero_map_evalOne : UnitizationKZero.map (evalOne (A := A)) = 0 := by
  simpa using (isContractibleCStarAlgebra A).unitizationKZero_map_comp_eq_zero (.id ℂ _) evalOne

/-- The cone quotient `CStarCone A → A` induces the trivial map on `K₁`. -/
@[simp]
theorem unitizationKOne_map_evalOne : UnitizationKOne.map (evalOne (A := A)) = 1 := by
  simpa using (isContractibleCStarAlgebra A).unitizationKOne_map_comp_eq_one (.id ℂ _) evalOne

end CStarCone

namespace CStarSuspension

variable (A : Type*) [NonUnitalCStarAlgebra A]

/-- The inclusion `SA → CA` of the suspension into the cone induces zero on `K₀`. -/
@[simp]
theorem unitizationKZero_map_toCone : UnitizationKZero.map (toCone (A := A)) = 0 :=
  toCone_homotopic_zero.unitizationKZero_map_eq_zero

/-- The inclusion `SA → CA` of the suspension into the cone induces the trivial map on `K₁`. -/
@[simp]
theorem unitizationKOne_map_toCone : UnitizationKOne.map (toCone (A := A)) = 1 :=
  toCone_homotopic_zero.unitizationKOne_map_eq_one

end CStarSuspension

end TauCeti
