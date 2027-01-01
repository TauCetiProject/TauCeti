/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Infinitesimal.Coordinates

/-!
# Base change of coordinates relative to the unit

Let `G` be a monoid scheme over `S` and `s : T ⟶ S`. Points of the base change
`(Over.pullback s).obj G` over `t : T' ⟶ T` are points of `G` over `t ≫ s`
(`CategoryTheory.Adjunction.homMulEquivOfMonObj`); on underlying morphisms this is
postcomposition with the first projection of `G ×_S T`. The coordinates relative to the unit
for the pulled-back functions are those of the corresponding point of `G`.

## Main results

* `TauCeti.GroupScheme.unitCoordinates_baseChange`: coordinates relative to the unit for the
  pulled-back functions on the base change are those of the corresponding point of `G`.

## Provenance

This compatibility is used to base change Lie charts in
`TauCeti.GroupScheme.IsLieChart.baseChange`. The proof of `New.Variety.exists_torusModel` in
`src/Lib/Shimura/Uniformisation/ModelExists.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean) uses a Lie chart directly on the abelian
variety being uniformized; here it is obtained by base change from a family.
-/

public section

open CategoryTheory Limits AlgebraicGeometry MonObj
open scoped CategoryTheory.Obj

universe u

namespace TauCeti.GroupScheme

variable {S T : Scheme.{u}} (s : T ⟶ S) {G : Over S}

section Coordinates

variable [MonObj G]

variable {C : CommRingCat.{u}} {t : Spec C ⟶ T} {n : Type*} {U : G.left.Opens}

/-- **Base change of coordinates relative to the unit.** The coordinates relative to the unit of a
point of the base change of `G` along `s`, for the functions `z` pulled back along the first
projection, are those of the corresponding point of `G` for `z`. -/
theorem unitCoordinates_baseChange (z : n → Γ(G.left, U))
    (y : Over.mk t ⟶ (Over.pullback s).obj G) :
    unitCoordinates (G := (Over.pullback s).obj G) (U := pullback.fst G.hom s ⁻¹ᵁ U)
        (fun i ↦ (pullback.fst G.hom s).app U (z i)) y =
      unitCoordinates z (((Over.mapPullbackAdj s).homEquiv (Over.mk t) G).symm y) := by
  funext i
  rw [unitCoordinates_apply, unitCoordinates_apply, Over.mapPullbackAdj_homEquiv_symm_left,
    Scheme.Hom.sectionValue_comp, ← Over.pullback_one_left_fst, Scheme.Hom.sectionValue_comp]
  -- the last rewrite spells `s` as the component of the constant natural transformation over
  -- `(Over.map s).obj (Over.mk t)`, which is `s` by definition
  rfl

end Coordinates

end TauCeti.GroupScheme
