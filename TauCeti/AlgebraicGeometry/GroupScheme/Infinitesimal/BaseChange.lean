/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Infinitesimal.Coordinates
public import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange

/-!
# Base change of infinitesimal points and of coordinates relative to the unit

Let `G` be a group scheme over `S` and `s : T ⟶ S`. Points of the base change
`(Over.pullback s).obj G` over `t : T' ⟶ T` are points of `G` over `t ≫ s`
(`TauCeti.GroupScheme.baseChangePointMulEquiv`); on underlying morphisms this is
postcomposition with the first projection of `G ×_S T`. This identification preserves
infinitesimal points, and the coordinates relative to the unit of a point of the base change for
the pulled-back functions are those of the corresponding point of `G`.

## Main results

* `TauCeti.GroupScheme.baseChangePointMulEquiv_mem_infinitesimalPoints_iff`: a point of the base
  change is infinitesimal for `i` exactly when the corresponding point of `G` is.
* `TauCeti.GroupScheme.unitCoordinates_baseChange`: coordinates relative to the unit for the
  pulled-back functions on the base change are those of the corresponding point of `G`.

## Provenance

These compatibilities are used to base change Lie charts in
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

variable {S T : Scheme.{u}} (s : T ⟶ S) {G : Over S} [GrpObj G]

section Infinitesimal

variable {T₀ T₁ : Scheme.{u}} {i : T₀ ⟶ T₁} {t : T₁ ⟶ T}

/-- **Base change of infinitesimal points.** A point of the base change of `G` along `s` over
`t` is infinitesimal for `i` exactly when the corresponding point of `G` over `t ≫ s` is. -/
theorem baseChangePointMulEquiv_mem_infinitesimalPoints_iff
    {y : Over.mk t ⟶ (Over.pullback s).obj G} :
    baseChangePointMulEquiv s (Grp.mk G) (Over.mk t) y ∈ infinitesimalPoints G i (t ≫ s) ↔
      y ∈ infinitesimalPoints ((Over.pullback s).obj G) i t := by
  rw [mem_infinitesimalPoints_iff_left, mem_infinitesimalPoints_iff_left,
    baseChangePointMulEquiv_grpMk_apply_left, ← baseChange_one_left_fst]
  refine ⟨fun hy ↦ pullback.hom_ext ?_ ?_, fun hy ↦ by rw [reassoc_of% hy]⟩
  · simpa only [Category.assoc] using hy
  · -- both points lie over `t`, so their second projections agree
    rw [Category.assoc, Category.assoc]
    exact (congrArg (i ≫ ·) (Over.w y)).trans (congrArg (i ≫ ·) (Over.w _)).symm

end Infinitesimal

section Coordinates

variable {C : CommRingCat.{u}} {t : Spec C ⟶ T} {n : Type*} {U : G.left.Opens}

/-- **Base change of coordinates relative to the unit.** The coordinates relative to the unit of a
point of the base change of `G` along `s`, for the functions `z` pulled back along the first
projection, are those of the corresponding point of `G` for `z`. -/
theorem unitCoordinates_baseChange (z : n → Γ(G.left, U))
    (y : Over.mk t ⟶ (Over.pullback s).obj G) :
    unitCoordinates (G := (Over.pullback s).obj G) (U := pullback.fst G.hom s ⁻¹ᵁ U)
        (fun i ↦ (pullback.fst G.hom s).app U (z i)) y =
      unitCoordinates z (baseChangePointMulEquiv s (Grp.mk G) (Over.mk t) y) := by
  funext i
  rw [unitCoordinates_apply, unitCoordinates_apply, baseChangePointMulEquiv_grpMk_apply_left,
    Scheme.Hom.sectionValue_comp, ← baseChange_one_left_fst, Scheme.Hom.sectionValue_comp]
  -- the last rewrite spells `s` as the component of the constant natural transformation over
  -- `(Over.map s).obj (Over.mk t)`, which is `s` by definition
  rfl

end Coordinates

end TauCeti.GroupScheme
