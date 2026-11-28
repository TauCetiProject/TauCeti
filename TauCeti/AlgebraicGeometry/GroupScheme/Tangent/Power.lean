/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.TangentSpace.SplitSquareZero

/-!
# Integer powers on first-order points of group schemes

For a group scheme over a field `K`, a point over the split square-zero extension `K ⊕ M`
reducing to the identity is a first-order point. Rescaling its square-zero coordinates by
scalars gives an additive family for the group law. In particular, raising it to the
`n`th power rescales its square-zero coordinates by `(n : K)`.

The argument uses the two unit axes of the group multiplication, as in
[Stacks Project, Tag 0BF5](https://stacks.math.columbia.edu/tag/0BF5).
-/

public section

open AlgebraicGeometry CategoryTheory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.GroupScheme

universe u

noncomputable section

variable {K M : Type u} [Field K]
  [AddCommGroup M] [Module K M] [Module Kᵐᵒᵖ M] [IsCentralScalar K M]

variable {G : Over (Spec (.of K))} [GrpObj G]

private lemma tangentTest_rescale_mul (x : tangentTest K M ⟶ G)
    (hx : tangentTestReduction K M ≫ x = 1) (a b : K) :
    (tangentTestMap (a • (LinearMap.id : M →ₗ[K] M)) ≫ x) *
      (tangentTestMap (b • (LinearMap.id : M →ₗ[K] M)) ≫ x) =
      tangentTestMap ((a + b) • (LinearMap.id : M →ₗ[K] M)) ≫ x := by
  have hzero : tangentTestMap (0 : M →ₗ[K] M) ≫ x = 1 := by
    rw [tangentTestMap_zero, Category.assoc, hx, MonObj.comp_one]
  have hdiag :
      (tangentTestMap (LinearMap.inl K M M) ≫ x) *
        (tangentTestMap (LinearMap.inr K M M) ≫ x) =
      tangentTestMap ((LinearMap.id : M →ₗ[K] M).prod LinearMap.id) ≫ x := by
    apply tangentTest_hom_ext
    · simp [MonObj.comp_mul, hzero]
    · simp [MonObj.comp_mul, hzero]
  let p := (a • (LinearMap.id : M →ₗ[K] M)).coprod (b • LinearMap.id)
  have hp : p.comp ((LinearMap.id : M →ₗ[K] M).prod LinearMap.id) = (a + b) • LinearMap.id := by
    ext m
    simp [p, add_smul]
  have h := congrArg (fun y ↦ tangentTestMap p ≫ y) hdiag
  have hinl : p ∘ₗ LinearMap.inl K M M = a • LinearMap.id := LinearMap.coprod_inl _ _
  have hinr : p ∘ₗ LinearMap.inr K M M = b • LinearMap.id := LinearMap.coprod_inr _ _
  simpa [MonObj.comp_mul, hp, hinl, hinr] using h

/-- Raising a first-order point of a group scheme to an integer power rescales its square-zero
coordinates by the image of that integer in the base field. -/
theorem zpow_tangentTest (x : tangentTest K M ⟶ G)
    (hx : tangentTestReduction K M ≫ x = 1) (n : ℤ) :
    x ^ n = tangentTestMap ((n : K) • (LinearMap.id : M →ₗ[K] M)) ≫ x := by
  let scale : Multiplicative K →* (tangentTest K M ⟶ G) :=
    { toFun := fun a ↦ tangentTestMap (a.toAdd • (LinearMap.id : M →ₗ[K] M)) ≫ x
      map_one' := by simp [tangentTestMap_zero, Category.assoc, hx, MonObj.comp_one]
      map_mul' := fun a b ↦ (tangentTest_rescale_mul x hx a.toAdd b.toAdd).symm }
  have hscale : scale (Multiplicative.ofAdd (1 : K)) = x := by
    dsimp [scale]
    simp
  rw [← hscale, ← map_zpow]
  simp [scale]

/-- An integer that vanishes in the field kills every first-order point at the identity. -/
theorem zpow_eq_one_of_tangentTestReduction_comp_eq_one (x : tangentTest K M ⟶ G)
    (hx : tangentTestReduction K M ≫ x = 1) {n : ℤ} (hn : (n : K) = 0) :
    x ^ n = 1 := by
  rw [zpow_tangentTest x hx, hn, zero_smul, tangentTestMap_zero, Category.assoc, hx,
    MonObj.comp_one]

end

end TauCeti.GroupScheme
