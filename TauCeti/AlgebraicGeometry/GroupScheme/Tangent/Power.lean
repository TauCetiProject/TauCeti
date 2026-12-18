/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.TangentSpace.SplitSquareZero

/-!
# Integer powers on first-order points of group schemes

For a group scheme over a commutative ring `K`, a point over the split square-zero extension `K ⊕ M`
reducing to the identity is a first-order point. Rescaling its square-zero coordinates by
scalars gives an additive family for the multiplication, already for monoid schemes. In
particular, raising it to the `n`th power rescales its square-zero coordinates by `(n : K)`.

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

variable {K M : Type u} [CommRing K]
  [AddCommGroup M] [Module K M] [Module Kᵐᵒᵖ M] [IsCentralScalar K M]

variable {G : Over (Spec (.of K))}

/-- Adding two linear maps on square-zero coordinates corresponds to multiplying the induced
first-order points at the identity. This only uses the unit axioms, so it holds for monoid
schemes. -/
lemma tangentTestMap_comp_mul [MonObj G] {N : Type u} [AddCommGroup N] [Module K N]
    [Module Kᵐᵒᵖ N] [IsCentralScalar K N] (x : tangentTest K M ⟶ G)
    (hx : tangentTestReduction K M ≫ x = 1) (a b : M →ₗ[K] N) :
    (tangentTestMap a ≫ x) * (tangentTestMap b ≫ x) = tangentTestMap (a + b) ≫ x := by
  have hdiag :
      (tangentTestMap (LinearMap.inl K M M) ≫ x) *
        (tangentTestMap (LinearMap.inr K M M) ≫ x) =
      tangentTestMap ((LinearMap.id : M →ₗ[K] M).prod LinearMap.id) ≫ x := by
    apply tangentTest_hom_ext
    · simp [MonObj.comp_mul, hx, MonObj.comp_one]
    · simp [MonObj.comp_mul, hx, MonObj.comp_one]
  let p := a.coprod b
  have hp : p.comp ((LinearMap.id : M →ₗ[K] M).prod LinearMap.id) = a + b := by
    ext m
    simp [p]
  have h := congrArg (fun y ↦ tangentTestMap p ≫ y) hdiag
  have hinl : p ∘ₗ LinearMap.inl K M M = a := LinearMap.coprod_inl _ _
  have hinr : p ∘ₗ LinearMap.inr K M M = b := LinearMap.coprod_inr _ _
  simpa [MonObj.comp_mul, hp, hinl, hinr] using h

variable [GrpObj G]

/-- Raising a first-order point of a group scheme to an integer power rescales its square-zero
coordinates by the image of that integer in the base ring. -/
theorem zpow_tangentTest (x : tangentTest K M ⟶ G)
    (hx : tangentTestReduction K M ≫ x = 1) (n : ℤ) :
    x ^ n = tangentTestMap ((n : K) • (LinearMap.id : M →ₗ[K] M)) ≫ x := by
  let scale : Multiplicative K →* (tangentTest K M ⟶ G) :=
    { toFun := fun a ↦ tangentTestMap (a.toAdd • (LinearMap.id : M →ₗ[K] M)) ≫ x
      map_one' := by simp [hx, MonObj.comp_one]
      map_mul' := fun a b ↦ by
        simpa [add_smul] using (tangentTestMap_comp_mul x hx
          (a.toAdd • LinearMap.id) (b.toAdd • LinearMap.id)).symm }
  have hscale : scale (Multiplicative.ofAdd (1 : K)) = x := by
    dsimp [scale]
    simp
  rw [← hscale, ← map_zpow]
  simp [scale]

/-- An integer that vanishes in the base ring kills every first-order point at the identity. -/
theorem zpow_eq_one_of_tangentTestReduction_comp_eq_one (x : tangentTest K M ⟶ G)
    (hx : tangentTestReduction K M ≫ x = 1) {n : ℤ} (hn : (n : K) = 0) :
    x ^ n = 1 := by
  rw [zpow_tangentTest x hx, hn, zero_smul, tangentTestMap_zero, Category.assoc, hx,
    MonObj.comp_one]

/-- A first-order point at the identity whose `n`-th power is trivial is itself trivial, whenever
`n` is a unit in the base ring. -/
theorem eq_one_of_zpow_eq_one_of_tangentTestReduction_comp_eq_one (x : tangentTest K M ⟶ G)
    (hx : tangentTestReduction K M ≫ x = 1) {n : ℤ} (hn : IsUnit (n : K)) (hxn : x ^ n = 1) :
    x = 1 := by
  obtain ⟨u, hu⟩ := hn
  have hmul : (((u⁻¹ : Kˣ) : K) • (LinearMap.id : M →ₗ[K] M)).comp
      ((n : K) • (LinearMap.id : M →ₗ[K] M)) = LinearMap.id := by
    ext m
    simp [← hu, smul_smul]
  calc
    x = tangentTestMap (LinearMap.id : M →ₗ[K] M) ≫ x := by simp
    _ = tangentTestMap (((u⁻¹ : Kˣ) : K) • (LinearMap.id : M →ₗ[K] M)) ≫
        tangentTestMap ((n : K) • (LinearMap.id : M →ₗ[K] M)) ≫ x := by
      rw [← Category.assoc, tangentTestMap_comp, hmul]
    _ = tangentTestMap (((u⁻¹ : Kˣ) : K) • (LinearMap.id : M →ₗ[K] M)) ≫ x ^ n := by
      rw [zpow_tangentTest x hx n]
    _ = 1 := by rw [hxn, MonObj.comp_one]

/-- A first-order point at the identity whose `n`-th natural power is trivial is itself trivial,
whenever `n` is a unit in the base ring. -/
theorem eq_one_of_pow_eq_one_of_tangentTestReduction_comp_eq_one (x : tangentTest K M ⟶ G)
    (hx : tangentTestReduction K M ≫ x = 1) {n : ℕ} (hn : IsUnit (n : K)) (hxn : x ^ n = 1) :
    x = 1 :=
  eq_one_of_zpow_eq_one_of_tangentTestReduction_comp_eq_one x hx (n := (n : ℤ))
    (by simpa using hn) (by simpa using hxn)

end

end TauCeti.GroupScheme
