/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Topology.Order.ProjIcc

/-!
# The unit cube as a model with corners

The closed unit cube `[0, 1]ⁿ ⊆ Fin n → ℝ` is a model with corners
(`TauCeti.modelWithCornersUnitCube`): it embeds by the subtype inclusion, and its inverse clamps
every coordinate to `[0, 1]` by `Set.projIcc`. Its range is convex with nonempty interior, so the
construction is `ModelWithCorners.ofConvexRange`.

As a model space, the cube is a manifold with corners whose preferred extended charts are all
the inclusion, defined on the whole closed cube
(`TauCeti.extChartAt_modelWithCornersUnitCube_source`,
`TauCeti.extChartAt_modelWithCornersUnitCube_target`). A map of the cube into a normed space is
differentiable as a map of this manifold exactly when it is differentiable within the cube
(`TauCeti.mdifferentiableAt_unitCube_iff_differentiableWithinAt`). Integrals over the cube of
pulled-back forms can therefore be computed in one chart, with no subdivision and no separate
treatment of the faces.
-/

public section

open Set
open scoped Manifold

namespace TauCeti

/-- The closed unit cube `[0, 1]ⁿ` in `Fin n → ℝ`, as a model with corners. It embeds by the
subtype inclusion, and its inverse clamps every coordinate to `[0, 1]`. -/
noncomputable def modelWithCornersUnitCube (n : ℕ) :
    ModelWithCorners ℝ (Fin n → ℝ) (Icc (0 : Fin n → ℝ) 1) := by
  let φ : PartialEquiv (Icc (0 : Fin n → ℝ) 1) (Fin n → ℝ) := {
    toFun := Subtype.val
    invFun := fun y ↦ ⟨fun i ↦ projIcc 0 1 zero_le_one (y i),
      fun i ↦ (projIcc 0 1 zero_le_one (y i)).property.1,
      fun i ↦ (projIcc 0 1 zero_le_one (y i)).property.2⟩
    source := univ
    target := Icc 0 1
    map_source' := fun u _ ↦ u.property
    map_target' := fun _ _ ↦ mem_univ _
    left_inv' := fun u _ ↦ Subtype.ext <| funext fun i ↦
      congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨u.property.1 i, u.property.2 i⟩)
    right_inv' := fun y hy ↦ funext fun i ↦
      congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨hy.1 i, hy.2 i⟩) }
  refine ModelWithCorners.ofConvexRange φ rfl (convex_Icc 0 1) continuous_subtypeVal
    ((continuous_pi fun i ↦ continuous_subtypeVal.comp
      (continuous_projIcc.comp (continuous_apply i))).subtype_mk _)
    ⟨fun _ ↦ 1 / 2, (?_ : _ ∈ interior (Icc (0 : Fin n → ℝ) 1))⟩
  rw [← pi_univ_Icc, interior_pi_set finite_univ]
  exact fun i _ ↦ by simp only [Pi.zero_apply, Pi.one_apply, interior_Icc]; norm_num

/-- The unit cube model is the subtype inclusion. -/
theorem coe_modelWithCornersUnitCube (n : ℕ) : ⇑(modelWithCornersUnitCube n) = Subtype.val :=
  (rfl)

/-- The unit cube model embeds by the subtype inclusion. -/
@[simp]
theorem modelWithCornersUnitCube_apply {n : ℕ} (u : Icc (0 : Fin n → ℝ) 1) :
    modelWithCornersUnitCube n u = u.val :=
  (rfl)

/-- The inverse of the unit cube model clamps every coordinate to `[0, 1]`. -/
theorem modelWithCornersUnitCube_symm_apply {n : ℕ} (y : Fin n → ℝ) :
    (modelWithCornersUnitCube n).symm y =
      ⟨fun i ↦ projIcc 0 1 zero_le_one (y i),
        fun i ↦ (projIcc 0 1 zero_le_one (y i)).property.1,
        fun i ↦ (projIcc 0 1 zero_le_one (y i)).property.2⟩ :=
  (rfl)

/-- The range of the unit cube model is the closed unit cube. -/
@[simp]
theorem range_modelWithCornersUnitCube (n : ℕ) :
    range (modelWithCornersUnitCube n) = Icc (0 : Fin n → ℝ) 1 :=
  (modelWithCornersUnitCube n).target_eq.symm

/-- On the cube, the inverse of the unit cube model leaves the coordinates unchanged. -/
theorem coe_modelWithCornersUnitCube_symm_apply {n : ℕ} {y : Fin n → ℝ}
    (hy : y ∈ Icc (0 : Fin n → ℝ) 1) : ((modelWithCornersUnitCube n).symm y).val = y :=
  (modelWithCornersUnitCube n).right_inv ((range_modelWithCornersUnitCube n).symm ▸ hy)

variable {n : ℕ}

/-- The preferred extended charts of the unit cube are defined on the whole cube. -/
theorem extChartAt_modelWithCornersUnitCube_source (α : Icc (0 : Fin n → ℝ) 1) :
    (extChartAt (modelWithCornersUnitCube n) α).source = univ := by
  rw [extChartAt_source, chartAt_self_eq, OpenPartialHomeomorph.refl_source]

/-- The preferred extended charts of the unit cube have the closed cube as target. -/
theorem extChartAt_modelWithCornersUnitCube_target (α : Icc (0 : Fin n → ℝ) 1) :
    (extChartAt (modelWithCornersUnitCube n) α).target = Icc 0 1 := by
  rw [extChartAt_target, chartAt_self_eq, OpenPartialHomeomorph.refl_partialEquiv,
    PartialEquiv.refl_target, preimage_univ, univ_inter, range_modelWithCornersUnitCube]

/-- On the cube, the inverses of the preferred extended charts of the unit cube leave the
coordinates unchanged. -/
theorem coe_extChartAt_modelWithCornersUnitCube_symm (α : Icc (0 : Fin n → ℝ) 1)
    {z : Fin n → ℝ} (hz : z ∈ Icc (0 : Fin n → ℝ) 1) :
    ((extChartAt (modelWithCornersUnitCube n) α).symm z : Fin n → ℝ) = z := by
  rw [extChartAt_coe_symm, chartAt_self_eq, OpenPartialHomeomorph.refl_symm,
    OpenPartialHomeomorph.refl_apply, Function.comp_apply, id_eq,
    coe_modelWithCornersUnitCube_symm_apply hz]

/-- A map of the cube into a normed space is differentiable as a map of the unit cube manifold
exactly when it is differentiable within the cube. -/
theorem mdifferentiableAt_unitCube_iff_differentiableWithinAt {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {A : (Fin n → ℝ) → F} (x : Icc (0 : Fin n → ℝ) 1) :
    MDifferentiableAt (modelWithCornersUnitCube n) 𝓘(ℝ, F)
      (fun u : Icc (0 : Fin n → ℝ) 1 ↦ A u) x ↔ DifferentiableWithinAt ℝ A (Icc 0 1) x := by
  rw [mdifferentiableAt_iff_source_of_mem_source (mem_chart_source _ x),
    mdifferentiableWithinAt_iff_differentiableWithinAt, range_modelWithCornersUnitCube,
    extChartAt_self_apply, modelWithCornersUnitCube_apply]
  exact (eventuallyEq_nhdsWithin_of_eqOn fun y hy ↦ by
    rw [Function.comp_apply, coe_extChartAt_modelWithCornersUnitCube_symm x hy]
    ).differentiableWithinAt_iff_of_mem x.property

end TauCeti
