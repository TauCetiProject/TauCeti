/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Analysis.InnerProductSpace.Reflection.UnitVector
public import TauCeti.Geometry.Manifold.Instances.Sphere.Basic

/-!
# The unit sphere of an inner product space as a manifold

Let `E` be a real inner product space, possibly infinite-dimensional, and `v₀` a point of its unit
sphere. The stereographic projection from a point `v` of the sphere is a homeomorphism from the
complement of `v` onto the hyperplane `(ℝ ∙ v)ᗮ`, and the reflection exchanging `v` and `v₀`
identifies this hyperplane with `(ℝ ∙ v₀)ᗮ`. This gives the unit sphere an atlas modelled on
`(ℝ ∙ v₀)ᗮ`, which is analytic. The inclusion into `E` is analytic for this structure, and a map
into the sphere is `C^m` exactly when it is `C^m` as a map into `E`.

The model space records `v₀`, so the structures for different `v₀` do not conflict with one another,
or with Mathlib's structure on the sphere of a finite-dimensional space, which is modelled on
`EuclideanSpace ℝ (Fin n)`. The identity map is a diffeomorphism between any two of them.

## Main definitions

* `TauCeti.stereographicHyperplane v₀ v`: the stereographic projection from `v`, read in
  `(ℝ ∙ v₀)ᗮ`.
* `TauCeti.instChartedSpaceUnitSphere`, `TauCeti.instIsManifoldUnitSphere`: the analytic manifold
  structure of the unit sphere modelled on `(ℝ ∙ v₀)ᗮ`.
* `TauCeti.unitSphereModelDiffeomorph`: the identity, as a diffeomorphism between the structures
  for two points `v₀` and `v₁`.
* `TauCeti.unitSphereModelDiffeomorphEuclidean`: the identity, as a diffeomorphism onto the
  finite-dimensional sphere with Mathlib's structure.

## Main results

* `TauCeti.contMDiff_coe_unitSphere`: the inclusion into `E` is analytic.
* `ContMDiff.codRestrict_unitSphere`: a `C^m` map into `E` with values in the sphere is `C^m` as a
  map into the sphere.
* `TauCeti.contMDiff_normalize_unitSphere`: the radial map `z ↦ z / ‖z‖` from `E ∖ {0}` to the
  sphere is analytic.

## References

The charts, the proof that the atlas is analytic, and the smoothness of the inclusion and of the
codomain restriction follow `stereographic'`, `EuclideanSpace.instChartedSpaceSphere`,
`EuclideanSpace.instIsManifoldSphere`, `contMDiff_coe_sphere` and `ContMDiff.codRestrict_sphere` in
Mathlib's `Mathlib/Geometry/Manifold/Instances/Sphere.lean` (Heather Macbeth). The isometry from
`(ℝ ∙ v)ᗮ` to the model space is here the reflection `TauCeti.orthogonalUnitIsometry v v₀`, in place
of an orthonormal basis.
-/

public section

noncomputable section

open Function Metric Module Set
open scoped ContDiff InnerProductSpace Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The stereographic projection of the unit sphere from `v`, read in the hyperplane orthogonal
to `v₀`. -/
def stereographicHyperplane (v₀ v : sphere (0 : E) 1) :
    OpenPartialHomeomorph (sphere (0 : E) 1) (ℝ ∙ (v₀ : E))ᗮ :=
  stereographic (norm_eq_of_mem_sphere v) ≫ₕ
    (orthogonalUnitIsometry v v₀).toHomeomorph.toOpenPartialHomeomorph

@[simp]
theorem stereographicHyperplane_source (v₀ v : sphere (0 : E) 1) :
    (stereographicHyperplane v₀ v).source = {v}ᶜ := by
  simp [stereographicHyperplane]

@[simp]
theorem stereographicHyperplane_target (v₀ v : sphere (0 : E) 1) :
    (stereographicHyperplane v₀ v).target = univ := by
  simp [stereographicHyperplane]

theorem stereographicHyperplane_apply (v₀ v x : sphere (0 : E) 1) :
    stereographicHyperplane v₀ v x = orthogonalUnitIsometry v v₀ (stereoToFun (v : E) x) :=
  (rfl)

theorem coe_stereographicHyperplane_symm_apply (v₀ v : sphere (0 : E) 1) (y : (ℝ ∙ (v₀ : E))ᗮ) :
    ((stereographicHyperplane v₀ v).symm y : E) =
      stereoInvFunAux (v : E) (orthogonalUnitIsometry v₀ v y : E) := by
  rw [← orthogonalUnitIsometry_symm]
  -- The inverse of `stereographicHyperplane v₀ v` is by definition the inverse of the isometry
  -- followed by the inverse of `stereographic`, whose formula is `stereoInvFunAux`.
  rfl

/-- The unit sphere of a real inner product space `E` is a charted space modelled on the hyperplane
orthogonal to a given point `v₀` of the sphere. -/
instance instChartedSpaceUnitSphere (v₀ : sphere (0 : E) 1) :
    ChartedSpace (ℝ ∙ (v₀ : E))ᗮ (sphere (0 : E) 1) where
  atlas := range (stereographicHyperplane v₀)
  chartAt v := stereographicHyperplane v₀ (-v)
  mem_chart_source v := by simpa using ne_neg_of_mem_unit_sphere ℝ v
  chart_mem_atlas v := mem_range_self (-v)

theorem chartAt_unitSphere (v₀ v : sphere (0 : E) 1) :
    chartAt (ℝ ∙ (v₀ : E))ᗮ v = stereographicHyperplane v₀ (-v) :=
  (rfl)

/-- The inverse of a chart of the unit sphere is analytic as a map into the ambient space. -/
theorem contDiff_coe_stereographicHyperplane_symm {m : ℕ∞ω} (v₀ v : sphere (0 : E) 1) :
    ContDiff ℝ m fun y ↦ ((stereographicHyperplane v₀ v).symm y : E) := by
  simp only [coe_stereographicHyperplane_symm_apply]
  exact (contDiff_stereoInvFunAux.comp (ℝ ∙ (v : E))ᗮ.subtypeL.contDiff).comp
    (orthogonalUnitIsometry v₀ v).contDiff

/-- The formula for a chart of the unit sphere defines a function on the ambient space which is
analytic at the points of the chart domain. -/
private theorem contDiffAt_stereographicHyperplane {m : ℕ∞ω} (v₀ : sphere (0 : E) 1)
    {v x : sphere (0 : E) 1} (h : x ≠ v) :
    ContDiffAt ℝ m (fun z : E ↦ orthogonalUnitIsometry v v₀ (stereoToFun (v : E) z)) x := by
  have hx : innerSL ℝ (v : E) x ≠ 1 := by
    rwa [innerSL_apply_apply, real_inner_comm, ne_eq, ← sphere_ext_iff]
  exact (orthogonalUnitIsometry v v₀).contDiff.contDiffAt.comp (x : E)
    (contDiffOn_stereoToFun.contDiffAt
      ((isOpen_ne.preimage (innerSL ℝ (v : E)).continuous).mem_nhds hx))

/-- The unit sphere of a real inner product space is an analytic manifold. -/
instance instIsManifoldUnitSphere (v₀ : sphere (0 : E) 1) :
    IsManifold 𝓘(ℝ, (ℝ ∙ (v₀ : E))ᗮ) ω (sphere (0 : E) 1) :=
  isManifold_of_contDiffOn _ _ _ <| by
    rintro _ _ ⟨v, rfl⟩ ⟨w, rfl⟩
    rw [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_comp, comp_id,
      OpenPartialHomeomorph.coe_trans]
    have hw : ⇑(stereographicHyperplane v₀ w) =
        (fun z : E ↦ orthogonalUnitIsometry w v₀ (stereoToFun (w : E) z)) ∘ (↑) :=
      funext fun x ↦ by rw [stereographicHyperplane_apply, comp_apply]
    rw [hw, comp_assoc]
    refine fun y hy ↦ (contDiffAt_stereographicHyperplane v₀ ?_).comp_contDiffWithinAt y
      (contDiff_coe_stereographicHyperplane_symm v₀ v).contDiffWithinAt
    simpa using hy

/-- The inclusion of the unit sphere into the ambient inner product space is analytic. -/
theorem contMDiff_coe_unitSphere {m : ℕ∞ω} (v₀ : sphere (0 : E) 1) :
    ContMDiff 𝓘(ℝ, (ℝ ∙ (v₀ : E))ᗮ) 𝓘(ℝ, E) m ((↑) : sphere (0 : E) 1 → E) :=
  contMDiff_iff.2 ⟨continuous_subtypeVal, fun v _ ↦ by
    rw [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_comp, extChartAt_coe_symm,
      chartAt_unitSphere, modelWithCornersSelf_coe_symm, comp_id]
    exact (contDiff_coe_stereographicHyperplane_symm v₀ (-v)).contDiffOn⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {m : ℕ∞ω} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A `C^m` map into an inner product space with values in the unit sphere is `C^m` as a map into
the sphere. -/
theorem _root_.ContMDiff.codRestrict_unitSphere (v₀ : sphere (0 : E) 1) {f : M → E}
    (hf : ContMDiff I 𝓘(ℝ, E) m f) (hf' : ∀ x, f x ∈ sphere (0 : E) 1) :
    ContMDiff I 𝓘(ℝ, (ℝ ∙ (v₀ : E))ᗮ) m (codRestrict f (sphere (0 : E) 1) hf') := by
  refine fun x ↦ contMDiffAt_iff_target.2 ⟨(hf.continuous.codRestrict hf').continuousAt, ?_⟩
  set y := codRestrict f (sphere (0 : E) 1) hf' x
  have hchart : extChartAt 𝓘(ℝ, (ℝ ∙ (v₀ : E))ᗮ) y ∘ codRestrict f (sphere (0 : E) 1) hf' =
      (fun z : E ↦ orthogonalUnitIsometry (-y) v₀ (stereoToFun ((-y : sphere (0 : E) 1) : E) z)) ∘
        f := by
    ext1 z
    rw [comp_apply, extChartAt_coe, modelWithCornersSelf_coe, id_comp, chartAt_unitSphere,
      stereographicHyperplane_apply, val_codRestrict_apply, comp_apply]
  rw [hchart]
  exact (contDiffAt_stereographicHyperplane v₀
    (ne_neg_of_mem_unit_sphere ℝ y)).contMDiffAt.comp x (hf x)

/-- The radial projection of the punctured space onto the unit sphere is smooth for the manifold
structure of the sphere modelled on the hyperplane orthogonal to `v₀`. -/
theorem contMDiff_normalize_unitSphere (v₀ : sphere (0 : E) 1) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, (ℝ ∙ (v₀ : E))ᗮ) m fun z : puncturedSpace E ↦
      (⟨NormedSpace.normalize (z : E), mem_sphere_zero_iff_norm.2
        (NormedSpace.norm_normalize (mem_puncturedSpace.1 z.property))⟩ : sphere (0 : E) 1) :=
  contMDiff_normalize_compl_zero.codRestrict_unitSphere v₀ _

/-- The identity of the unit sphere, as a diffeomorphism between the manifold structures modelled on
the hyperplanes orthogonal to `v₀` and to `v₁`. -/
def unitSphereModelDiffeomorph (v₀ v₁ : sphere (0 : E) 1) :
    sphere (0 : E) 1 ≃ₘ^ω⟮𝓘(ℝ, (ℝ ∙ (v₀ : E))ᗮ), 𝓘(ℝ, (ℝ ∙ (v₁ : E))ᗮ)⟯ sphere (0 : E) 1 where
  toEquiv := Equiv.refl _
  contMDiff_toFun := (contMDiff_coe_unitSphere v₀).codRestrict_unitSphere v₁ Subtype.property
  contMDiff_invFun := (contMDiff_coe_unitSphere v₁).codRestrict_unitSphere v₀ Subtype.property

@[simp]
theorem coe_unitSphereModelDiffeomorph (v₀ v₁ : sphere (0 : E) 1) :
    ⇑(unitSphereModelDiffeomorph v₀ v₁) = id :=
  (rfl)

@[simp]
theorem unitSphereModelDiffeomorph_symm (v₀ v₁ : sphere (0 : E) 1) :
    (unitSphereModelDiffeomorph v₀ v₁).symm = unitSphereModelDiffeomorph v₁ v₀ :=
  (rfl)

/-- The identity of the unit sphere of an `n + 1`-dimensional space, as a diffeomorphism from the
manifold structure modelled on the hyperplane orthogonal to `v₀` onto Mathlib's structure modelled
on `EuclideanSpace ℝ (Fin n)`. -/
def unitSphereModelDiffeomorphEuclidean (n : ℕ) [Fact (finrank ℝ E = n + 1)]
    (v₀ : sphere (0 : E) 1) :
    sphere (0 : E) 1 ≃ₘ^ω⟮𝓘(ℝ, (ℝ ∙ (v₀ : E))ᗮ), 𝓡 n⟯ sphere (0 : E) 1 where
  toEquiv := Equiv.refl _
  contMDiff_toFun := (contMDiff_coe_unitSphere v₀).codRestrict_sphere Subtype.property
  contMDiff_invFun := contMDiff_coe_sphere.codRestrict_unitSphere v₀ Subtype.property

@[simp]
theorem coe_unitSphereModelDiffeomorphEuclidean (n : ℕ) [Fact (finrank ℝ E = n + 1)]
    (v₀ : sphere (0 : E) 1) : ⇑(unitSphereModelDiffeomorphEuclidean n v₀) = id :=
  (rfl)

@[simp]
theorem coe_unitSphereModelDiffeomorphEuclidean_symm (n : ℕ) [Fact (finrank ℝ E = n + 1)]
    (v₀ : sphere (0 : E) 1) : ⇑(unitSphereModelDiffeomorphEuclidean n v₀).symm = id :=
  (rfl)

end TauCeti
