/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.Instances.Sphere.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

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
-/

public section

noncomputable section

open Function Metric Module Set
open scoped ContDiff InnerProductSpace Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The isometry between the hyperplanes orthogonal to two unit vectors `v` and `w` given by the
reflection exchanging `v` and `w`. -/
def orthogonalUnitIsometry (v w : sphere (0 : E) 1) : (ℝ ∙ (v : E))ᗮ ≃ₗᵢ[ℝ] (ℝ ∙ (w : E))ᗮ :=
  ((ℝ ∙ (v - w : E))ᗮ.reflection.submoduleMap (ℝ ∙ (v : E))ᗮ).trans <|
    LinearIsometryEquiv.ofEq _ _ <| by
      have h : (ℝ ∙ (v - w : E))ᗮ.reflection (v : E) = w := Submodule.reflection_sub (by simp)
      refine (Submodule.map_orthogonal_equiv (ℝ ∙ (v : E)) (ℝ ∙ (v - w : E))ᗮ.reflection).trans ?_
      rw [Submodule.map_span, image_singleton]
      exact congrArg (fun z : E ↦ (ℝ ∙ z)ᗮ) h

@[simp]
theorem coe_orthogonalUnitIsometry_apply (v w : sphere (0 : E) 1) (x : (ℝ ∙ (v : E))ᗮ) :
    (orthogonalUnitIsometry v w x : E) = (ℝ ∙ (v - w : E))ᗮ.reflection x :=
  (rfl)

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
      stereoInvFunAux (v : E) ((orthogonalUnitIsometry v v₀).symm y : E) :=
  (rfl)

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
    ContDiff ℝ m fun y ↦ ((stereographicHyperplane v₀ v).symm y : E) :=
  (contDiff_stereoInvFunAux.comp (ℝ ∙ (v : E))ᗮ.subtypeL.contDiff).comp
    (orthogonalUnitIsometry v v₀).symm.contDiff

/-- The formula for a chart of the unit sphere defines an analytic function on an open subset of the
ambient space. -/
private theorem contDiffOn_stereographicHyperplane {m : ℕ∞ω} (v₀ v : sphere (0 : E) 1) :
    ContDiffOn ℝ m (fun z : E ↦ orthogonalUnitIsometry v v₀ (stereoToFun (v : E) z))
      {z | innerSL ℝ (v : E) z ≠ 1} :=
  (orthogonalUnitIsometry v v₀).contDiff.comp_contDiffOn contDiffOn_stereoToFun

/-- A point of the sphere other than `v` lies in the domain of the formula for the chart. -/
private theorem innerSL_ne_one {v x : sphere (0 : E) 1} (h : x ≠ v) :
    innerSL ℝ (v : E) x ≠ 1 := by
  rwa [innerSL_apply_apply, real_inner_comm, ne_eq, ← sphere_ext_iff]

/-- The unit sphere of a real inner product space is an analytic manifold. -/
instance instIsManifoldUnitSphere (v₀ : sphere (0 : E) 1) :
    IsManifold 𝓘(ℝ, (ℝ ∙ (v₀ : E))ᗮ) ω (sphere (0 : E) 1) :=
  isManifold_of_contDiffOn _ _ _ <| by
    rintro _ _ ⟨v, rfl⟩ ⟨w, rfl⟩
    rw [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_comp, comp_id,
      OpenPartialHomeomorph.coe_trans]
    refine (contDiffOn_stereographicHyperplane v₀ w).comp
      (contDiff_coe_stereographicHyperplane_symm v₀ v).contDiffOn fun y hy ↦ innerSL_ne_one ?_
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
  have hopen : IsOpen {z | innerSL ℝ ((-y : sphere (0 : E) 1) : E) z ≠ 1} :=
    isOpen_ne.preimage (innerSL ℝ _).continuous
  have hchart : extChartAt 𝓘(ℝ, (ℝ ∙ (v₀ : E))ᗮ) y ∘ codRestrict f (sphere (0 : E) 1) hf' =
      (fun z : E ↦ orthogonalUnitIsometry (-y) v₀ (stereoToFun ((-y : sphere (0 : E) 1) : E) z)) ∘
        f := by
    ext1 z
    rw [comp_apply, extChartAt_coe, modelWithCornersSelf_coe, id_comp, chartAt_unitSphere,
      stereographicHyperplane_apply, val_codRestrict_apply, comp_apply]
  rw [hchart]
  exact ((contDiffOn_stereographicHyperplane v₀ (-y)).contDiffAt (hopen.mem_nhds
    (innerSL_ne_one (x := y) (ne_neg_of_mem_unit_sphere ℝ y)))).contMDiffAt.comp x (hf x)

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

end TauCeti
