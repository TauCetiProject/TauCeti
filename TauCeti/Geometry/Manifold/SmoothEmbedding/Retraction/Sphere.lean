/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.Sphere.Basic
public import TauCeti.Geometry.Manifold.Instances.Sphere.Hilbert
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Retraction.NearestPoint
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.InnerProductSpace.Normalize.Cutoff
import TauCeti.Geometry.Manifold.NormalForm.Immersion

/-!
# The radial retraction onto the unit sphere

The unit sphere of a real inner product space `E`, possibly infinite-dimensional, is a smooth
retract of `E ∖ {0}` under `r z = z / ‖z‖`. The construction applies to every manifold structure on
the sphere for which the inclusion into `E` and the radial map `E ∖ {0} → S(E)` are `C^n`, in
particular to Mathlib's structure in finite dimension and to the structure modelled on a hyperplane
`(ℝ ∙ v₀)ᗮ` in general.

The retraction is a nearest-point retraction. The derivative of `z ↦ z / ‖z‖` at a unit vector `y`
is `v ↦ v - ⟪y, v⟫ y`, the orthogonal projection onto `(ℝ ∙ y)ᗮ`, which is therefore the tangent
space of the sphere at `y`. So the inclusion of the sphere of a Hilbert space is an immersion, with
the line `ℝ` as a common complement, and a smooth embedding. The retraction is controlled with
width `1 / 2` by a smooth map with bounded derivative which vanishes near the origin and outside a
ball.

## Main definitions

* `TauCeti.sphereRetractiveEmbedding`: the unit sphere, with the radial retraction, as a smooth
  retractive embedding, for a suitable manifold structure on the sphere.
* `TauCeti.unitSphereRetractiveEmbedding`: the case of the structure modelled on `(ℝ ∙ v₀)ᗮ`.
* `TauCeti.euclideanSphereRetractiveEmbedding`: the case of Mathlib's structure in finite dimension.

## Main results

* `TauCeti.fderiv_projection_sphereRetractiveEmbedding_apply`: the derivative of the ambient
  retraction at `y` is `v ↦ v - ⟪y, v⟫ y`.
* `TauCeti.range_mvfderiv_coe_sphere_of_contMDiff`: the tangent space at `y` is `(ℝ ∙ y)ᗮ`.
* `TauCeti.isNearestPoint_sphereRetractiveEmbedding`: the retraction is a nearest-point retraction.
* `TauCeti.isImmersionOfComplement_coe_sphere_of_contMDiff`,
  `TauCeti.isSmoothEmbedding_coe_sphere_of_contMDiff`: the inclusion of the sphere of a Hilbert
  space is a smooth embedding with one-dimensional complement.
  `TauCeti.isImmersionOfComplement_coe_unitSphere` and `TauCeti.isSmoothEmbedding_coe_unitSphere`
  are the case of the structure modelled on `(ℝ ∙ v₀)ᗮ`.
* `TauCeti.exists_isControlledBy_sphereRetractiveEmbedding`: a controlling map of width `1 / 2`.
-/

public section

noncomputable section

open Function Manifold Metric Module NormedSpace Set Topology TopologicalSpace
open scoped ContDiff InnerProductSpace Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ G H} {n : ℕ∞ω}

section Atlas

variable [ChartedSpace H (sphere (0 : E) 1)]

/-- The unit sphere of a real inner product space with the retraction `z ↦ z / ‖z‖` of the
complement of the origin, for a manifold structure on the sphere for which the inclusion and the
radial map are `C^n`. -/
def sphereRetractiveEmbedding (hcoe : ContMDiff I 𝓘(ℝ, E) n ((↑) : sphere (0 : E) 1 → E))
    (hr : ContMDiff 𝓘(ℝ, E) I n fun z : puncturedSpace E ↦
      (⟨normalize (z : E), mem_sphere_zero_iff_norm.2
        (norm_normalize (mem_puncturedSpace.1 z.property))⟩ : sphere (0 : E) 1)) :
    SmoothRetractiveEmbedding I 𝓘(ℝ, E) n (sphere (0 : E) 1) E where
  nhd := puncturedSpace E
  incl := ⟨fun x ↦ ⟨x, mem_puncturedSpace.2 (ne_zero_of_mem_unit_sphere x)⟩,
    continuous_subtypeVal.subtype_mk _⟩
  retract := ⟨_, hr.continuous⟩
  retract_incl x := Subtype.ext (normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere x))
  contMDiff_coe_incl := hcoe
  contMDiff_retract := hr

variable (hcoe : ContMDiff I 𝓘(ℝ, E) n ((↑) : sphere (0 : E) 1 → E))
  (hr : ContMDiff 𝓘(ℝ, E) I n fun z : puncturedSpace E ↦
    (⟨normalize (z : E), mem_sphere_zero_iff_norm.2
      (norm_normalize (mem_puncturedSpace.1 z.property))⟩ : sphere (0 : E) 1))

@[simp]
theorem coe_sphereRetractiveEmbedding :
    ⇑(sphereRetractiveEmbedding hcoe hr) = ((↑) : sphere (0 : E) 1 → E) :=
  funext fun x ↦ (sphereRetractiveEmbedding hcoe hr).coe_incl x |>.symm

@[simp]
theorem nhd_sphereRetractiveEmbedding :
    (sphereRetractiveEmbedding hcoe hr).nhd = puncturedSpace E :=
  (rfl)

@[simp]
theorem coe_retract_sphereRetractiveEmbedding (z : (sphereRetractiveEmbedding hcoe hr).nhd) :
    ((sphereRetractiveEmbedding hcoe hr).retract z : E) = normalize (z : E) :=
  (rfl)

/-- The ambient form of the radial retraction is the normalization, also at the origin. -/
@[simp]
theorem projection_sphereRetractiveEmbedding (z : E) :
    (sphereRetractiveEmbedding hcoe hr).projection z = normalize z := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [SmoothRetractiveEmbedding.projection_of_notMem _ (by simp [mem_puncturedSpace]),
      normalize_zero_eq_zero]
  · rw [SmoothRetractiveEmbedding.projection_of_mem _ (mem_puncturedSpace.2 hz)]
    simp

/-- The radial retraction is a nearest-point retraction. -/
theorem isNearestPoint_sphereRetractiveEmbedding :
    (sphereRetractiveEmbedding hcoe hr).IsNearestPoint := by
  refine SmoothRetractiveEmbedding.isNearestPoint_iff.2 fun z hz y ↦ ?_
  have hz' : z ≠ 0 := mem_puncturedSpace.1 hz
  rw [projection_sphereRetractiveEmbedding, coe_sphereRetractiveEmbedding]
  -- Both sides are compared with `|‖z‖ - 1|`.
  have h : z - normalize z = (‖z‖ - 1) • normalize z := by
    rw [sub_smul, one_smul, norm_smul_normalize]
  rw [h, norm_smul, norm_normalize hz', mul_one, Real.norm_eq_abs]
  simpa using abs_norm_sub_norm_le z y

/-- The derivative of the ambient form of the radial retraction at a unit vector `y` is
`v ↦ v - ⟪y, v⟫ y`. -/
theorem fderiv_projection_sphereRetractiveEmbedding_apply (y : sphere (0 : E) 1) (v : E) :
    fderiv ℝ (sphereRetractiveEmbedding hcoe hr).projection y v = v - ⟪(y : E), v⟫_ℝ • (y : E) := by
  rw [show (sphereRetractiveEmbedding hcoe hr).projection = fun z ↦ ‖z‖⁻¹ • z from
    funext fun z ↦ by rw [projection_sphereRetractiveEmbedding, NormedSpace.normalize],
    (hasFDerivAt_inv_norm_smul_self_of_ne (ne_zero_of_mem_unit_sphere y)).fderiv]
  simp

/-- The derivative of the ambient form of the radial retraction at a unit vector `y` is the
orthogonal projection onto the hyperplane orthogonal to `y`. -/
theorem fderiv_projection_sphereRetractiveEmbedding (y : sphere (0 : E) 1) :
    fderiv ℝ (sphereRetractiveEmbedding hcoe hr).projection y =
      (ℝ ∙ (y : E))ᗮ.starProjection := by
  ext v
  rw [fderiv_projection_sphereRetractiveEmbedding_apply,
    Submodule.starProjection_orthogonal_val, Submodule.starProjection_unit_singleton ℝ (by simp)]

include hcoe hr in
/-- The tangent space of the unit sphere at `y`, as a subspace of the ambient space, is the
hyperplane orthogonal to `y`. -/
theorem range_mvfderiv_coe_sphere_of_contMDiff (hn : n ≠ 0) (y : sphere (0 : E) 1) :
    (mvfderiv I ((↑) : sphere (0 : E) 1 → E) y).range = (ℝ ∙ (y : E))ᗮ := by
  have h := (sphereRetractiveEmbedding hcoe hr).range_fderiv_projection hn y
  rw [coe_sphereRetractiveEmbedding, fderiv_projection_sphereRetractiveEmbedding] at h
  exact h.symm.trans (Submodule.range_starProjection _)

section Immersion

variable [CompleteSpace E] [I.Boundaryless] [IsManifold I n (sphere (0 : E) 1)]

include hcoe hr in
/-- **The sphere of a Hilbert space is a split submanifold.** The inclusion of the unit sphere of a
real Hilbert space is an immersion for which the line `ℝ` is a complement at every point, for a
boundaryless manifold structure on the sphere for which the inclusion and the radial map are
`C^n`. -/
theorem isImmersionOfComplement_coe_sphere_of_contMDiff (hn : 1 ≤ n) :
    IsImmersionOfComplement ℝ I 𝓘(ℝ, E) n ((↑) : sphere (0 : E) 1 → E) := by
  have hn0 : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
  refine hcoe.isImmersionOfComplement_iff hn |>.2 fun y ↦ ⟨?_, ?_⟩
  · have h := ((sphereRetractiveEmbedding hcoe hr).isImmersionAt hn y).isDiffImmersionAt hn0
    rw [coe_sphereRetractiveEmbedding] at h
    exact isDiffImmersionAt_iff.1 h
  · refine ⟨ℝ ∙ (y : E), ?_,
      ⟨ContinuousLinearEquiv.toSpanNonzeroSingleton ℝ (y : E) (ne_zero_of_mem_unit_sphere y)⟩⟩
    have h := Submodule.isTopCompl_orthogonal (K := ℝ ∙ (y : E))
    rwa [← range_mvfderiv_coe_sphere_of_contMDiff hcoe hr hn0 y] at h

include hcoe hr in
/-- The inclusion of the unit sphere of a real Hilbert space is a smooth embedding, for a
boundaryless manifold structure on the sphere for which the inclusion and the radial map are
`C^n`. -/
theorem isSmoothEmbedding_coe_sphere_of_contMDiff (hn : 1 ≤ n) :
    IsSmoothEmbedding I 𝓘(ℝ, E) n ((↑) : sphere (0 : E) 1 → E) :=
  ⟨(isImmersionOfComplement_coe_sphere_of_contMDiff hcoe hr hn).isImmersion, .subtypeVal⟩

end Immersion

/-- **A controlled projection onto the unit sphere.** There is a smooth map `Q : E → E` with bounded
derivative which vanishes on the ball of radius `1 / 2` and off the ball of radius `3 / 2`, and is
`z ↦ z / ‖z‖` on the `1 / 4`-neighbourhood of the sphere. It controls the unit sphere with width
`1 / 2`. -/
theorem exists_isControlledBy_sphereRetractiveEmbedding :
    ∃ Q : E → E, (sphereRetractiveEmbedding hcoe hr).IsControlledBy (1 / 2) Q ∧ ContDiff ℝ ∞ Q ∧
      (∀ z, infDist z (sphere (0 : E) 1) < 1 / 4 → Q z = normalize z) ∧
      (∀ z, ‖z‖ ≤ 1 / 2 → Q z = 0) ∧ ∀ z, 3 / 2 ≤ ‖z‖ → Q z = 0 := by
  obtain ⟨Q, hQ, hbound, hQ1, hQ0, hQ2⟩ := exists_contDiff_eq_normalize (E := E) (a := 3 / 4)
    (b := 5 / 4) (ε := 1 / 4) (by norm_num) (by norm_num)
  -- A point at distance less than `t` from the sphere has norm within `t` of `1`.
  have hnorm : ∀ {t : ℝ} {z : E}, z ∈ thickening t (sphere (0 : E) 1) → |‖z‖ - 1| < t := by
    intro t z hz
    obtain ⟨y, hy, hzy⟩ := mem_thickening_iff.1 hz
    rw [dist_eq_norm] at hzy
    simpa [mem_sphere_zero_iff_norm.1 hy] using (abs_norm_sub_norm_le z y).trans_lt hzy
  have hnear : ∀ z ∈ thickening (1 / 4) (sphere (0 : E) 1), Q z = normalize z := fun z hz ↦ by
    obtain ⟨h1, h2⟩ := abs_lt.1 (hnorm hz)
    exact hQ1 z (by linarith) (by linarith)
  have hrange : range (sphereRetractiveEmbedding hcoe hr) = sphere (0 : E) 1 := by
    rw [coe_sphereRetractiveEmbedding, Subtype.range_coe]
  refine ⟨Q, ⟨by norm_num, ?_, hQ.of_le (by simp), hbound, ?_⟩, hQ, ?_,
    fun z hz ↦ hQ0 z (by linarith), fun z hz ↦ hQ2 z (by linarith)⟩
  · rw [hrange]
    rintro z hz
    refine mem_puncturedSpace.2 ?_
    rintro rfl
    have := hnorm hz
    norm_num at this
  · rw [hrange]
    intro z hz
    rw [show (1 / 2 / 2 : ℝ) = 1 / 4 by norm_num] at hz
    rw [projection_sphereRetractiveEmbedding]
    exact hnear z hz
  · intro z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [hQ0 0 (by norm_num), normalize_zero_eq_zero]
    have hne : (sphere (0 : E) 1).Nonempty :=
      ⟨normalize z, mem_sphere_zero_iff_norm.2 (norm_normalize hz0)⟩
    exact hnear z (mem_thickening_iff_infDist_lt hne |>.2 hz)

end Atlas

/-! ### The structure modelled on a hyperplane -/

section Hilbert

/-- The unit sphere of a real inner product space, with the manifold structure modelled on the
hyperplane orthogonal to `v₀` and the retraction `z ↦ z / ‖z‖`. -/
def unitSphereRetractiveEmbedding (n : ℕ∞ω) (v₀ : sphere (0 : E) 1) :
    SmoothRetractiveEmbedding 𝓘(ℝ, (ℝ ∙ (v₀ : E))ᗮ) 𝓘(ℝ, E) n (sphere (0 : E) 1) E :=
  sphereRetractiveEmbedding (contMDiff_coe_unitSphere v₀)
    (contMDiff_normalize_unitSphere v₀)

theorem unitSphereRetractiveEmbedding_def (n : ℕ∞ω) (v₀ : sphere (0 : E) 1) :
    unitSphereRetractiveEmbedding n v₀ = sphereRetractiveEmbedding (contMDiff_coe_unitSphere v₀)
      (contMDiff_normalize_unitSphere v₀) :=
  (rfl)

@[simp]
theorem coe_unitSphereRetractiveEmbedding (n : ℕ∞ω) (v₀ : sphere (0 : E) 1) :
    ⇑(unitSphereRetractiveEmbedding n v₀) = ((↑) : sphere (0 : E) 1 → E) := by
  rw [unitSphereRetractiveEmbedding, coe_sphereRetractiveEmbedding]

@[simp]
theorem nhd_unitSphereRetractiveEmbedding (n : ℕ∞ω) (v₀ : sphere (0 : E) 1) :
    (unitSphereRetractiveEmbedding n v₀).nhd = puncturedSpace E := by
  rw [unitSphereRetractiveEmbedding, nhd_sphereRetractiveEmbedding]

@[simp]
theorem coe_retract_unitSphereRetractiveEmbedding (n : ℕ∞ω) (v₀ : sphere (0 : E) 1)
    (z : (unitSphereRetractiveEmbedding n v₀).nhd) :
    ((unitSphereRetractiveEmbedding n v₀).retract z : E) = normalize (z : E) :=
  coe_retract_sphereRetractiveEmbedding (contMDiff_coe_unitSphere v₀)
    (contMDiff_normalize_unitSphere v₀) z

/-- The ambient form of the radial retraction is the normalization, also at the origin. -/
@[simp]
theorem projection_unitSphereRetractiveEmbedding (n : ℕ∞ω) (v₀ : sphere (0 : E) 1) (z : E) :
    (unitSphereRetractiveEmbedding n v₀).projection z = normalize z := by
  rw [unitSphereRetractiveEmbedding, projection_sphereRetractiveEmbedding]

/-- For the manifold structure modelled on the hyperplane orthogonal to `v₀`, the tangent space of
the unit sphere at `y` is the hyperplane orthogonal to `y`. -/
theorem range_mvfderiv_coe_unitSphere (v₀ y : sphere (0 : E) 1) :
    (mvfderiv 𝓘(ℝ, (ℝ ∙ (v₀ : E))ᗮ) ((↑) : sphere (0 : E) 1 → E) y).range = (ℝ ∙ (y : E))ᗮ :=
  range_mvfderiv_coe_sphere_of_contMDiff (n := 1) (contMDiff_coe_unitSphere v₀)
    (contMDiff_normalize_unitSphere v₀) one_ne_zero y

variable [CompleteSpace E]

/-- For the manifold structure modelled on the hyperplane orthogonal to `v₀`, the inclusion of the
unit sphere of a real Hilbert space is an immersion for which the line `ℝ` is a complement at every
point. -/
theorem isImmersionOfComplement_coe_unitSphere (hn : 1 ≤ n) (v₀ : sphere (0 : E) 1) :
    IsImmersionOfComplement ℝ 𝓘(ℝ, (ℝ ∙ (v₀ : E))ᗮ) 𝓘(ℝ, E) n
      ((↑) : sphere (0 : E) 1 → E) := by
  have : IsManifold 𝓘(ℝ, (ℝ ∙ (v₀ : E))ᗮ) n (sphere (0 : E) 1) := .of_le le_top
  exact isImmersionOfComplement_coe_sphere_of_contMDiff (contMDiff_coe_unitSphere v₀)
    (contMDiff_normalize_unitSphere v₀) hn

/-- For the manifold structure modelled on the hyperplane orthogonal to `v₀`, the inclusion of the
unit sphere of a real Hilbert space is a smooth embedding. -/
theorem isSmoothEmbedding_coe_unitSphere (hn : 1 ≤ n) (v₀ : sphere (0 : E) 1) :
    IsSmoothEmbedding 𝓘(ℝ, (ℝ ∙ (v₀ : E))ᗮ) 𝓘(ℝ, E) n ((↑) : sphere (0 : E) 1 → E) :=
  ⟨(isImmersionOfComplement_coe_unitSphere hn v₀).isImmersion, .subtypeVal⟩

end Hilbert

/-! ### Mathlib's structure in finite dimension -/

section FiniteDimensional

/-- The unit sphere of a `k + 1`-dimensional inner product space, with the manifold structure
modelled on `EuclideanSpace ℝ (Fin k)` and the retraction `z ↦ z / ‖z‖`. -/
def euclideanSphereRetractiveEmbedding (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n : ℕ∞ω) (k : ℕ) [Fact (finrank ℝ E = k + 1)] :
    SmoothRetractiveEmbedding (𝓡 k) 𝓘(ℝ, E) n (sphere (0 : E) 1) E :=
  sphereRetractiveEmbedding contMDiff_coe_sphere contMDiff_normalize_sphere

theorem euclideanSphereRetractiveEmbedding_def (n : ℕ∞ω) (k : ℕ) [Fact (finrank ℝ E = k + 1)] :
    euclideanSphereRetractiveEmbedding E n k =
      sphereRetractiveEmbedding contMDiff_coe_sphere contMDiff_normalize_sphere :=
  (rfl)

@[simp]
theorem coe_euclideanSphereRetractiveEmbedding (n : ℕ∞ω) (k : ℕ) [Fact (finrank ℝ E = k + 1)] :
    ⇑(euclideanSphereRetractiveEmbedding E n k) = ((↑) : sphere (0 : E) 1 → E) := by
  rw [euclideanSphereRetractiveEmbedding, coe_sphereRetractiveEmbedding]

@[simp]
theorem nhd_euclideanSphereRetractiveEmbedding (n : ℕ∞ω) (k : ℕ) [Fact (finrank ℝ E = k + 1)] :
    (euclideanSphereRetractiveEmbedding E n k).nhd = puncturedSpace E := by
  rw [euclideanSphereRetractiveEmbedding, nhd_sphereRetractiveEmbedding]

@[simp]
theorem coe_retract_euclideanSphereRetractiveEmbedding (n : ℕ∞ω) (k : ℕ)
    [Fact (finrank ℝ E = k + 1)] (z : (euclideanSphereRetractiveEmbedding E n k).nhd) :
    ((euclideanSphereRetractiveEmbedding E n k).retract z : E) = normalize (z : E) :=
  coe_retract_sphereRetractiveEmbedding contMDiff_coe_sphere contMDiff_normalize_sphere z

/-- The ambient form of the radial retraction is the normalization, also at the origin. -/
@[simp]
theorem projection_euclideanSphereRetractiveEmbedding (n : ℕ∞ω) (k : ℕ)
    [Fact (finrank ℝ E = k + 1)] (z : E) :
    (euclideanSphereRetractiveEmbedding E n k).projection z = normalize z := by
  rw [euclideanSphereRetractiveEmbedding, projection_sphereRetractiveEmbedding]

end FiniteDimensional

end TauCeti
