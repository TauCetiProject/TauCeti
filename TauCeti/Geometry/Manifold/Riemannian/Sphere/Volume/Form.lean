/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Orientation.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Volume.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Measure

/-!
# The volume form of the round sphere

Let `E` be an oriented real inner product space of dimension `n + 1`. The top form
`(v₁, …, vₙ) ↦ vol(u, v₁, …, vₙ)` of its unit sphere `Sⁿ` (`Orientation.sphereVolumeForm`) is the
Riemannian volume form of the round metric for the outward-normal orientation
(`Orientation.sphereVolumeForm_eq_riemannianVolumeForm`): on a positively oriented orthonormal
basis of the tangent space at `u` its value is the volume of a positively oriented orthonormal
basis of `E`, which is one. So its measure is the Riemannian volume of the sphere, and its integral
is the volume `|Sⁿ|` of the unit sphere (`TauCeti.roundSphereVolume`), which is `4π` for `n = 2`
(`TauCeti.roundSphereVolume_two`) and `2π²` for `n = 3` (`TauCeti.roundSphereVolume_three`).

## Main results

* `Orientation.sphereVolumeForm_eq_riemannianVolumeForm`: `vol(u, ·)` is the volume form of the
  round metric.
* `Orientation.measure_sphereVolumeForm`: its measure is the Riemannian volume, of total mass
  `|Sⁿ|` (`Orientation.measure_sphereVolumeForm_univ`).
* `Orientation.integralTopForm_sphereOrientation_sphereVolumeForm`: its integral over `Sⁿ` with the
  outward-normal orientation is `|Sⁿ|`.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 15 (the outward-normal orientation and the Riemannian volume form of a
  hypersurface) and Chapter 16 (integration on Riemannian manifolds).
-/

public section

noncomputable section

open Bundle Metric Module MeasureTheory Set TauCeti
open scoped Manifold

namespace Orientation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)] (o : Orientation ℝ E (Fin (n + 1)))

/-- **The volume form of the round sphere.** The top form `(v₁, …, vₙ) ↦ vol(u, v₁, …, vₙ)` of the
unit sphere is the Riemannian volume form of the round metric and the outward-normal
orientation. -/
theorem sphereVolumeForm_eq_riemannianVolumeForm :
    o.sphereVolumeForm.val = riemannianVolumeForm o.sphereOrientation := by
  funext u
  let := o.sphereOrientation.fact_finrank_tangentSpace u
  let b : OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) u) :=
    (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) u)).reindex (finCongr Fact.out)
  -- Together with the outward normal `u`, the basis `b` is an orthonormal basis of `E`.
  have horth : Orthonormal ℝ (Matrix.vecCons (u : E) fun i ↦
      mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) u (b i)) := by
    refine orthonormal_vecCons_iff.2 ⟨norm_eq_of_mem_sphere u,
      fun i ↦ inner_coe_mvfderiv_subtypeVal_sphere u (b i), orthonormal_iff_ite.2 fun i j ↦ ?_⟩
    rw [← inner_tangentSpace_sphere]
    exact orthonormal_iff_ite.1 b.orthonormal i j
  have habs : |o.sphereVolumeForm.val u b| = 1 := by
    have hgram := o.abs_volumeForm_apply_eq_sqrt_det_gram (Matrix.vecCons (u : E) fun i ↦
      mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) u (b i))
    rw [Matrix.gram_eq_one_iff_orthonormal.2 horth, Matrix.det_one, Real.sqrt_one] at hgram
    rw [sphereVolumeForm_apply]
    -- `Matrix.vecCons` is `Fin.cons`.
    exact hgram
  have hpos : b.toBasis.orientation = o.sphereOrientation.orientationAt u ↔
      0 < o.sphereVolumeForm.val u b := by
    rw [orientation_eq_orientationAt_sphereOrientation_iff, sphereVolumeForm_apply,
      OrthonormalBasis.coe_toBasis]
  -- Both forms take the value `1` or `-1` on `b`, according to its orientation.
  have hb : o.sphereVolumeForm.val u b = riemannianVolumeForm o.sphereOrientation u b := by
    by_cases h : b.toBasis.orientation = o.sphereOrientation.orientationAt u
    · rw [riemannianVolumeForm_apply_orthonormal _ u b h]
      exact (abs_of_pos (hpos.1 h)).symm.trans habs
    · rw [riemannianVolumeForm_apply_orthonormal_of_opposite _ u b h, eq_neg_iff_add_eq_zero,
        ← neg_eq_iff_add_eq_zero]
      exact (abs_of_nonpos (not_lt.1 (hpos.not.1 h))).symm.trans habs
  refine ContinuousAlternatingMap.toAlternatingMap_injective
    (sub_eq_zero.1 ((AlternatingMap.map_basis_eq_zero_iff b.toBasis _).1 ?_))
  simpa [sub_eq_zero] using hb

section Measure

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- The measure `|vol(u, ·)|` of the volume form of the unit sphere is the Riemannian volume of the
round metric. -/
theorem measure_sphereVolumeForm :
    RoughForm.measure (hk := ⟨finrank_euclideanSpace_fin⟩) o.sphereVolumeForm.val =
      riemannianVolume (𝓡 n) (sphere (0 : E) 1) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin n)) = n) := ⟨finrank_euclideanSpace_fin⟩
  rw [sphereVolumeForm_eq_riemannianVolumeForm, measure_riemannianVolumeForm]

/-- **The mass of the volume form of the sphere.** The measure `|vol(u, ·)|` of the volume form of
the unit sphere `Sⁿ` has total mass `|Sⁿ|`. -/
@[simp]
theorem measure_sphereVolumeForm_univ :
    RoughForm.measure (hk := ⟨finrank_euclideanSpace_fin⟩) o.sphereVolumeForm.val
        (univ : Set (sphere (0 : E) 1)) =
      ENNReal.ofReal (roundSphereVolume n) := by
  rw [measure_sphereVolumeForm, ← riemannianTotalVolume_sphere (E := E), riemannianTotalVolume_def,
    ofReal_measureReal]

end Measure

/-- **The volume of the unit sphere.** The outward-normal volume form
`(v₁, …, vₙ) ↦ vol(u, v₁, …, vₙ)` of the unit sphere `Sⁿ` integrates to `|Sⁿ|` over the sphere with
its outward-normal orientation. -/
theorem integralTopForm_sphereOrientation_sphereVolumeForm :
    integralTopForm o.sphereOrientation o.sphereVolumeForm.val = roundSphereVolume n := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  rw [sphereVolumeForm_eq_riemannianVolumeForm, integralTopForm_riemannianVolumeForm,
    riemannianTotalVolume_sphere]

end Orientation
