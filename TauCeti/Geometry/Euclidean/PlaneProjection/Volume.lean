/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Geometry.Euclidean.PlaneProjection.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Areas of sets described by two projections of the plane

If `θ` and `φ` are not congruent modulo `π`, the two projections `TauCeti.planeLineProj θ` and
`TauCeti.planeLineProj φ` are linear coordinates on the Euclidean plane, and the change from the
standard coordinates to these has determinant `sin (φ - θ)`. Hence the set of points whose two
projections lie in given sets of reals has the area of their product divided by `|sin (φ - θ)|`.

For two open intervals this is the area of the parallelogram in which two strips meet: strips of
widths `a` and `b` whose directions make the angle `φ - θ` meet in a parallelogram of area
`a b / |sin (φ - θ)|`.

## Main results

* `TauCeti.volume_preimage_planeLineProj_inter`: the area of
  `planeLineProj θ ⁻¹' s ∩ planeLineProj φ ⁻¹' t`.
* `TauCeti.measurePreserving_planeLineProj_prodMk`: the projections in two orthogonal directions are
  volume-preserving coordinates, and `TauCeti.measurePreserving_toLp_planeLineProj` is the inverse
  statement for the point with given coordinates.
-/

public section

open MeasureTheory Set
open scoped Real

namespace TauCeti

/-- The set of points of the plane whose projections in the directions `θ` and `φ` lie in `s` and
in `t` has area `volume s * volume t / |sin (φ - θ)|`. No measurability is needed. -/
theorem volume_preimage_planeLineProj_inter {θ φ : ℝ} (h : Real.sin (φ - θ) ≠ 0) (s t : Set ℝ) :
    volume (planeLineProj θ ⁻¹' s ∩ planeLineProj φ ⁻¹' t) =
      ENNReal.ofReal |Real.sin (φ - θ)|⁻¹ * (volume s * volume t) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    !![Real.cos θ, Real.sin θ; Real.cos φ, Real.sin φ]
  have hdet : LinearMap.det A.mulVecLin = Real.sin (φ - θ) := by
    rw [Matrix.det_mulVecLin, Matrix.det_fin_two_of, Real.sin_sub]
    ring
  have hpre : planeLineProj θ ⁻¹' s ∩ planeLineProj φ ⁻¹' t =
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' (A.mulVecLin ⁻¹' univ.pi ![s, t]) := by
    ext x
    simp [A, Fin.forall_fin_two, Matrix.vecHead, Matrix.vecTail]
  rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _).measure_preimage_equiv,
    Measure.addHaar_preimage_linearMap _ (by rwa [hdet]), hdet, volume_pi_pi, abs_inv]
  simp [Fin.prod_univ_two]

/-- The projections in two orthogonal directions are coordinates on the plane that preserve
volume. -/
theorem measurePreserving_planeLineProj_prodMk (θ : ℝ) :
    MeasurePreserving fun x => (planeLineProj θ x, planeLineProj (θ + π / 2) x) := by
  have hm : Measurable fun x => (planeLineProj θ x, planeLineProj (θ + π / 2) x) := by fun_prop
  refine ⟨hm, (Measure.prod_eq fun s t hs ht => ?_).symm⟩
  rw [Measure.map_apply hm (hs.prod ht), mk_preimage_prod,
    volume_preimage_planeLineProj_inter (by simp)]
  simp

/-- The map sending `(t, u)` to the point with coordinates `t` and `u` along the directions `θ` and
`θ + π / 2` preserves volume. -/
theorem measurePreserving_toLp_planeLineProj (θ : ℝ) :
    MeasurePreserving fun p : ℝ × ℝ => (!₂[p.1 * Real.cos θ - p.2 * Real.sin θ,
      p.1 * Real.sin θ + p.2 * Real.cos θ] : EuclideanSpace ℝ (Fin 2)) := by
  have hm : Measurable fun p : ℝ × ℝ => (!₂[p.1 * Real.cos θ - p.2 * Real.sin θ,
      p.1 * Real.sin θ + p.2 * Real.cos θ] : EuclideanSpace ℝ (Fin 2)) := by fun_prop
  refine ⟨hm, ?_⟩
  have h := measurePreserving_planeLineProj_prodMk θ
  rw [← h.map_eq, Measure.map_map hm h.measurable]
  exact (congrArg (Measure.map · volume)
    (funext (toLp_planeLineProj_planeLineProj_add_pi_div_two θ))).trans Measure.map_id

end TauCeti
