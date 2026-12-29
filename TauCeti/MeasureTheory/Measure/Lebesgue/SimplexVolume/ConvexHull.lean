/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Convex.CoordinateSimplex
import TauCeti.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.MeasureTheory.Measure.Lebesgue.Weighted.Orthant

/-!
# The volume of a simplex with given vertices

The convex hull of `n + 1` points `p, v₁, …, vₙ` in an `n`-dimensional real space has measure
`|det (v₁ - p, …, vₙ - p)| / n!`, relative to the measure of the parallelepiped of the basis in
which the determinant is taken. The points may be affinely dependent; then both sides are zero.

## Main statement

* `MeasureTheory.Measure.addHaar_convexHull_insert_range`: the formula, for every additive
  Haar measure.
-/

public section

open MeasureTheory Set TauCeti
open scoped ENNReal Nat

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For the Haar measure that gives the parallelepiped of a basis `b` measure one, the convex hull
of `p` and the points `v i` has measure `|det (v i - p)| / n!`, where `n` is the dimension and the
determinant is taken in `b`. -/
private theorem basis_addHaar_convexHull_insert_range (b : Module.Basis ι ℝ E) (p : E) (v : ι → E) :
    b.addHaar (convexHull ℝ (insert p (range v))) =
      ENNReal.ofReal |b.det fun i ↦ v i - p| / (Fintype.card ι)! := by
  have := b.finiteDimensional_of_finite
  set e := b.equiv (Pi.basisFun ℝ ι) (Equiv.refl ι)
  set f := b.constr ℝ fun i ↦ v i - p
  -- The simplex is a translate of the image of the coordinate simplex under two linear maps.
  have himage : convexHull ℝ (insert p (range v)) =
      (· + p) '' (f '' (e ⁻¹' coordinateSimplex ι)) := by
    have he (i : ι) : e.symm (Pi.single i 1) = b i := e.symm_apply_eq.2 <| by
      rw [b.equiv_apply, Equiv.refl_apply, Pi.basisFun_apply]
    have h := ((AffineEquiv.vaddConst ℝ p).toAffineMap.comp
      (f ∘ₗ e.symm.toLinearMap).toAffineMap).image_convexHull
        (insert 0 (range fun i : ι ↦ (Pi.single i 1 : ι → ℝ)))
    rw [convexHull_insert_zero_range_single, image_insert_eq, ← range_comp] at h
    rw [← LinearEquiv.image_symm_eq_preimage, image_image, image_image]
    convert h.symm using 3
    · simp
    · exact congrArg range (funext fun i ↦ by simp [he, f])
    · simp
  have hvol : b.addHaar (e ⁻¹' coordinateSimplex ι) = ((Fintype.card ι)! : ℝ≥0∞)⁻¹ := by
    rw [(b.measurePreserving_equiv _ _).measure_preimage
      (isClosed_coordinateSimplex ι).measurableSet.nullMeasurableSet,
      Module.Basis.addHaar_basisFun, volume_coordinateSimplex]
  have hdet : b.det (fun i ↦ v i - p) = LinearMap.det f := by
    simpa [f, Function.comp_def, b.det_self] using b.det_comp f b
  rw [himage, image_add_right, measure_preimage_add_right, Measure.addHaar_image_linearMap, hvol,
    hdet, div_eq_mul_inv]

/-- The convex hull of `p` and the points `v i` has measure `|det (v i - p)| / n!` times that of the
parallelepiped of a basis `b`, where `n` is the dimension and the determinant is taken in `b`. -/
theorem MeasureTheory.Measure.addHaar_convexHull_insert_range (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Module.Basis ι ℝ E) (p : E) (v : ι → E) :
    μ (convexHull ℝ (insert p (range v))) =
      ENNReal.ofReal |b.det fun i ↦ v i - p| / (Fintype.card ι)! * μ (parallelepiped ℝ b) := by
  have := b.finiteDimensional_of_finite
  conv_lhs => rw [μ.addHaarMeasure_unique b.parallelepiped, ← b.addHaar_def]
  rw [smul_apply, basis_addHaar_convexHull_insert_range, smul_eq_mul, mul_comm,
    b.coe_parallelepiped]
