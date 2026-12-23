/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Geometry.Manifold.Complex.Ball.KahlerForm
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import TauCeti.Analysis.InnerProductSpace.SesquilinearForm
import TauCeti.MeasureTheory.Integral.ComapSubtype

/-!
# The volume of the complex hyperbolic metric of the unit ball

The Riemannian volume of the metric of the Kähler form `ω = -i∂∂bar log (1 - ‖x‖²)` on the open unit
ball of `ℂⁿ` (`TauCeti.ComplexUnitBall.riemannianMetric`) is `2ⁿ (1 - ‖x‖²)^(-(n + 1))` times
Lebesgue measure. The metric is `2 Re h` for the Levi form `h` of the Kähler potential, so in a real
orthonormal basis of `ℂⁿ` its Gram determinant is the real determinant of the complex-linear
endomorphism `2 h`, which is the square of `det (2 h) = 2ⁿ (1 - ‖x‖²)^(-(n + 1))`.

## Main results

* `TauCeti.ComplexUnitBall.riemannianVolume_eq_withDensity`: the Riemannian volume of the ball is
  `2ⁿ (1 - ‖x‖²)^(-(n + 1))` times Lebesgue measure.
* `TauCeti.ComplexUnitBall.riemannianVolume_preimage_coe`: the volume of a subset of the ball as a
  Lebesgue integral over the corresponding subset of `ℂⁿ`.

## References

* W. M. Goldman, *Complex Hyperbolic Geometry*, Oxford Mathematical Monographs, Oxford University
  Press (1999), Chapter 3.
-/

public section

open Bundle MeasureTheory Set
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace TauCeti.ComplexUnitBall

variable {ι : Type*} [Fintype ι]

/-- The Gram determinant of the complex hyperbolic metric at `x`, in a real orthonormal basis of
`ℂⁿ`, is `(2ⁿ (1 - ‖x‖²)^(-(n + 1)))²`. -/
private theorem det_riemannianMetric {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : OrthonormalBasis κ ℝ (EuclideanSpace ℂ ι)) (x : ComplexUnitBall (EuclideanSpace ℂ ι)) :
    (Matrix.of fun i j ↦ riemannianMetric.inner x (b i) (b j)).det =
      (2 ^ Fintype.card ι / (1 - ‖(x : EuclideanSpace ℂ ι)‖ ^ 2) ^ (Fintype.card ι + 1)) ^ 2 := by
  classical
  have h : (Matrix.of fun i j ↦ riemannianMetric.inner x (b i) (b j)) =
      Matrix.of fun i j ↦ (((2 : ℂ) • manifoldLeviForm (EuclideanSpace ℂ ι) kahlerPotential x)
        (b i) (b j)).re := by
    ext i j
    rw [Matrix.of_apply, Matrix.of_apply, riemannianMetric_inner,
      ← manifoldLeviForm_kahlerPotential]
    simp
  rw [h, LinearMap.det_re_eq_normSq_det_toMatrix₂ b (EuclideanSpace.basisFun ι ℂ), map_smul,
    Matrix.det_smul, det_toMatrix₂_manifoldLeviForm_kahlerPotential, Complex.normSq_mul]
  simp only [map_pow, Complex.normSq_ofNat, Complex.normSq_ofReal, mul_pow]
  ring

private theorem riemannianVolume_preimage_coe_of_measurableSet {s : Set (EuclideanSpace ℂ ι)}
    (hs : MeasurableSet s) (hs1 : s ⊆ Metric.ball 0 1) :
    riemannianVolume 𝓘(ℝ, EuclideanSpace ℂ ι) (ComplexUnitBall (EuclideanSpace ℂ ι))
        (coe ⁻¹' s) =
      ∫⁻ x in s, ENNReal.ofReal (2 ^ Fintype.card ι /
        (1 - ‖x‖ ^ 2) ^ (Fintype.card ι + 1)) := by
  classical
  have hs' {x} (hx : x ∈ s) : ‖x‖ < 1 := mem_ball_zero_iff.1 (hs1 hx)
  let b := stdOrthonormalBasis ℝ (EuclideanSpace ℂ ι)
  -- Parametrize the ball by the inverse of its chart at the origin.
  let e := chartAt (EuclideanSpace ℂ ι) (0 : ComplexUnitBall (EuclideanSpace ℂ ι))
  have hse : s ⊆ e.target := hs1.trans_eq (chartAt_target 0).symm
  have himage : e.symm '' s = coe ⁻¹' s := by
    rw [e.symm_image_eq_source_inter_preimage hse, chartAt_source, univ_inter]
    exact congrArg (· ⁻¹' s) (funext (chartAt_apply 0))
  have key := b.toBasis.setLIntegral_riemannianVolume_image_of_injOn
    (I := 𝓘(ℝ, EuclideanSpace ℂ ι)) rfl hs (e.symm.injOn.mono hse)
    (fun x hx ↦ mdifferentiableAt_atlas_symm (chart_mem_atlas _ _) (hse hx)) (fun _ ↦ 1)
  rw [setLIntegral_one, himage, b.addHaar_eq_volume] at key
  rw [key]
  refine setLIntegral_congr_fun hs fun x hx ↦ ?_
  have hJ := riemannianMetric.riemannianJacobian_eq_sqrt_det_inner b.toBasis e.symm x
  have hpos : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x, hs' hx]
  have hdet := det_riemannianMetric b (e.symm x)
  rw [coe_chartAt_symm 0 (hs' hx)] at hdet
  simp only [e, mfderiv_chartAt_symm_apply 0 (hs' hx), OrthonormalBasis.coe_toBasis] at hJ
  rw [mul_one]
  congr 1
  -- Two identifications hold by definition here. `hJ` is stated for the bundle metric
  -- `⟨riemannianMetric.toRiemannianMetric⟩`, which is `instRiemannianBundle`; and it takes the Gram
  -- matrix of tangent vectors, while `hdet` takes that of vectors of the model space, which
  -- `TangentSpace` is.
  exact hJ.trans <| (congrArg Real.sqrt hdet).trans (Real.sqrt_sq (by positivity))

/-- **The volume of the complex hyperbolic metric of the ball** is `2ⁿ (1 - ‖x‖²)^(-(n + 1))` times
Lebesgue measure. -/
theorem riemannianVolume_eq_withDensity :
    riemannianVolume 𝓘(ℝ, EuclideanSpace ℂ ι) (ComplexUnitBall (EuclideanSpace ℂ ι)) =
      ((volume : Measure (EuclideanSpace ℂ ι)).comap coe).withDensity fun x ↦
        ENNReal.ofReal (2 ^ Fintype.card ι /
          (1 - ‖(x : EuclideanSpace ℂ ι)‖ ^ 2) ^ (Fintype.card ι + 1)) := by
  have he := measurableEmbedding_coe (E := EuclideanSpace ℂ ι)
  ext t ht
  have hrange : coe '' t ⊆ Metric.ball (0 : EuclideanSpace ℂ ι) 1 :=
    range_coe (E := EuclideanSpace ℂ ι) ▸ image_subset_range _ _
  have h := riemannianVolume_preimage_coe_of_measurableSet (he.measurableSet_image.2 ht) hrange
  rw [preimage_image_eq _ coe_injective] at h
  rw [h, withDensity_apply _ ht,
    ← he.setLIntegral_comap_of_subset_range (hrange.trans_eq range_coe.symm),
    preimage_image_eq _ coe_injective]

/-- **The volume of a subset of the ball for the complex hyperbolic metric**: for a set `s` of
points of norm less than `1` it is the Lebesgue integral over `s` of `2ⁿ (1 - ‖x‖²)^(-(n + 1))`. -/
theorem riemannianVolume_preimage_coe {s : Set (EuclideanSpace ℂ ι)}
    (hs : s ⊆ Metric.ball 0 1) :
    riemannianVolume 𝓘(ℝ, EuclideanSpace ℂ ι) (ComplexUnitBall (EuclideanSpace ℂ ι))
        (coe ⁻¹' s) =
      ∫⁻ x in s, ENNReal.ofReal (2 ^ Fintype.card ι /
        (1 - ‖x‖ ^ 2) ^ (Fintype.card ι + 1)) := by
  rw [riemannianVolume_eq_withDensity, withDensity_apply',
    ← measurableEmbedding_coe.setLIntegral_comap_of_subset_range (hs.trans_eq range_coe.symm)]

end TauCeti.ComplexUnitBall
