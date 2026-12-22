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
import TauCeti.LinearAlgebra.Complex.Determinant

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

/-- **The Gram determinant of the real part of a sesquilinear form.** In a real orthonormal basis of
`ℂⁿ`, the determinant of the real part of a sesquilinear form `L` is the squared norm of the
determinant of the matrix of `L` in the standard basis. -/
private theorem det_re_sesquilinear [DecidableEq ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : OrthonormalBasis κ ℝ (EuclideanSpace ℂ ι))
    (L : EuclideanSpace ℂ ι →ₗ⋆[ℂ] EuclideanSpace ℂ ι →ₗ[ℂ] ℂ) :
    (Matrix.of fun i j ↦ (L (b i) (b j)).re).det =
      Complex.normSq (LinearMap.toMatrix₂ (EuclideanSpace.basisFun ι ℂ).toBasis
        (EuclideanSpace.basisFun ι ℂ).toBasis L).det := by
  set c := EuclideanSpace.basisFun ι ℂ
  -- The endomorphism `A` with `L v w = ⟪v, A w⟫`.
  let A : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι :=
    Matrix.toLin c.toBasis c.toBasis (LinearMap.toMatrix₂ c.toBasis c.toBasis L)
  have hA (v w : EuclideanSpace ℂ ι) : L v w = inner ℂ v (A w) := by
    have h : L = (innerₛₗ ℂ).compl₂ A := by
      refine LinearMap.ext_basis c.toBasis c.toBasis fun i j ↦ ?_
      rw [LinearMap.compl₂_apply, innerₛₗ_apply_apply, Matrix.toLin_self]
      simp only [OrthonormalBasis.coe_toBasis, inner_sum, inner_smul_right,
        orthonormal_iff_ite.1 c.orthonormal, LinearMap.toMatrix₂_apply]
      simp
    rw [h, LinearMap.compl₂_apply, innerₛₗ_apply_apply]
  have hM : (Matrix.of fun i j ↦ (L (b i) (b j)).re) =
      LinearMap.toMatrix b.toBasis b.toBasis (A.restrictScalars ℝ) := by
    ext i j
    rw [Matrix.of_apply, hA, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
    simp [PiLp.inner_apply]
  rw [hM, LinearMap.det_toMatrix, LinearMap.det_restrictScalars_eq_normSq,
    ← LinearMap.det_toMatrix c.toBasis A, LinearMap.toMatrix_toLin]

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
  rw [h, det_re_sesquilinear, map_smul, Matrix.det_smul,
    det_toMatrix₂_manifoldLeviForm_kahlerPotential, Complex.normSq_mul, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_pow, Complex.normSq_ofReal, Complex.normSq_ofReal]
  ring

/-- The parametrization of the ball by the points of `ℂⁿ` of norm less than `1`. -/
private def param (x : EuclideanSpace ℂ ι) : ComplexUnitBall (EuclideanSpace ℂ ι) :=
  (chartAt (EuclideanSpace ℂ ι) (0 : ComplexUnitBall (EuclideanSpace ℂ ι))).symm x

private theorem param_coe (x : ComplexUnitBall (EuclideanSpace ℂ ι)) :
    param (x : EuclideanSpace ℂ ι) = x := by
  have h := (chartAt (EuclideanSpace ℂ ι) (0 : ComplexUnitBall (EuclideanSpace ℂ ι))).left_inv
    (x := x) (by simp)
  rwa [chartAt_apply] at h

private theorem coe_param {x : EuclideanSpace ℂ ι} (hx : ‖x‖ < 1) :
    (param x : EuclideanSpace ℂ ι) = x := by
  simpa using congrArg coe (param_coe (mk x hx))

private theorem mdifferentiableAt_param {x : EuclideanSpace ℂ ι} (hx : ‖x‖ < 1) :
    MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℂ ι) 𝓘(ℝ, EuclideanSpace ℂ ι) param x := by
  set e := chartAt (EuclideanSpace ℂ ι) (0 : ComplexUnitBall (EuclideanSpace ℂ ι))
  have hx' : x ∈ e.target := by
    have h := e.map_source (x := mk x hx) (by simp [e])
    rwa [chartAt_apply, coe_mk] at h
  exact ((contMDiffOn_chart_symm (n := 1) x hx').contMDiffAt
    (e.open_target.mem_nhds hx')).mdifferentiableAt one_ne_zero

private theorem mfderiv_param {x : EuclideanSpace ℂ ι} (hx : ‖x‖ < 1) (v : EuclideanSpace ℂ ι) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℂ ι) 𝓘(ℝ, EuclideanSpace ℂ ι) param x v = v := by
  have h : coe ∘ param =ᶠ[nhds x] (id : EuclideanSpace ℂ ι → EuclideanSpace ℂ ι) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx)] with y hy
    exact coe_param (mem_ball_zero_iff.1 hy)
  have h' := mfderiv_coe_comp_apply (𝕜 := ℝ) (I := 𝓘(ℝ, EuclideanSpace ℂ ι)) (f := param)
    (x := x) v
  rw [h.mfderiv_eq, mfderiv_id] at h'
  exact h'.symm

private theorem riemannianVolume_preimage_coe_of_measurableSet {s : Set (EuclideanSpace ℂ ι)}
    (hs : MeasurableSet s) (hs1 : s ⊆ Metric.ball 0 1) :
    riemannianVolume 𝓘(ℝ, EuclideanSpace ℂ ι) (ComplexUnitBall (EuclideanSpace ℂ ι))
        (coe ⁻¹' s) =
      ∫⁻ x in s, ENNReal.ofReal (2 ^ Fintype.card ι /
        (1 - ‖x‖ ^ 2) ^ (Fintype.card ι + 1)) := by
  classical
  have hs' {x} (hx : x ∈ s) : ‖x‖ < 1 := mem_ball_zero_iff.1 (hs1 hx)
  let b := stdOrthonormalBasis ℝ (EuclideanSpace ℂ ι)
  have himage : param '' s = coe ⁻¹' s := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rwa [mem_preimage, coe_param (hs' hx)]
    · exact fun hy ↦ ⟨y, hy, param_coe y⟩
  have hinj : InjOn param s := fun x hx y hy hxy ↦ by
    rw [← coe_param (hs' hx), hxy, coe_param (hs' hy)]
  have key := b.toBasis.setLIntegral_riemannianVolume_image_of_injOn
    (I := 𝓘(ℝ, EuclideanSpace ℂ ι)) rfl hs hinj (fun x hx ↦ mdifferentiableAt_param (hs' hx))
    (fun _ ↦ 1)
  rw [setLIntegral_one, himage, b.addHaar_eq_volume] at key
  rw [key]
  refine setLIntegral_congr_fun hs fun x hx ↦ ?_
  have hJ := riemannianMetric.riemannianJacobian_eq_sqrt_det_inner b.toBasis param x
  have hpos : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x, hs' hx]
  have hdet := det_riemannianMetric b (param x)
  rw [coe_param (hs' hx)] at hdet
  simp only [mfderiv_param (hs' hx), OrthonormalBasis.coe_toBasis] at hJ
  rw [mul_one]
  congr 1
  exact hJ.trans <| (congrArg Real.sqrt hdet).trans (Real.sqrt_sq (by positivity))

/-- **The volume of the complex hyperbolic metric of the ball** is `2ⁿ (1 - ‖x‖²)^(-(n + 1))` times
Lebesgue measure. -/
theorem riemannianVolume_eq_withDensity :
    riemannianVolume 𝓘(ℝ, EuclideanSpace ℂ ι) (ComplexUnitBall (EuclideanSpace ℂ ι)) =
      ((volume : Measure (EuclideanSpace ℂ ι)).comap coe).withDensity fun x ↦
        ENNReal.ofReal (2 ^ Fintype.card ι /
          (1 - ‖(x : EuclideanSpace ℂ ι)‖ ^ 2) ^ (Fintype.card ι + 1)) := by
  have he := isOpenEmbedding_coe (E := EuclideanSpace ℂ ι) |>.measurableEmbedding
  ext t ht
  have hrange : coe '' t ⊆ Metric.ball (0 : EuclideanSpace ℂ ι) 1 :=
    range_coe (E := EuclideanSpace ℂ ι) ▸ image_subset_range _ _
  have h := riemannianVolume_preimage_coe_of_measurableSet (he.measurableSet_image.2 ht) hrange
  rw [preimage_image_eq _ coe_injective] at h
  rw [h, withDensity_apply _ ht, ← Measure.restrict_restrict_of_subset hrange,
    ← range_coe (E := EuclideanSpace ℂ ι), ← he.map_comap, he.restrict_map,
    preimage_image_eq _ coe_injective, he.lintegral_map]

/-- **The volume of a subset of the ball for the complex hyperbolic metric**: for a set `s` of
points of norm less than `1` it is the Lebesgue integral over `s` of `2ⁿ (1 - ‖x‖²)^(-(n + 1))`. -/
theorem riemannianVolume_preimage_coe {s : Set (EuclideanSpace ℂ ι)}
    (hs : s ⊆ Metric.ball 0 1) :
    riemannianVolume 𝓘(ℝ, EuclideanSpace ℂ ι) (ComplexUnitBall (EuclideanSpace ℂ ι))
        (coe ⁻¹' s) =
      ∫⁻ x in s, ENNReal.ofReal (2 ^ Fintype.card ι /
        (1 - ‖x‖ ^ 2) ^ (Fintype.card ι + 1)) := by
  have he := isOpenEmbedding_coe (E := EuclideanSpace ℂ ι) |>.measurableEmbedding
  have : SigmaFinite ((volume : Measure (EuclideanSpace ℂ ι)).comap coe) :=
    .of_map _ he.measurable.aemeasurable (by rw [he.map_comap]; infer_instance)
  rw [riemannianVolume_eq_withDensity, withDensity_apply',
    ← Measure.restrict_restrict_of_subset hs, ← range_coe (E := EuclideanSpace ℂ ι),
    ← he.map_comap, he.restrict_map, he.lintegral_map]

end TauCeti.ComplexUnitBall
