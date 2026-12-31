/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Quasiregular.WithMetric
public import TauCeti.Geometry.Manifold.Riemannian.Coercive
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Relative.Basic
import TauCeti.Geometry.Manifold.Quasiregular.ContMDiff
import TauCeti.Geometry.Manifold.Riemannian.Jacobian.WithMetric
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Examples of quasiregular maps under a change of metrics

Let `g₀` be the flat metric of the Euclidean plane, with coordinates `(x, y)`.

**A metric that is not conformal to the flat one.** For a positive smooth function `p` of `x`, the
identity from the plane with `g₀` to the plane with `dx² + p(x)² dy²` has pointwise outer distortion
`max(1, p)² / p`
(`TauCeti.QuasiregularWithMetricExamples.outerDistortion_mfderiv_stretch`).

* For `p = 2` the outer distortion is `2`
  (`TauCeti.QuasiregularWithMetricExamples.outerDistortion_stretch_two`). As
  `|v|² ≤ dx² + 4 dy² ≤ 4 |v|²`, the comparison bound
  `TauCeti.Manifold.Orientation.outerDistortion_withMetric_le` gives `2² = 4`.
* For `p = eˣ` the pointwise outer distortion is `e^|x|`, and the identity is not quasiregular
  (`TauCeti.QuasiregularWithMetricExamples.not_isQuasiregularMap_stretch_exp`). So on a noncompact
  manifold the quasiregular maps depend on the metrics.

**A conformal metric.** For every positive analytic function `u`, bounded or not, the identity from
the plane with `g₀` to the plane with `u g₀` has outer distortion `1`
(`TauCeti.QuasiregularWithMetricExamples.outerDistortion_rescale`). For `u = e^{2x}` the metrics are
not comparable, so this does not follow from the comparison bound.
-/

public section

noncomputable section

open Bundle MeasureTheory Module Bundle.ContMDiffRiemannianMetric
open scoped ContDiff ENNReal Manifold

namespace TauCeti.QuasiregularWithMetricExamples

open WithMetric Manifold.Orientation

/-- The Euclidean plane. -/
local notation "𝔼²" => EuclideanSpace ℝ (Fin 2)

/-- The flat metric of the Euclidean plane. -/
local notation "g₀" => riemannianMetricVectorSpace 𝔼²

/-- The bilinear form `dx² + s² dy²`. -/
private def stretchForm (s : ℝ) : 𝔼² →L[ℝ] 𝔼² →L[ℝ] ℝ :=
  (EuclideanSpace.proj 0 : 𝔼² →L[ℝ] ℝ).smulRight (EuclideanSpace.proj 0 : 𝔼² →L[ℝ] ℝ) +
    s ^ 2 • (EuclideanSpace.proj 1 : 𝔼² →L[ℝ] ℝ).smulRight (EuclideanSpace.proj 1 : 𝔼² →L[ℝ] ℝ)

private theorem stretchForm_apply (s : ℝ) (v w : 𝔼²) :
    stretchForm s v w = v 0 * w 0 + s ^ 2 * (v 1 * w 1) := by
  simp [stretchForm]

private theorem contDiff_add_sq_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (a b : X) : ContDiff ℝ ∞ fun s : ℝ ↦ a + s ^ 2 • b := by
  fun_prop

private theorem contDiff_stretchForm : ContDiff ℝ ∞ stretchForm :=
  contDiff_add_sq_smul _ _

private theorem isCoercive_stretchForm {s : ℝ} (hs : 0 < s) : IsCoercive (stretchForm s) := by
  refine ⟨min 1 (s ^ 2), lt_min one_pos (pow_pos hs 2), fun v ↦ ?_⟩
  rw [stretchForm_apply, mul_assoc, ← sq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, mul_add]
  have h₀ := mul_le_mul_of_nonneg_right (min_le_left 1 (s ^ 2)) (sq_nonneg (v 0))
  have h₁ := mul_le_mul_of_nonneg_right (min_le_right 1 (s ^ 2)) (sq_nonneg (v 1))
  linarith

variable {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (hpos : ∀ x, 0 < p x)

/-- The metric `dx² + p(x)² dy²` on the plane. -/
def stretchMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, 𝔼²) ∞ 𝔼² (fun q : 𝔼² ↦ TangentSpace 𝓘(ℝ, 𝔼²) q) :=
  coerciveRiemannianMetric (fun q : 𝔼² ↦ stretchForm (p (q 0)))
    (contDiff_stretchForm.comp (hp.comp (EuclideanSpace.proj 0 : 𝔼² →L[ℝ] ℝ).contDiff))
    (fun q v w ↦ by rw [stretchForm_apply, stretchForm_apply]; ring)
    fun q ↦ isCoercive_stretchForm (hpos (q 0))

/-- The metric `dx² + p(x)² dy²` in coordinates. -/
@[simp]
theorem stretchMetric_inner (q : 𝔼²) (v w : TangentSpace 𝓘(ℝ, 𝔼²) q) :
    (stretchMetric hp hpos).inner q v w =
      NormedSpace.fromTangentSpace q v 0 * NormedSpace.fromTangentSpace q w 0 +
        p (q 0) ^ 2 *
          (NormedSpace.fromTangentSpace q v 1 * NormedSpace.fromTangentSpace q w 1) := by
  rw [stretchMetric]
  exact (coerciveRiemannianMetric_inner _ _ _ _ q v w).trans (stretchForm_apply _ _ _)

/-- The volume density of `dx² + p(x)² dy²` relative to the flat metric is `p`. -/
@[simp]
theorem relativeVolumeDensity_stretchMetric (q : 𝔼²) :
    relativeVolumeDensity g₀ (stretchMetric hp hpos) q = p (q 0) := by
  let b : Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, 𝔼²) q) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map
      (NormedSpace.fromTangentSpace q).symm.toLinearEquiv
  have hb (i : Fin 2) : NormedSpace.fromTangentSpace q (b i) = EuclideanSpace.single i (1 : ℝ) := by
    simp [b]
  rw [b.relativeVolumeDensity_eq_sqrt_det_of_orthonormal fun i j ↦ ?_]
  · rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, stretchMetric_inner, hb]
    simp [Real.sqrt_sq (hpos _).le]
  · rw [riemannianMetricVectorSpace_inner, hb, hb, ← EuclideanSpace.basisFun_apply,
      ← EuclideanSpace.basisFun_apply]
    exact (EuclideanSpace.basisFun (Fin 2) ℝ).inner_eq_ite i j

variable (o : Orientation ℝ 𝔼² (Fin 2)) (hn : Fintype.card (Fin 2) = finrank ℝ 𝔼²)

/-- The orientation of the plane as a manifold given by `o`. -/
local notation "oE" => Manifold.Orientation.model (I := 𝓘(ℝ, 𝔼²)) o hn

/-- The identity from the plane with the flat metric to the plane with `dx² + p(x)² dy²`. -/
local notation "stretch" => diffeomorphWithMetric g₀ (stretchMetric hp hpos) 1

/-- A tangent vector of the plane carrying the flat metric, as a vector of the plane. -/
private def planeVector (q : WithMetric g₀) (v : TangentSpace 𝓘(ℝ, 𝔼²) q) : 𝔼² :=
  NormedSpace.fromTangentSpace q.ofWithMetric (mfderiv 𝓘(ℝ, 𝔼²) 𝓘(ℝ, 𝔼²) ofWithMetric q v)

private theorem exists_planeVector_eq (q : WithMetric g₀) (w : 𝔼²) : ∃ v, planeVector q v = w := by
  refine ⟨mfderiv 𝓘(ℝ, 𝔼²) 𝓘(ℝ, 𝔼²) (toWithMetric g₀) q.ofWithMetric
    ((NormedSpace.fromTangentSpace q.ofWithMetric).symm w), ?_⟩
  exact (congrArg (NormedSpace.fromTangentSpace q.ofWithMetric)
    (mfderiv_ofWithMetric_mfderiv_toWithMetric q.ofWithMetric _)).trans
      (ContinuousLinearEquiv.apply_symm_apply _ _)

/-- The norm of a tangent vector for `dx² + p(x)² dy²`, in coordinates. -/
private theorem norm_sq_mfderiv_stretch (q : WithMetric g₀) (v : TangentSpace 𝓘(ℝ, 𝔼²) q) :
    ‖mfderiv 𝓘(ℝ, 𝔼²) 𝓘(ℝ, 𝔼²) stretch q v‖ ^ 2 =
      planeVector q v 0 ^ 2 + p (q.ofWithMetric 0) ^ 2 * planeVector q v 1 ^ 2 := by
  rw [norm_sq_mfderiv_diffeomorphWithMetric (stretchMetric hp hpos) one_ne_zero,
    stretchMetric_inner, ← sq, ← sq, planeVector]

/-- The norm of a tangent vector for the flat metric, in coordinates. -/
private theorem norm_sq_flat (q : WithMetric g₀) (v : TangentSpace 𝓘(ℝ, 𝔼²) q) :
    ‖v‖ ^ 2 = planeVector q v 0 ^ 2 + planeVector q v 1 ^ 2 := by
  rw [norm_sq_eq_inner, riemannianMetricVectorSpace_inner, real_inner_self_eq_norm_sq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, planeVector]

/-- The differential of the identity from the plane with the flat metric to the plane with
`dx² + p(x)² dy²` has operator norm `max(1, p)`. -/
private theorem norm_mfderiv_stretch (q : WithMetric g₀) :
    ‖mfderiv 𝓘(ℝ, 𝔼²) 𝓘(ℝ, 𝔼²) stretch q‖ = max 1 (p (q.ofWithMetric 0)) := by
  set s := p (q.ofWithMetric 0)
  have hs : 0 < s := hpos _
  set A := mfderiv 𝓘(ℝ, 𝔼²) 𝓘(ℝ, 𝔼²) stretch q
  have hle (w : 𝔼²) : √(w 0 ^ 2 + s ^ 2 * w 1 ^ 2) ≤ ‖A‖ * √(w 0 ^ 2 + w 1 ^ 2) := by
    obtain ⟨v, rfl⟩ := exists_planeVector_eq q w
    rw [← norm_sq_mfderiv_stretch hp hpos q v, ← norm_sq_flat, Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (norm_nonneg _)]
    exact A.le_opNorm v
  refine le_antisymm (A.opNorm_le_bound (by positivity) fun v ↦ ?_) (max_le ?_ ?_)
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, norm_sq_flat, mul_add, norm_sq_mfderiv_stretch]
    refine add_le_add ?_ ?_
    · exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (le_max_left _ _))
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le (le_max_right _ _) 2) (sq_nonneg _)
  · simpa using hle (EuclideanSpace.single 0 1)
  · simpa [Real.sqrt_sq hs.le] using hle (EuclideanSpace.single 1 1)

/-- **The pointwise outer distortion** of the identity from the plane with the flat metric to the
plane with `dx² + p(x)² dy²` is `max(1, p)² / p`. -/
theorem outerDistortion_mfderiv_stretch (q : WithMetric g₀) :
    letI := ((oE).withMetric g₀).fact_finrank_tangentSpace q
    letI := ((oE).withMetric (stretchMetric hp hpos)).fact_finrank_tangentSpace (stretch q)
    (((oE).withMetric g₀).orientationAt q).outerDistortion
      (((oE).withMetric (stretchMetric hp hpos)).orientationAt (stretch q))
      (mfderiv 𝓘(ℝ, 𝔼²) 𝓘(ℝ, 𝔼²) stretch q).toLinearMap =
        ENNReal.ofReal (max 1 (p (q.ofWithMetric 0)) ^ 2 / p (q.ofWithMetric 0)) := by
  let := ((oE).withMetric g₀).fact_finrank_tangentSpace q
  let := ((oE).withMetric (stretchMetric hp hpos)).fact_finrank_tangentSpace (stretch q)
  have hJ : (((oE).withMetric g₀).orientationAt q).orientedJacobian
      (((oE).withMetric (stretchMetric hp hpos)).orientationAt (stretch q))
      (mfderiv 𝓘(ℝ, 𝔼²) 𝓘(ℝ, 𝔼²) stretch q).toLinearMap = p (q.ofWithMetric 0) :=
    (orientedJacobianAlong_apply q).symm.trans <|
      (orientedJacobianAlong_diffeomorphWithMetric g₀ (stretchMetric hp hpos) (oE) q).trans
        (relativeVolumeDensity_stretchMetric hp hpos _)
  rw [_root_.Orientation.outerDistortion_of_pos _ _ (hJ.symm ▸ hpos _), hJ,
    LinearMap.toContinuousLinearMap_coe, norm_mfderiv_stretch]

/-- The outer distortion of the identity from the plane with the flat metric to the plane with
`dx² + p(x)² dy²` is the least bound, at least one, of `max(1, p)² / p`. -/
theorem outerDistortion_stretch_le_iff {C : ℝ≥0∞} :
    ((oE).withMetric g₀).outerDistortion ((oE).withMetric (stretchMetric hp hpos)) stretch ≤ C ↔
      1 ≤ C ∧ ∀ x, ENNReal.ofReal (max 1 (p x) ^ 2 / p x) ≤ C := by
  rw [(stretch).contMDiff.outerDistortion_le_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, fun h q ↦ ?_⟩
  · have hx := h (toWithMetric g₀ !₂[x, 0])
    rw [outerDistortion_mfderiv_stretch] at hx
    simpa using hx
  · rw [outerDistortion_mfderiv_stretch]
    exact h _

/-- **The metric `dx² + 4 dy²`.** The identity from the flat plane to the plane with this metric has
outer distortion `2`. -/
theorem outerDistortion_stretch_two :
    ((oE).withMetric g₀).outerDistortion
      ((oE).withMetric (stretchMetric (p := fun _ ↦ 2) contDiff_const fun _ ↦ two_pos))
      (diffeomorphWithMetric g₀
        (stretchMetric (p := fun _ ↦ 2) contDiff_const fun _ ↦ two_pos) 1) = 2 := by
  have h2 : ENNReal.ofReal (max 1 (2 : ℝ) ^ 2 / 2) = 2 := by
    rw [max_eq_right one_le_two]
    norm_num
  refine le_antisymm ((outerDistortion_stretch_le_iff (p := fun _ ↦ 2) contDiff_const _ o hn).mpr
    ⟨one_le_two, fun _ ↦ h2.le⟩) ?_
  exact h2.symm.le.trans (((outerDistortion_stretch_le_iff (p := fun _ ↦ 2) contDiff_const _ o
    hn).mp le_rfl).2 0)

/-- The function `max(1, eˣ)² / eˣ` is `e^|x|`. -/
theorem max_one_exp_sq_div_exp (x : ℝ) :
    max 1 (Real.exp x) ^ 2 / Real.exp x = Real.exp |x| := by
  rw [div_eq_iff (Real.exp_pos x).ne', ← Real.exp_add]
  rcases le_total 0 x with hx | hx
  · rw [max_eq_right (Real.one_le_exp hx), abs_of_nonneg hx, ← Real.exp_natCast_mul]
    ring_nf
  · rw [max_eq_left (Real.exp_le_one_iff.mpr hx), abs_of_nonpos hx]
    simp

/-- **The metric `dx² + e^{2x} dy²`.** The identity from the flat plane to the plane with this
metric is not quasiregular: its pointwise outer distortion is `e^|x|`. -/
theorem not_isQuasiregularMap_stretch_exp :
    ¬ IsQuasiregularMap ((oE).withMetric g₀)
      ((oE).withMetric (stretchMetric Real.contDiff_exp Real.exp_pos))
      (diffeomorphWithMetric g₀ (stretchMetric Real.contDiff_exp Real.exp_pos) 1) := by
  rw [isQuasiregularMap_iff_outerDistortion_lt_top, not_lt_top_iff]
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  have h := ((outerDistortion_stretch_le_iff Real.contDiff_exp Real.exp_pos o hn).mp le_rfl).2 r
  rw [max_one_exp_sq_div_exp, NNReal.abs_eq] at h
  rw [← ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.ofReal_le_ofReal ((le_add_of_nonneg_right zero_le_one).trans
    (Real.add_one_le_exp _))).trans h

/-- **Conformal metrics.** For every positive analytic function `u`, the identity from the flat
plane to the plane with the metric `u g₀` has outer distortion one. -/
theorem outerDistortion_rescale {u : 𝔼² → ℝ} (hu : ContMDiff 𝓘(ℝ, 𝔼²) 𝓘(ℝ) ω u)
    (hu₀ : ∀ q, 0 < u q) :
    ((oE).withMetric g₀).outerDistortion ((oE).withMetric ((g₀).rescale u hu hu₀))
      (diffeomorphWithMetric g₀ ((g₀).rescale u hu hu₀) 1) = 1 :=
  outerDistortion_diffeomorphWithMetric_eq_one_of_inner_eq_mul (c := u) fun q v ↦ by
    simp [rescale_inner]

end TauCeti.QuasiregularWithMetricExamples
