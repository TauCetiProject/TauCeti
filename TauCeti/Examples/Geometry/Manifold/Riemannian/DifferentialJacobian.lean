/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Jacobian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Conformal
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Relative.VolumeForm
import TauCeti.Analysis.Complex.Determinant

/-!
# Examples: Jacobians of maps between oriented Riemannian manifolds

Values of `TauCeti.orientedJacobianAlong` that fix its normalizations.

* The identity from `(M, o)` to `(M, -o)` has Jacobian `-1`
  (`TauCeti.DifferentialJacobianCheck.orientedJacobianAlong_id_neg`).
* A holomorphic function `f` on the flat plane has Jacobian `|f'|²`
  (`TauCeti.DifferentialJacobianCheck.orientedJacobianAlong_of_hasDerivAt`), so `z ↦ z²` has
  Jacobian `4 |z|²` (`TauCeti.DifferentialJacobianCheck.orientedJacobianAlong_sq`).
* The identity from the line with `dt²` to the line with `w(t)² dt²` has Jacobian `w`, the length
  stretch, by the change of metrics
  (`TauCeti.DifferentialJacobianCheck.orientedJacobianAlong_id_rescaledMetric`). It is `2` for the
  metric `4 dt²` (`TauCeti.DifferentialJacobianCheck.orientedJacobianAlong_id_four`).
* By the chart formula, the identity from the line with `dt²` to the line with `e²ᵗ dt²` has
  Jacobian `eᵗ` (`TauCeti.DifferentialJacobianCheck.orientedJacobianAlong_id_exp`): in the chart of
  the line it is positively oriented, its chart expression has determinant `1`, and the coordinate
  density of `e²ᵗ dt²` is `eᵗ` times that of `dt²`.
-/

public section

noncomputable section

open Bundle Module Set
open scoped ContDiff Manifold

namespace TauCeti.DifferentialJacobianCheck

/-- The identity from an oriented Riemannian manifold to the same manifold with the reversed
orientation has Jacobian `-1`. -/
theorem orientedJacobianAlong_id_neg {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle fun x : M ↦ TangentSpace I x] {n : ℕ}
    (o : Manifold.Orientation I M (Fin n)) (x : M) :
    orientedJacobianAlong o (-o) id (fun x ↦ mfderiv I I id x) x = -1 := by
  simp only [orientedJacobianAlong_neg_right, Pi.neg_apply, mfderiv_id, orientedJacobianAlong_id]

/-- A function `f` with complex derivative `f'` at `z` has Jacobian `|f'|²` there, for the flat
metric and either orientation of the plane. -/
theorem orientedJacobianAlong_of_hasDerivAt (o : Orientation ℝ ℂ (Fin 2)) {f : ℂ → ℂ} {z f' : ℂ}
    (hf : HasDerivAt f f' z) :
    orientedJacobianAlong (Manifold.Orientation.model (I := 𝓘(ℝ, ℂ)) o (by simp))
      (Manifold.Orientation.model (I := 𝓘(ℝ, ℂ)) o (by simp)) f
      (fun z ↦ mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z) z = ‖f'‖ ^ 2 := by
  rw [orientedJacobianAlong_model, mfderiv_eq_fderiv,
    (hf.hasFDerivAt.restrictScalars ℝ).fderiv]
  exact ContinuousLinearMap.det_restrictScalars_smulRight_one f'

/-- The map `z ↦ z²` of the flat plane has Jacobian `4 |z|²`. -/
theorem orientedJacobianAlong_sq (o : Orientation ℝ ℂ (Fin 2)) (z : ℂ) :
    orientedJacobianAlong (Manifold.Orientation.model (I := 𝓘(ℝ, ℂ)) o (by simp))
      (Manifold.Orientation.model (I := 𝓘(ℝ, ℂ)) o (by simp)) (fun z ↦ z ^ 2)
      (fun z ↦ mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ ↦ z ^ 2) z) z = 4 * ‖z‖ ^ 2 := by
  have h : HasDerivAt (fun z : ℂ ↦ z ^ 2) (2 * z) z := by
    simpa [pow_two, two_mul] using (hasDerivAt_id' z).fun_mul (hasDerivAt_id' z)
  rw [orientedJacobianAlong_of_hasDerivAt o h, norm_mul, Complex.norm_ofNat]
  ring

/-- The metric `w(t)² dt²` on the real line. -/
def rescaledMetric (w : ℝ → ℝ) (hw : ContDiff ℝ ω w) (hpos : ∀ t, 0 < w t) :
    ContMDiffRiemannianMetric 𝓘(ℝ) ω ℝ (fun t : ℝ ↦ TangentSpace 𝓘(ℝ) t) :=
  (riemannianMetricVectorSpace ℝ).rescale (fun t ↦ w t ^ 2) (hw.pow 2).contMDiff
    fun t ↦ pow_pos (hpos t) 2

/-- The volume density of `w(t)² dt²` relative to `dt²` is `w`. -/
theorem relativeVolumeDensity_rescaledMetric (w : ℝ → ℝ) (hw : ContDiff ℝ ω w)
    (hpos : ∀ t, 0 < w t) (t : ℝ) :
    ContMDiffRiemannianMetric.relativeVolumeDensity (riemannianMetricVectorSpace ℝ)
      (rescaledMetric w hw hpos) t = w t := by
  rw [rescaledMetric, ContMDiffRiemannianMetric.relativeVolumeDensity_rescale, finrank_self,
    Nat.cast_one, ← Real.sqrt_eq_rpow, Real.sqrt_sq (hpos t).le]

/-- The volume form of `w(t)² dt²` is `w` times that of `dt²`. -/
theorem riemannianVolumeForm_rescaledMetric (w : ℝ → ℝ) (hw : ContDiff ℝ ω w)
    (hpos : ∀ t, 0 < w t) (t : ℝ) :
    (letI : RiemannianBundle fun t : ℝ ↦ TangentSpace 𝓘(ℝ) t :=
        ⟨(rescaledMetric w hw hpos).toRiemannianMetric⟩;
      riemannianVolumeForm Manifold.Orientation.real t) =
      w t • (letI : RiemannianBundle fun t : ℝ ↦ TangentSpace 𝓘(ℝ) t :=
          ⟨(riemannianMetricVectorSpace ℝ).toRiemannianMetric⟩;
        riemannianVolumeForm Manifold.Orientation.real t) := by
  rw [ContMDiffRiemannianMetric.riemannianVolumeForm_eq_relativeVolumeDensity_smul
    (riemannianMetricVectorSpace ℝ) (rescaledMetric w hw hpos),
    relativeVolumeDensity_rescaledMetric]

/-- In the chart of the line at `t`, the coordinate density of `w(t)² dt²` is `w t` times that of
`dt²`. Both are Gram densities of the basis `Module.finBasis ℝ ℝ`. -/
theorem chartVolumeDensity_rescaledMetric (w : ℝ → ℝ) (hw : ContDiff ℝ ω w)
    (hpos : ∀ t, 0 < w t) (t : ℝ) :
    (letI : RiemannianBundle fun t : ℝ ↦ TangentSpace 𝓘(ℝ) t :=
        ⟨(rescaledMetric w hw hpos).toRiemannianMetric⟩;
      chartVolumeDensity (I := 𝓘(ℝ)) t t) =
      w t * (letI : RiemannianBundle fun t : ℝ ↦ TangentSpace 𝓘(ℝ) t :=
          ⟨(riemannianMetricVectorSpace ℝ).toRiemannianMetric⟩;
        chartVolumeDensity (I := 𝓘(ℝ)) t t) := by
  rw [← ContMDiffRiemannianMetric.chartVolumeDensity_toWithMetric (rescaledMetric w hw hpos),
    ← ContMDiffRiemannianMetric.chartVolumeDensity_toWithMetric (riemannianMetricVectorSpace ℝ),
    ContMDiffRiemannianMetric.chartVolumeDensity_toWithMetric_eq_mul _ _ (mem_chart_source ℝ t),
    relativeVolumeDensity_rescaledMetric]

/-- The chart of the line at `t` preserves orientations at `t`, for the standard orientation. -/
theorem isOrientationPreservingAt_extChartAt (t : ℝ) :
    Manifold.Orientation.real.IsOrientationPreservingAt
      (Manifold.Orientation.model (I := 𝓘(ℝ, ℝ)) (Basis.singleton (Fin 1) ℝ).orientation
        (by simp)) (extChartAt 𝓘(ℝ) t) t := by
  rw [extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    ← Manifold.Orientation.real_eq_model]
  exact Manifold.Orientation.isOrientationPreservingAt_id Manifold.Orientation.real t

/-- In the chart of the line at `t`, the identity has chart expression of determinant `1`. -/
theorem det_chartTangentHom_id (t : ℝ) :
    (chartTangentHom 𝓘(ℝ) 𝓘(ℝ) (chartAt ℝ t) (chartAt ℝ t) id
      (fun t ↦ mfderiv 𝓘(ℝ) 𝓘(ℝ) id t) (extChartAt 𝓘(ℝ) t t)).det = 1 := by
  have hid : ⇑((chartAt ℝ t).extend 𝓘(ℝ)) ∘ id ∘ ⇑((chartAt ℝ t).extend 𝓘(ℝ)).symm = id := by
    ext; simp [mfld_simps]
  rw [chartTangentHom_mfderiv (IsManifold.chart_mem_maximalAtlas t)
    (IsManifold.chart_mem_maximalAtlas t) (by simp [mfld_simps]) (by simp [mfld_simps])
    mdifferentiableAt_id, hid, fderiv_id, ContinuousLinearMap.det, ContinuousLinearMap.coe_id,
    LinearMap.det_id]

/-- `orientedJacobianAlong` for the metrics `g₁` on the source and `g₂` on the target. -/
local notation "J[" g₁ ", " g₂ "]" => orientedJacobianAlong (gM := g₁) (gN := g₂)

/-- The identity from the line with `dt²` to the line with `w(t)² dt²` has Jacobian `w`. -/
theorem orientedJacobianAlong_id_rescaledMetric (w : ℝ → ℝ) (hw : ContDiff ℝ ω w)
    (hpos : ∀ t, 0 < w t) (t : ℝ) :
    J[⟨(riemannianMetricVectorSpace ℝ).toRiemannianMetric⟩,
        ⟨(rescaledMetric w hw hpos).toRiemannianMetric⟩]
      Manifold.Orientation.real Manifold.Orientation.real id
      (fun t ↦ mfderiv 𝓘(ℝ) 𝓘(ℝ) id t) t = w t := by
  let g : RiemannianBundle fun t : ℝ ↦ TangentSpace 𝓘(ℝ) t :=
    ⟨(riemannianMetricVectorSpace ℝ).toRiemannianMetric⟩
  refine (orientedJacobianAlong_eq_div_mul_of_riemannianVolumeForm_eq (ρM := 1) (ρN := w t) g g g _
    (one_smul ℝ _).symm (riemannianVolumeForm_rescaledMetric w hw hpos t)).trans ?_
  simp only [mfderiv_id, orientedJacobianAlong_id, div_one, mul_one]

/-- The identity from the line with `dt²` to the line with `4 dt²` has Jacobian `2`. -/
theorem orientedJacobianAlong_id_four (t : ℝ) :
    J[⟨(riemannianMetricVectorSpace ℝ).toRiemannianMetric⟩,
        ⟨(rescaledMetric (fun _ ↦ 2) contDiff_const fun _ ↦ two_pos).toRiemannianMetric⟩]
      Manifold.Orientation.real Manifold.Orientation.real id
      (fun t ↦ mfderiv 𝓘(ℝ) 𝓘(ℝ) id t) t = 2 :=
  orientedJacobianAlong_id_rescaledMetric _ _ _ t

/-- **The chart formula on the line.** The identity from the line with `dt²` to the line with
`e²ᵗ dt²` has Jacobian `eᵗ`: in the chart of the line at `t` the chart expression has determinant
`1` and the ratio of the coordinate densities is `eᵗ`. -/
theorem orientedJacobianAlong_id_exp (t : ℝ) :
    J[⟨(riemannianMetricVectorSpace ℝ).toRiemannianMetric⟩,
        ⟨(rescaledMetric Real.exp Real.contDiff_exp Real.exp_pos).toRiemannianMetric⟩]
      Manifold.Orientation.real Manifold.Orientation.real id
      (fun t ↦ mfderiv 𝓘(ℝ) 𝓘(ℝ) id t) t = Real.exp t := by
  have hx := mem_chart_source ℝ t
  have hne : (letI : RiemannianBundle fun t : ℝ ↦ TangentSpace 𝓘(ℝ) t :=
      ⟨(riemannianMetricVectorSpace ℝ).toRiemannianMetric⟩;
      chartVolumeDensity (I := 𝓘(ℝ)) t t) ≠ 0 :=
    (chartVolumeDensity_pos t (by simp)).ne'
  rw [orientedJacobianAlong_eq_det_chartTangentHom_mul
    (gM := ⟨(riemannianMetricVectorSpace ℝ).toRiemannianMetric⟩)
    (gN := ⟨(rescaledMetric Real.exp Real.contDiff_exp Real.exp_pos).toRiemannianMetric⟩)
    hx hx (isOrientationPreservingAt_extChartAt t) (isOrientationPreservingAt_extChartAt t),
    det_chartTangentHom_id, one_mul, id_eq, chartVolumeDensity_rescaledMetric,
    mul_div_cancel_right₀ _ hne]

end TauCeti.DifferentialJacobianCheck
