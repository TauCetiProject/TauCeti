/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Rescale
public import TauCeti.Geometry.Manifold.Sobolev.Map.Jacobian
import TauCeti.Analysis.Complex.Determinant

/-!
# Examples: Jacobians of maps between oriented Riemannian manifolds

Values of `TauCeti.mfderivJacobian` that fix its normalizations.

* The identity from `(M, o)` to `(M, -o)` has Jacobian `-1`
  (`TauCeti.DifferentialJacobianCheck.mfderivJacobian_id_neg`).
* A holomorphic function `f` on the flat plane has Jacobian `|f'|²`
  (`TauCeti.DifferentialJacobianCheck.mfderivJacobian_of_hasDerivAt`), so `z ↦ z²` has
  Jacobian `4 |z|²` (`TauCeti.DifferentialJacobianCheck.mfderivJacobian_sq`).
* The identity from the line with `dt²` to the line with `w(t)² dt²` has Jacobian `w`, the length
  stretch (`TauCeti.DifferentialJacobianCheck.mfderivJacobian_id_rescale`). It is `2` for the metric
  `4 dt²` and `eᵗ` for the metric `e²ᵗ dt²`.
-/

public section

noncomputable section

open Bundle Module Set
open scoped ContDiff Manifold

namespace TauCeti.DifferentialJacobianCheck

/-- The identity from an oriented Riemannian manifold to the same manifold with the reversed
orientation has Jacobian `-1`. -/
theorem mfderivJacobian_id_neg {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle fun x : M ↦ TangentSpace I x] {n : ℕ}
    (o : Manifold.Orientation I M (Fin n)) (x : M) :
    mfderivJacobian o (-o) id (fun x ↦ mfderiv I I id x) x = -1 := by
  simp only [mfderivJacobian_neg_right, Pi.neg_apply, mfderiv_id, mfderivJacobian_id]

/-- A function `f` with complex derivative `f'` at `z` has Jacobian `|f'|²` there, for the flat
metric and either orientation of the plane. -/
theorem mfderivJacobian_of_hasDerivAt (o : Orientation ℝ ℂ (Fin 2)) {f : ℂ → ℂ} {z f' : ℂ}
    (hf : HasDerivAt f f' z) :
    mfderivJacobian (Manifold.Orientation.model (I := 𝓘(ℝ, ℂ)) o (by simp))
      (Manifold.Orientation.model (I := 𝓘(ℝ, ℂ)) o (by simp)) f
      (fun z ↦ mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z) z = ‖f'‖ ^ 2 := by
  rw [mfderivJacobian_model, mfderiv_eq_fderiv,
    (hf.hasFDerivAt.restrictScalars ℝ).fderiv]
  exact ContinuousLinearMap.det_restrictScalars_smulRight_one f'

/-- The map `z ↦ z²` of the flat plane has Jacobian `4 |z|²`. -/
theorem mfderivJacobian_sq (o : Orientation ℝ ℂ (Fin 2)) (z : ℂ) :
    mfderivJacobian (Manifold.Orientation.model (I := 𝓘(ℝ, ℂ)) o (by simp))
      (Manifold.Orientation.model (I := 𝓘(ℝ, ℂ)) o (by simp)) (fun z ↦ z ^ 2)
      (fun z ↦ mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ ↦ z ^ 2) z) z = 4 * ‖z‖ ^ 2 := by
  have h : HasDerivAt (fun z : ℂ ↦ z ^ 2) (2 * z) z := by
    simpa [pow_two, two_mul] using (hasDerivAt_id' z).fun_mul (hasDerivAt_id' z)
  rw [mfderivJacobian_of_hasDerivAt o h, norm_mul, Complex.norm_ofNat]
  ring

/-- The metric `w(t)² dt²` on the real line. -/
def rescaledMetric (w : ℝ → ℝ) (hw : ContDiff ℝ ω w) (hpos : ∀ t, 0 < w t) :
    ContMDiffRiemannianMetric 𝓘(ℝ) ω ℝ (fun t : ℝ ↦ TangentSpace 𝓘(ℝ) t) :=
  (riemannianMetricVectorSpace ℝ).rescale (fun t ↦ w t ^ 2) (hw.pow 2).contMDiff
    fun t ↦ pow_pos (hpos t) 2

/-- The tangent vector `1` of the line. -/
private def unitVector (t : ℝ) : TangentSpace 𝓘(ℝ) t := (1 : ℝ)

/-- The volume form of a metric `g` on the line takes the value `√g(1, 1)` on the tangent
vector `1`. -/
private theorem riemannianVolumeForm_real_apply
    (g : ContMDiffRiemannianMetric 𝓘(ℝ) ω ℝ fun t : ℝ ↦ TangentSpace 𝓘(ℝ) t) (t : ℝ) :
    (letI : RiemannianBundle fun t : ℝ ↦ TangentSpace 𝓘(ℝ) t := ⟨g.toRiemannianMetric⟩;
      riemannianVolumeForm Manifold.Orientation.real t) (fun _ ↦ unitVector t) =
        √(g.inner t (unitVector t) (unitVector t)) := by
  let : RiemannianBundle fun t : ℝ ↦ TangentSpace 𝓘(ℝ) t := ⟨g.toRiemannianMetric⟩
  let b : Basis (Fin 1) ℝ (TangentSpace 𝓘(ℝ) t) := Basis.singleton (Fin 1) ℝ
  have hb : b.orientation = Manifold.Orientation.real.orientationAt t :=
    (Manifold.Orientation.orientationAt_real t).symm
  have hv : (fun _ ↦ unitVector t) = b := funext fun i ↦ (Basis.singleton_apply (Fin 1) ℝ i).symm
  rw [hv, riemannianVolumeForm_apply_basis, ite_eq_left hb, Matrix.det_fin_one, Matrix.gram_apply,
    ← hv]
  exact congrArg Real.sqrt (g.inner_riemannianBundle t _ _)

/-- The volume form of `w(t)² dt²` is `w` times that of `dt²`. -/
theorem riemannianVolumeForm_rescaledMetric (w : ℝ → ℝ) (hw : ContDiff ℝ ω w)
    (hpos : ∀ t, 0 < w t) (t : ℝ) :
    (letI : RiemannianBundle fun t : ℝ ↦ TangentSpace 𝓘(ℝ) t :=
        ⟨(rescaledMetric w hw hpos).toRiemannianMetric⟩;
      riemannianVolumeForm Manifold.Orientation.real t) =
      w t • (letI : RiemannianBundle fun t : ℝ ↦ TangentSpace 𝓘(ℝ) t :=
          ⟨(riemannianMetricVectorSpace ℝ).toRiemannianMetric⟩;
        riemannianVolumeForm Manifold.Orientation.real t) := by
  let b : Basis (Fin 1) ℝ (TangentSpace 𝓘(ℝ) t) := Basis.singleton (Fin 1) ℝ
  have hv : (fun _ ↦ unitVector t) = b := funext fun i ↦ (Basis.singleton_apply (Fin 1) ℝ i).symm
  refine ContinuousAlternatingMap.toAlternatingMap_injective (b.ext_alternating fun v _ ↦ ?_)
  have hbv : (fun i ↦ b (v i)) = fun _ ↦ unitVector t := by
    rw [hv]
    exact funext fun i ↦ congrArg b (Subsingleton.elim _ _)
  rw [hbv]
  refine (riemannianVolumeForm_real_apply _ t).trans ?_
  refine Eq.trans ?_ (congrArg (w t * ·)
    (riemannianVolumeForm_real_apply (riemannianMetricVectorSpace ℝ) t)).symm
  rw [rescaledMetric, ContMDiffRiemannianMetric.rescale_inner,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hpos t).le]

/-- `mfderivJacobian` for the metrics `gM` on the source and `gN` on the target. -/
local notation "J[" gM ", " gN "]" =>
  @mfderivJacobian _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ gM gN

/-- The identity from the line with `dt²` to the line with `w(t)² dt²` has Jacobian `w`. -/
theorem mfderivJacobian_id_rescaledMetric (w : ℝ → ℝ) (hw : ContDiff ℝ ω w)
    (hpos : ∀ t, 0 < w t) (t : ℝ) :
    J[⟨(riemannianMetricVectorSpace ℝ).toRiemannianMetric⟩,
        ⟨(rescaledMetric w hw hpos).toRiemannianMetric⟩]
      Manifold.Orientation.real Manifold.Orientation.real id
      (fun t ↦ mfderiv 𝓘(ℝ) 𝓘(ℝ) id t) t = w t := by
  let g : RiemannianBundle fun t : ℝ ↦ TangentSpace 𝓘(ℝ) t :=
    ⟨(riemannianMetricVectorSpace ℝ).toRiemannianMetric⟩
  refine (mfderivJacobian_eq_div_mul_of_riemannianVolumeForm_eq (ρM := 1) (ρN := w t) g g g _
    (one_smul ℝ _).symm (riemannianVolumeForm_rescaledMetric w hw hpos t)).trans ?_
  simp only [mfderiv_id, mfderivJacobian_id, div_one, mul_one]

/-- The identity from the line with `dt²` to the line with `4 dt²` has Jacobian `2`. -/
theorem mfderivJacobian_id_four (t : ℝ) :
    J[⟨(riemannianMetricVectorSpace ℝ).toRiemannianMetric⟩,
        ⟨(rescaledMetric (fun _ ↦ 2) contDiff_const fun _ ↦ two_pos).toRiemannianMetric⟩]
      Manifold.Orientation.real Manifold.Orientation.real id
      (fun t ↦ mfderiv 𝓘(ℝ) 𝓘(ℝ) id t) t = 2 :=
  mfderivJacobian_id_rescaledMetric _ _ _ t

/-- The identity from the line with `dt²` to the line with `e²ᵗ dt²` has Jacobian `eᵗ`. -/
theorem mfderivJacobian_id_exp (t : ℝ) :
    J[⟨(riemannianMetricVectorSpace ℝ).toRiemannianMetric⟩,
        ⟨(rescaledMetric Real.exp Real.contDiff_exp Real.exp_pos).toRiemannianMetric⟩]
      Manifold.Orientation.real Manifold.Orientation.real id
      (fun t ↦ mfderiv 𝓘(ℝ) 𝓘(ℝ) id t) t = Real.exp t :=
  mfderivJacobian_id_rescaledMetric _ _ _ t

end TauCeti.DifferentialJacobianCheck
