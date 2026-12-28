/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.FormPowIntegral
public import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Measure
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.CompatibleMetric
import TauCeti.Geometry.Calibrated.Kahler
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Integral

/-!
# Compatible top powers and Riemannian integration

The top exterior power of a compatible two-form is the oriented Riemannian volume form times
the factorial of the complex dimension. This identifies the corresponding integrals and
supplies the volume convention for Green's identities.
-/

public noncomputable section

open Bundle MeasureTheory Module
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti.SmoothTwoForm.Compatible

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {κ : SmoothTwoForm 𝓘(ℝ, E) M}

local notation "J" => SmoothAlmostComplexStructure.ofComplexManifold E M

/-- The normalized top power of a compatible form is the Riemannian volume form for its induced
metric and the canonical complex orientation. -/
theorem volumeForm_eq_riemannianVolumeForm (hκ : κ.Compatible J) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
      ⟨hκ.metric.toRiemannianMetric⟩
    (SmoothTwoForm.volumeForm κ (finrank ℂ E)).val =
      riemannianVolumeForm (complexManifoldOrientation E M) := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    ⟨hκ.metric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    Bundle.instIsContMDiffRiemannianBundle hκ.metric
  have h := (J).volumeForm_kahlerTwoForm_eq_riemannianVolumeForm
    (SmoothAlmostComplexStructure.inner_apply_apply_of_inner_eq hκ.inner_eq_eval₂)
    (finrank_real_of_complex E)
  rw [SmoothAlmostComplexStructure.kahlerTwoForm_eq_of_inner_eq hκ.inner_eq_eval₂,
    SmoothAlmostComplexStructure.orientation_ofComplexManifold] at h
  exact h

/-- The unnormalized top power is the oriented Riemannian volume form times the factorial of the
complex dimension. -/
theorem wedgePow_eq_factorial_smul_riemannianVolumeForm (hκ : κ.Compatible J) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
      ⟨hκ.metric.toRiemannianMetric⟩
    (SmoothForm.wedgePow κ (finrank ℂ E)).val =
      ((finrank ℂ E).factorial : ℝ) • riemannianVolumeForm (complexManifoldOrientation E M) := by
  rw [SmoothTwoForm.wedgePow_eq_factorial_smul_volumeForm]
  exact congrArg (((finrank ℂ E).factorial : ℝ) • ·) hκ.volumeForm_eq_riemannianVolumeForm

/-- The top power of a compatible form has nonzero total volume on a nonempty compact
complex manifold. -/
theorem formPowIntegral_one_ne_zero [CompactSpace M] [Nonempty M] (hκ : κ.Compatible J) :
    formPowIntegral κ 1 ≠ 0 := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    ⟨hκ.metric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    Bundle.instIsContMDiffRiemannianBundle hκ.metric
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
  rw [formPowIntegral_def, hκ.wedgePow_eq_factorial_smul_riemannianVolumeForm]
  simp only [Pi.one_apply, one_smul]
  rw [integralTopForm_smul]
  exact mul_ne_zero (by positivity)
    (integralTopForm_riemannianVolumeForm_pos (complexManifoldOrientation E M)).ne'

variable [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

/-- Integrating against the top power of a compatible form gives the Riemannian integral times
the factorial of the complex dimension. -/
theorem formPowIntegral_eq_factorial_mul_integral (hκ : κ.Compatible J) {f : M → ℝ}
    (hf : Continuous f) (hc : HasCompactSupport f) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
      ⟨hκ.metric.toRiemannianMetric⟩
    letI : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
      Bundle.instIsContMDiffRiemannianBundle hκ.metric
    letI : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
    formPowIntegral κ f = ((finrank ℂ E).factorial : ℝ) *
      ∫ x, f x ∂riemannianVolume 𝓘(ℝ, E) M := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    ⟨hκ.metric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    Bundle.instIsContMDiffRiemannianBundle hκ.metric
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
  rw [formPowIntegral_def, ← integralTopForm_smul_riemannianVolumeForm
    (complexManifoldOrientation E M) hf hc, ← integralTopForm_mul_smul]
  congr 1
  funext x
  rw [congrFun hκ.wedgePow_eq_factorial_smul_riemannianVolumeForm x, Pi.smul_apply,
    smul_smul]
  exact congrArg (fun c : ℝ ↦ c • riemannianVolumeForm (complexManifoldOrientation E M) x)
    (mul_comm _ _)

end TauCeti.SmoothTwoForm.Compatible
