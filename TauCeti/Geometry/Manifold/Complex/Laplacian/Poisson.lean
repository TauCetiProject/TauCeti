/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.EigenvalueFunction
public import TauCeti.Geometry.Manifold.Complex.FormPowIntegral
import TauCeti.Geometry.Manifold.Complex.EigenvalueFunction.Continuity
import TauCeti.Geometry.Manifold.Complex.FormPowIntegral.Laplacian
import TauCeti.Geometry.Manifold.Complex.FormPowIntegral.Volume
import TauCeti.Geometry.Manifold.Complex.Laplacian.Kahler
import TauCeti.Geometry.Manifold.Complex.Laplacian.Kernel
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Regularity.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Integral

/-!
# The Kähler Poisson equation

On a compact connected Kähler manifold, the integral of the Kähler Laplacian vanishes against
the volume of its own metric. For smooth data of integral zero, the Riemannian Poisson theorem
`TauCeti.Manifold.SobolevH1.exists_neg_laplaceBeltrami_eq` gives a smooth solution. The kernel
consists of constants, so the solution can be normalized against any reference top power of
nonzero total integral.

The augmented equation `Δ_κ u - b = f` separates the two roles of volume: the volume `κ^n`
fixes the constant `b`, and the reference volume fixes the additive constant in `u`.
This is the smooth Poisson problem for the linearization of the complex Monge–Ampère equation.

## References

* D. H. Phong, J. Song and J. Sturm, *Complex Monge–Ampère equations*, §2.2, for the use of
  the augmented equation in the continuity method.
-/

public section

open Bundle MeasureTheory Module
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti.SmoothTwoForm.Compatible

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  {κ κ₀ : SmoothTwoForm 𝓘(ℝ, E) X} {u v f : X → ℝ}

local notation "J" => SmoothAlmostComplexStructure.ofComplexManifold E X

variable [T2Space X] [CompactSpace X]

omit [T2Space X] in
private theorem formPowIntegral_one_ne_zero [Nonempty X] (hκ : κ.Compatible J) :
    formPowIntegral κ 1 ≠ 0 := by
  let _ : RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, E) x) :=
    ⟨hκ.metric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : X ↦ TangentSpace 𝓘(ℝ, E) x) :=
    Bundle.instIsContMDiffRiemannianBundle hκ.metric
  let _ : IsContinuousRiemannianBundle E (fun x : X ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
  rw [formPowIntegral_def, hκ.wedgePow_eq_factorial_smul_riemannianVolumeForm]
  simp only [Pi.one_apply, one_smul]
  rw [integralTopForm_smul]
  exact mul_ne_zero (by positivity)
    (integralTopForm_riemannianVolumeForm_pos (complexManifoldOrientation E X)).ne'

/-- The scalar in the augmented Kähler Poisson equation is minus the mean of the forcing
with respect to the metric of the operator on a nonempty compact manifold. -/
theorem eq_neg_mean_of_complexLaplacian_sub_eq [Nonempty X] (hκ : κ.Compatible J) (hdκ : κ.IsClosed)
    (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 u)
    {b : ℝ} (hb : ∀ x, complexLaplacian E κ u x - b = f x) :
    b = -(formPowIntegral κ f / formPowIntegral κ 1) := by
  rw [← funext hb, formPowIntegral_sub κ (hκ.continuous_complexLaplacian hu) continuous_const,
    hκ.formPowIntegral_complexLaplacian_eq_zero hdκ hu]
  rw [zero_sub, neg_div, neg_neg, div_formPowIntegral_const κ (formPowIntegral_one_ne_zero hκ)]

variable [PreconnectedSpace X]

omit [T2Space X] in
/-- On a compact connected Hermitian manifold, two twice continuously differentiable functions
with the same complex Laplacian and the same integral against a fixed reference top power of
nonzero volume coincide. -/
theorem eq_of_complexLaplacian_eq_of_formPowIntegral_eq (hκ : κ.Compatible J)
    (hκ₀vol : formPowIntegral κ₀ 1 ≠ 0) (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 u)
    (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 v) (hΔ : ∀ x, complexLaplacian E κ u x =
      complexLaplacian E κ v x) (hmean : formPowIntegral κ₀ u = formPowIntegral κ₀ v) : u = v := by
  obtain ⟨c, hc⟩ := hκ.exists_eq_const_of_complexLaplacian_eq_zero (u := u - v) (hu.sub hv)
    fun x ↦ by rw [hκ.complexLaplacian_sub (hu x) (hv x), hΔ x, sub_self]
  have hi := formPowIntegral_sub κ₀ hu.continuous hv.continuous
  rw [hmean, sub_self] at hi
  have hconst : formPowIntegral κ₀ (u - v) = 0 := hi
  rw [hc] at hconst
  have hc₀ := (div_formPowIntegral_const κ₀ hκ₀vol c).symm
  rw [hconst, zero_div] at hc₀
  exact sub_eq_zero.mp (funext fun x ↦ (congrFun hc x).trans hc₀)

/-- On a compact connected Kähler manifold, smooth mean-zero data admit a smooth mean-zero
solution of the Poisson equation. -/
theorem exists_complexLaplacian_eq_of_formPowIntegral_eq_zero
    (hκ : κ.Compatible J) (hdκ : κ.IsClosed) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f)
    (hf₀ : formPowIntegral κ f = 0) :
    ∃ u : C^∞⟮𝓘(ℝ, E), X; 𝓘(ℝ), ℝ⟯, formPowIntegral κ u = 0 ∧
      ∀ x, complexLaplacian E κ u x = f x := by
  let _ : RiemannianBundle (fun y : X ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨hκ.metric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : X ↦ TangentSpace 𝓘(ℝ, E) y) :=
    Bundle.instIsContMDiffRiemannianBundle hκ.metric
  let _ : IsContinuousRiemannianBundle E (fun y : X ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  have hn : ((finrank ℂ E).factorial : ℝ) ≠ 0 := by positivity
  rw [hκ.formPowIntegral_eq_factorial_mul_integral hf.continuous
    (HasCompactSupport.of_compactSpace _), mul_eq_zero] at hf₀
  have hfmean := hf₀.resolve_left hn
  have hscaled : ∫ x, (-2 : ℝ) * f x ∂riemannianVolume 𝓘(ℝ, E) X = 0 := by
    rw [integral_const_mul, hfmean, mul_zero]
  obtain ⟨w, hw₀, hw⟩ := Manifold.SobolevH1.exists_neg_laplaceBeltrami_eq
    (contMDiff_const.mul hf) hscaled
  refine ⟨w, ?_, fun x ↦ ?_⟩
  · rw [hκ.formPowIntegral_eq_factorial_mul_integral w.contMDiff.continuous
      (HasCompactSupport.of_compactSpace _), hw₀, mul_zero]
  · have h := hw x
    rw [← hκ.two_mul_complexLaplacian_eq_laplaceBeltrami_of_isClosed hdκ
      ((w.contMDiff.of_le (by simp)) x)] at h
    simp only [Pi.mul_apply] at h
    linarith

/-- On a compact connected Kähler manifold, the augmented Poisson equation with smooth data
has a unique smooth solution and scalar when the solution is normalized to have integral zero
against a reference top power of nonzero volume. Taking the reference form to be the operator's
own form gives the usual mean-zero normalization. -/
theorem existsUnique_complexLaplacian_sub_eq (hκ : κ.Compatible J) (hdκ : κ.IsClosed)
    (hκ₀vol : formPowIntegral κ₀ 1 ≠ 0)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) :
    ∃! p : C^∞⟮𝓘(ℝ, E), X; 𝓘(ℝ), ℝ⟯ × ℝ, formPowIntegral κ₀ p.1 = 0 ∧
      ∀ x, complexLaplacian E κ p.1 x - p.2 = f x := by
  have : Nonempty X := by
    rw [← not_isEmpty_iff]
    intro hX
    have h : (1 : X → ℝ) = 0 := funext hX.elim
    apply hκ₀vol
    rw [h, formPowIntegral_zero]
  have hκvol := formPowIntegral_one_ne_zero hκ
  let m := formPowIntegral κ f / formPowIntegral κ 1
  have hcenter (ρ : SmoothTwoForm 𝓘(ℝ, E) X) (hρ : formPowIntegral ρ 1 ≠ 0)
      {g : X → ℝ} (hg : Continuous g) :
      formPowIntegral ρ (fun x ↦ g x - formPowIntegral ρ g / formPowIntegral ρ 1) = 0 := by
    rw [formPowIntegral_sub ρ hg continuous_const, sub_eq_zero, ← div_left_inj₀ hρ,
      div_formPowIntegral_const ρ hρ]
  obtain ⟨w, -, hw⟩ := hκ.exists_complexLaplacian_eq_of_formPowIntegral_eq_zero hdκ
    (hf.sub (contMDiff_const (c := m))) (hcenter κ hκvol hf.continuous)
  let a := formPowIntegral κ₀ w / formPowIntegral κ₀ 1
  let z : C^∞⟮𝓘(ℝ, E), X; 𝓘(ℝ), ℝ⟯ := ⟨fun x ↦ w x - a, w.contMDiff.sub contMDiff_const⟩
  have hw₂ := w.contMDiff.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)
  have hz₂ := z.contMDiff.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)
  have hz₀ : formPowIntegral κ₀ z = 0 := hcenter κ₀ hκ₀vol w.contMDiff.continuous
  have hz (x : X) : complexLaplacian E κ z x - (-m) = f x := by
    have hsub : complexLaplacian E κ z x =
        complexLaplacian E κ w x - complexLaplacian E κ (fun _ ↦ a) x :=
      hκ.complexLaplacian_sub (hw₂ x) contMDiffAt_const
    rw [hsub, complexLaplacian_const, sub_zero, hw x]
    ring
  refine ⟨(z, -m), ⟨hz₀, hz⟩, ?_⟩
  rintro ⟨y, b⟩ ⟨hy₀, hy⟩
  have hy₂ := y.contMDiff.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)
  have hb : b = -m := hκ.eq_neg_mean_of_complexLaplacian_sub_eq hdκ hy₂ hy
  refine Prod.ext (DFunLike.coe_injective ?_) hb
  refine hκ.eq_of_complexLaplacian_eq_of_formPowIntegral_eq hκ₀vol hy₂ hz₂ ?_ (hy₀.trans hz₀.symm)
  intro x
  have h := hy x
  rw [hb] at h
  linarith [hz x]

end TauCeti.SmoothTwoForm.Compatible
