/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.FormPowIntegral.Volume
public import TauCeti.Geometry.Manifold.Complex.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Basic
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
import TauCeti.Geometry.Symplectic.Manifold.Kahler.Connection

/-!
# The scalar Kähler Laplacian

The complex Laplacian of a Kähler form is half the Laplace–Beltrami operator of its metric, and
minus half the Hodge Laplacian on functions. Green's identity for the complex Laplacian uses the
top power of the Kähler form and half the real Dirichlet pairing. On a compact manifold, the
operator is symmetric and has mean-zero image.

The comparisons use the parallelism of the complex structure and the conversion of the top
power of the form to Riemannian volume. The Green identity uses
`TauCeti.Manifold.integral_mul_laplaceBeltrami`.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter VI, Corollary 6.5,
  for the scalar Hodge Laplacian normalization.
-/

public noncomputable section

open Bundle MeasureTheory Module
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti.SmoothTwoForm.Compatible

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {κ : SmoothTwoForm 𝓘(ℝ, E) M}

local notation "J" => SmoothAlmostComplexStructure.ofComplexManifold E M

/-- Twice the complex Laplacian of a closed compatible form is the Laplace–Beltrami operator
of the induced metric. -/
theorem two_mul_complexLaplacian_eq_laplaceBeltrami_of_isClosed
    (hκ : κ.Compatible J) (hclosed : κ.IsClosed) {u : M → ℝ} {x : M}
    (hu : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 u x) :
    letI : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      ⟨hκ.metric.toRiemannianMetric⟩
    2 * complexLaplacian E κ u x = Manifold.laplaceBeltrami 𝓘(ℝ, E) u x :=
  hκ.two_mul_complexLaplacian_eq_laplaceBeltrami_metric hu
    ((hκ.isClosed_iff_leviCivita_hom_eq_zero_ofComplexManifold.mp hclosed) x)

/-- The nonnegative Hodge Laplacian on functions is minus twice the complex Laplacian of a
Kähler form. -/
theorem hodgeLaplacian_ofFunction_apply_zero_eq_neg_two_mul_complexLaplacian
    (hκ : κ.Compatible J) (hclosed : κ.IsClosed) (u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ), ℝ⟯) (x : M) :
    letI : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      ⟨hκ.metric.toRiemannianMetric⟩
    letI : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      Bundle.instIsContMDiffRiemannianBundle hκ.metric
    (SmoothForm.hodgeLaplacian (complexManifoldOrientation E M) (zero_add _)
      (SmoothForm.ofFunction u)).val x 0 = -(2 * complexLaplacian E κ u x) := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨hκ.metric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    Bundle.instIsContMDiffRiemannianBundle hκ.metric
  rw [SmoothForm.hodgeLaplacian_ofFunction_apply_zero,
    hκ.two_mul_complexLaplacian_eq_laplaceBeltrami_of_isClosed hclosed
      ((u.contMDiff.of_le (by simp)).contMDiffAt (x := x))]

/-- Green's first identity for a Kähler form, integrated against its unnormalized top power.
The Dirichlet pairing of the real gradients carries a factor of one half. -/
theorem two_mul_formPowIntegral_mul_complexLaplacian [T2Space M] [LindelofSpace M]
    (hκ : κ.Compatible J) (hclosed : κ.IsClosed) {u v : M → ℝ}
    (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 u) (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 1 v)
    (hvc : HasCompactSupport v) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
      ⟨hκ.metric.toRiemannianMetric⟩
    2 * formPowIntegral κ (fun x ↦ v x * complexLaplacian E κ u x) =
      -formPowIntegral κ (fun x ↦ inner ℝ (Manifold.mgradient 𝓘(ℝ, E) v x)
        (Manifold.mgradient 𝓘(ℝ, E) u x)) := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    ⟨hκ.metric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    Bundle.instIsContMDiffRiemannianBundle hκ.metric
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  have hu₁ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 1 u := hu.of_le one_le_two
  rw [← formPowIntegral_const_mul]
  have hmul (x : M) : 2 * (v x * complexLaplacian E κ u x) =
      v x * Manifold.laplaceBeltrami 𝓘(ℝ, E) u x := by
    rw [mul_left_comm, hκ.two_mul_complexLaplacian_eq_laplaceBeltrami_of_isClosed hclosed
      hu.contMDiffAt]
  simp_rw [hmul]
  rw [hκ.formPowIntegral_eq_factorial_mul_integral
      (f := fun x ↦ v x * Manifold.laplaceBeltrami 𝓘(ℝ, E) u x)
      (hv.continuous.mul (Manifold.continuous_laplaceBeltrami hu)) hvc.mul_right,
    hκ.formPowIntegral_eq_factorial_mul_integral (Manifold.continuous_inner_mgradient hv hu₁)
      (hvc.inner_mgradient (Manifold.mgradient 𝓘(ℝ, E) u)),
    Manifold.integral_mul_laplaceBeltrami hv hvc hu, mul_neg]

/-- The scalar Kähler Laplacian is nonpositive in the quadratic pairing against the top
power of its Kähler form. -/
theorem formPowIntegral_mul_complexLaplacian_nonpos [T2Space M] [LindelofSpace M]
    (hκ : κ.Compatible J) (hclosed : κ.IsClosed) {u : M → ℝ}
    (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 u) (huc : HasCompactSupport u) :
    formPowIntegral κ (fun x ↦ u x * complexLaplacian E κ u x) ≤ 0 := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    ⟨hκ.metric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    Bundle.instIsContMDiffRiemannianBundle hκ.metric
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  have hu₁ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 1 u := hu.of_le one_le_two
  have h := hκ.two_mul_formPowIntegral_mul_complexLaplacian hclosed hu hu₁ huc
  rw [hκ.formPowIntegral_eq_factorial_mul_integral (Manifold.continuous_inner_mgradient hu₁ hu₁)
    (huc.inner_mgradient (Manifold.mgradient 𝓘(ℝ, E) u))] at h
  have hnonneg : 0 ≤ ∫ x, inner ℝ (Manifold.mgradient 𝓘(ℝ, E) u x)
      (Manifold.mgradient 𝓘(ℝ, E) u x) ∂riemannianVolume 𝓘(ℝ, E) M :=
    integral_nonneg fun _ ↦ real_inner_self_nonneg
  exact nonpos_of_mul_nonpos_right (h.trans_le (neg_nonpos.mpr (mul_nonneg (by positivity)
    hnonneg))) two_pos

section Compact

variable [T2Space M] [CompactSpace M]
  {u v : M → ℝ}

/-- The scalar Kähler Laplacian integrates to zero against the top power of its Kähler form. -/
theorem formPowIntegral_complexLaplacian_eq_zero (hκ : κ.Compatible J) (hclosed : κ.IsClosed)
    (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 u) :
    formPowIntegral κ (complexLaplacian E κ u) = 0 := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    ⟨hκ.metric.toRiemannianMetric⟩
  have h := hκ.two_mul_formPowIntegral_mul_complexLaplacian hclosed hu
    (contMDiff_const (c := (1 : ℝ))) (HasCompactSupport.of_compactSpace _)
  have hzero : (fun x ↦ inner ℝ (Manifold.mgradient 𝓘(ℝ, E) (fun _ : M ↦ (1 : ℝ)) x)
      (Manifold.mgradient 𝓘(ℝ, E) u x)) = 0 := by
    funext x
    simp
  rw [hzero, formPowIntegral_zero, neg_zero] at h
  simp only [one_mul] at h
  exact (mul_eq_zero.mp h).resolve_left two_ne_zero

/-- The scalar Kähler Laplacian is symmetric for integration against the top power of its form. -/
theorem formPowIntegral_mul_complexLaplacian_eq (hκ : κ.Compatible J) (hclosed : κ.IsClosed)
    (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 u) (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 v) :
    formPowIntegral κ (fun x ↦ v x * complexLaplacian E κ u x) =
      formPowIntegral κ (fun x ↦ u x * complexLaplacian E κ v x) := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    ⟨hκ.metric.toRiemannianMetric⟩
  have hvu := hκ.two_mul_formPowIntegral_mul_complexLaplacian hclosed hu (hv.of_le one_le_two)
    (HasCompactSupport.of_compactSpace v)
  have huv := hκ.two_mul_formPowIntegral_mul_complexLaplacian hclosed hv (hu.of_le one_le_two)
    (HasCompactSupport.of_compactSpace u)
  have hcomm : (fun x ↦ inner ℝ (Manifold.mgradient 𝓘(ℝ, E) u x)
      (Manifold.mgradient 𝓘(ℝ, E) v x)) =
      (fun x ↦ inner ℝ (Manifold.mgradient 𝓘(ℝ, E) v x)
        (Manifold.mgradient 𝓘(ℝ, E) u x)) := by
    funext x
    exact real_inner_comm _ _
  rw [hcomm] at huv
  linarith

end Compact

end TauCeti.SmoothTwoForm.Compatible
