/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.FormPowIntegral
public import TauCeti.Geometry.Manifold.Complex.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Basic
import TauCeti.Geometry.Manifold.Complex.EigenvalueFunction.Continuity
import TauCeti.Geometry.Manifold.Complex.FormPowIntegral.Volume
import TauCeti.Geometry.Manifold.Complex.HessianEquation.Uniqueness
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
import TauCeti.Geometry.Symplectic.Manifold.Kahler.Connection
import Mathlib.Topology.Separation.Connected

/-!
# The complex Laplacian of a Kähler metric

Let `κ` be a Hermitian metric on a complex manifold `X`, given by its fundamental form, and let
`Δ_κ u = tr_κ(i ∂∂bar u)` be its complex Laplacian (`TauCeti.complexLaplacian`).

If `κ` is closed, `2 Δ_κ` is the Laplace-Beltrami operator of the Riemannian metric
`g(v, w) = κ(v, i w)`, and the Hodge Laplacian of functions is `-2 Δ_κ`. Closedness enters through
the Levi-Civita connection of `g`, for which it makes multiplication by `i` parallel. The divergence
theorem for `g` then gives Green's identity for the measure `κⁿ = n! dvol_g`:

`∫ v Δ_κ u κⁿ = -(1/2) ∫ ⟨∇v, ∇u⟩_g κⁿ`.

In particular `Δ_κ` is symmetric and nonpositive for `κⁿ`, with `∫ u Δ_κ u κⁿ = -∫ |∂u|²_κ κⁿ`,
where `|∂u|²_κ = |∇u|²_g / 2` is the trace with respect to `κ` of `i ∂u ∧ ∂bar u`.

On a compact connected `X` the kernel of `Δ_κ` is the constants. This holds for every Hermitian
metric, closed or not: if `Δ_κ u = 0`, then `u` and `0` are both admissible solutions of
`Σ_j λ_j(κ + i ∂∂bar u) = n`, and the strong maximum principle makes such solutions differ by a
constant.

## Main results

* `TauCeti.SmoothTwoForm.Compatible.two_mul_complexLaplacian_eq_laplaceBeltrami_of_isClosed`:
  `2 Δ_κ u = Δ_g u` for `dκ = 0`.
* `TauCeti.SmoothTwoForm.Compatible.hodgeLaplacian_ofFunction_eq_neg_two_mul_complexLaplacian`:
  the Hodge Laplacian on functions is `-2 Δ_κ` for `dκ = 0`.
* `TauCeti.SmoothTwoForm.Compatible.formPowIntegral_mul_complexLaplacian`: Green's identity.
* `TauCeti.SmoothTwoForm.Compatible.formPowIntegral_mul_complexLaplacian_comm`: `Δ_κ` is symmetric.
* `TauCeti.SmoothTwoForm.Compatible.formPowIntegral_mul_complexLaplacian_self_nonpos`: `Δ_κ` is
  nonpositive.
* `TauCeti.SmoothTwoForm.Compatible.complexLaplacian_eq_zero_iff_exists_eq_const`: the kernel of
  `Δ_κ` on a compact connected manifold is the constants.
-/

public section

noncomputable section

open Bundle Complex MeasureTheory Module
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  {κ : SmoothTwoForm 𝓘(ℝ, E) X} {u v : X → ℝ}

local notation "J" => SmoothAlmostComplexStructure.ofComplexManifold E X

namespace SmoothTwoForm.Compatible

/-- **The Kähler Laplacian is half the Laplace-Beltrami operator**: if the fundamental form `κ` of
a Hermitian metric is closed, then `2 Δ_κ u = Δ_g u` wherever `u` is `C²`, for the Riemannian metric
`g(v, w) = κ(v, i w)`. -/
theorem two_mul_complexLaplacian_eq_laplaceBeltrami_of_isClosed (hκ : κ.Compatible J)
    (hdκ : κ.IsClosed) {x : X} (hu : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 u x) :
    letI : RiemannianBundle (fun y : X ↦ TangentSpace 𝓘(ℝ, E) y) :=
      ⟨hκ.metric.toRiemannianMetric⟩
    letI : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : X ↦ TangentSpace 𝓘(ℝ, E) y) :=
      Bundle.instIsContMDiffRiemannianBundle hκ.metric
    2 * complexLaplacian E κ u x = Manifold.laplaceBeltrami 𝓘(ℝ, E) u x :=
  hκ.two_mul_complexLaplacian_eq_laplaceBeltrami_metric hu
    (hκ.isClosed_iff_leviCivita_hom_eq_zero_ofComplexManifold.1 hdκ x)

/-- If the fundamental form `κ` of a Hermitian metric is closed, the Hodge Laplacian
`d* d + d d*` of a smooth function `u` is `-2 Δ_κ u`. -/
theorem hodgeLaplacian_ofFunction_eq_neg_two_mul_complexLaplacian (hκ : κ.Compatible J)
    (hdκ : κ.IsClosed) {m l : ℕ} (o : Manifold.Orientation 𝓘(ℝ, E) X (Fin m)) (hl : 0 + l = m)
    (u : C^∞⟮𝓘(ℝ, E), X; 𝓘(ℝ), ℝ⟯) (x : X) :
    letI : RiemannianBundle (fun y : X ↦ TangentSpace 𝓘(ℝ, E) y) :=
      ⟨hκ.metric.toRiemannianMetric⟩
    letI : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : X ↦ TangentSpace 𝓘(ℝ, E) y) :=
      Bundle.instIsContMDiffRiemannianBundle hκ.metric
    (SmoothForm.hodgeLaplacian o hl (SmoothForm.ofFunction u)).val x 0 =
      -2 * complexLaplacian E κ u x := by
  let _ : RiemannianBundle (fun y : X ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨hκ.metric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : X ↦ TangentSpace 𝓘(ℝ, E) y) :=
    Bundle.instIsContMDiffRiemannianBundle hκ.metric
  have h := hκ.two_mul_complexLaplacian_eq_laplaceBeltrami_of_isClosed hdκ
    ((u.contMDiff.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)) x)
  have h' := congrArg (fun φ : RoughForm 𝓘(ℝ, E) X ℝ 0 ↦ φ x 0)
    (SmoothForm.hodgeLaplacian_eq_ofFunction_neg_laplaceBeltrami o hl (SmoothForm.ofFunction u))
  refine h'.trans ?_
  simp only [RoughForm.ofFunction_apply, SmoothForm.coe_ofFunction, Pi.neg_apply]
  rw [neg_mul, h]

section Green

variable [T2Space X] [LindelofSpace X]

/-- **Green's identity for the Kähler Laplacian**: if `κ` is closed, `v` is `C¹` with compact
support and `u` is `C²`, then `∫ v Δ_κ u κⁿ = -(1/2) ∫ ⟨∇v, ∇u⟩_g κⁿ`. -/
theorem formPowIntegral_mul_complexLaplacian (hκ : κ.Compatible J) (hdκ : κ.IsClosed)
    (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 1 v) (hvc : HasCompactSupport v)
    (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 u) :
    letI : RiemannianBundle (fun y : X ↦ TangentSpace 𝓘(ℝ, E) y) :=
      ⟨hκ.metric.toRiemannianMetric⟩
    formPowIntegral κ (fun x ↦ v x * complexLaplacian E κ u x) =
      -2⁻¹ * formPowIntegral κ (fun x ↦ inner ℝ (Manifold.mgradient 𝓘(ℝ, E) v x)
        (Manifold.mgradient 𝓘(ℝ, E) u x)) := by
  let _ : RiemannianBundle (fun y : X ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨hκ.metric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : X ↦ TangentSpace 𝓘(ℝ, E) y) :=
    Bundle.instIsContMDiffRiemannianBundle hκ.metric
  let _ : IsContinuousRiemannianBundle E (fun y : X ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  have hinner : Continuous fun x ↦ inner ℝ (Manifold.mgradient 𝓘(ℝ, E) v x)
      (Manifold.mgradient 𝓘(ℝ, E) u x) :=
    (Manifold.contMDiff_inner_mgradient (n := 0) (by simpa using hv)
      (by simpa using hu.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))).continuous
  have hL : Continuous (complexLaplacian E κ u) :=
    continuous_iff_continuousAt.2 fun x ↦ hκ.continuousAt_complexLaplacian (hu x)
  have hsupp : HasCompactSupport fun x ↦ inner ℝ (Manifold.mgradient 𝓘(ℝ, E) v x)
      (Manifold.mgradient 𝓘(ℝ, E) u x) :=
    hvc.inner_mgradient (I := 𝓘(ℝ, E)) (Manifold.mgradient 𝓘(ℝ, E) u)
  have hvL := hκ.formPowIntegral_eq_factorial_mul_integral
    (f := fun x ↦ v x * complexLaplacian E κ u x) (hv.continuous.mul hL) hvc.mul_right
  rw [hvL, hκ.formPowIntegral_eq_factorial_mul_integral hinner hsupp]
  have hg := Manifold.integral_mul_laplaceBeltrami hv hvc hu
  have h2 : (fun x ↦ v x * Manifold.laplaceBeltrami 𝓘(ℝ, E) u x) =
      fun x ↦ 2 * (v x * complexLaplacian E κ u x) := by
    funext x
    rw [← hκ.two_mul_complexLaplacian_eq_laplaceBeltrami_of_isClosed hdκ (hu x)]
    ring
  rw [h2, integral_const_mul] at hg
  linear_combination (2⁻¹ * ((finrank ℂ E).factorial : ℝ)) * hg

/-- **The Kähler Laplacian is symmetric** for `κⁿ` on compactly supported `C²` functions. -/
theorem formPowIntegral_mul_complexLaplacian_comm (hκ : κ.Compatible J) (hdκ : κ.IsClosed)
    (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 u) (huc : HasCompactSupport u)
    (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 v) (hvc : HasCompactSupport v) :
    formPowIntegral κ (fun x ↦ u x * complexLaplacian E κ v x) =
      formPowIntegral κ (fun x ↦ v x * complexLaplacian E κ u x) := by
  let _ : RiemannianBundle (fun y : X ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨hκ.metric.toRiemannianMetric⟩
  rw [hκ.formPowIntegral_mul_complexLaplacian hdκ (hu.of_le (by norm_num)) huc hv,
    hκ.formPowIntegral_mul_complexLaplacian hdκ (hv.of_le (by norm_num)) hvc hu]
  simp only [real_inner_comm]

/-- **The energy identity of the Kähler Laplacian**: `∫ u Δ_κ u κⁿ = -(1/2) ∫ |∇u|²_g κⁿ` for a
compactly supported `C²` function `u`. The right-hand side is `-∫ |∂u|²_κ κⁿ`. -/
theorem formPowIntegral_mul_complexLaplacian_self (hκ : κ.Compatible J) (hdκ : κ.IsClosed)
    (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 u) (huc : HasCompactSupport u) :
    letI : RiemannianBundle (fun y : X ↦ TangentSpace 𝓘(ℝ, E) y) :=
      ⟨hκ.metric.toRiemannianMetric⟩
    formPowIntegral κ (fun x ↦ u x * complexLaplacian E κ u x) =
      -2⁻¹ * formPowIntegral κ (fun x ↦ ‖Manifold.mgradient 𝓘(ℝ, E) u x‖ ^ 2) := by
  let _ : RiemannianBundle (fun y : X ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨hκ.metric.toRiemannianMetric⟩
  simpa only [real_inner_self_eq_norm_sq] using
    hκ.formPowIntegral_mul_complexLaplacian hdκ (hu.of_le (by norm_num)) huc hu

/-- **The Kähler Laplacian is nonpositive** for `κⁿ`: `∫ u Δ_κ u κⁿ ≤ 0` for a compactly supported
`C²` function `u`. -/
theorem formPowIntegral_mul_complexLaplacian_self_nonpos (hκ : κ.Compatible J)
    (hdκ : κ.IsClosed) (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 u) (huc : HasCompactSupport u) :
    formPowIntegral κ (fun x ↦ u x * complexLaplacian E κ u x) ≤ 0 := by
  let _ : RiemannianBundle (fun y : X ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨hκ.metric.toRiemannianMetric⟩
  rcases Nat.eq_zero_or_pos (finrank ℂ E) with hn | hn
  · -- In dimension zero the trace is an empty sum.
    have : IsEmpty (Fin (finrank ℂ E)) := by rw [hn]; infer_instance
    have h0 : (fun x ↦ u x * complexLaplacian E κ u x) = 0 := by
      funext x
      simp [complexLaplacian_def]
    rw [h0, formPowIntegral_zero]
  have : NeZero (finrank ℂ E) := ⟨hn.ne'⟩
  have h := hκ.formPowIntegral_mul_complexLaplacian_self hdκ hu huc
  have h0 : 0 ≤ formPowIntegral κ (fun x ↦ ‖Manifold.mgradient 𝓘(ℝ, E) u x‖ ^ 2) :=
    hκ.tames.formPowIntegral_nonneg fun x ↦ sq_nonneg _
  linarith

end Green

section Kernel

variable [CompactSpace X] [PreconnectedSpace X]

/-- **A function with zero complex Laplacian is constant**, on a compact connected complex manifold
with any Hermitian metric `κ`, closed or not. -/
theorem exists_eq_const_of_complexLaplacian_eq_zero
    (hκ : κ.Compatible J) (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 u)
    (h : ∀ x, complexLaplacian E κ u x = 0) : ∃ a : ℝ, u = fun _ ↦ a := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have : DiscreteTopology X := ChartedSpace.discreteTopology E X
    have : Subsingleton X := PreconnectedSpace.trivial_of_discrete
    rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
    · exact ⟨0, funext fun x ↦ isEmptyElim x⟩
    · exact ⟨u x₀, funext fun x ↦ congrArg u (Subsingleton.elim x x₀)⟩
  have hn : 0 < finrank ℂ E := finrank_pos
  have : Nonempty (Fin (finrank ℂ E)) := ⟨⟨0, hn⟩⟩
  have hsum {w : X → ℝ} (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 w)
      (h : ∀ x, complexLaplacian E κ w x = 0) (x : X) :
      ∑ i, relEigenvalueFunction E κ κ.val w x i = finrank ℂ E := by
    have hs := hκ.relEigenvalueFunction_add_smul_self (α := 0) (x := x) (fun _ _ ↦ by simp)
      (hw x) 1
    rw [zero_add, one_smul] at hs
    have h0 := h x
    rw [complexLaplacian_def] at h0
    simp [hs, Finset.sum_add_distrib, h0]
  have hadm {w : X → ℝ} (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 w)
      (h : ∀ x, complexLaplacian E κ w x = 0) :
      IsAdmissiblePotential κ κ.val {μ | 0 < ∑ i, μ i} w :=
    ⟨hw, fun x ↦ by rw [Set.mem_ofPred_eq, hsum hw h x]; exact_mod_cast hn⟩
  have h0 (x : X) : complexLaplacian E κ (fun _ ↦ (0 : ℝ)) x = 0 := complexLaplacian_const κ 0 x
  obtain ⟨a, ha⟩ := (hadm contMDiff_const h0).exists_sub_eq_const (hadm hu h)
    (fun x ↦ (hsum hu h x).trans (hsum contMDiff_const h0 x).symm) isAdmissiblePair_sum
    (convex_halfSpace_gt (by constructor <;> simp [Finset.sum_add_distrib, Finset.mul_sum]) 0) hκ
    (κ.isSmoothForm.of_le (by simp)) fun x ↦ hκ.invariant.apply_I_smul_I_smul x
  exact ⟨a, funext fun x ↦ by simpa using congrFun ha x⟩

/-- **The kernel of the complex Laplacian is the constants**, on a compact connected complex
manifold with any Hermitian metric `κ`, closed or not. -/
theorem complexLaplacian_eq_zero_iff_exists_eq_const
    (hκ : κ.Compatible J) (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 u) :
    (∀ x, complexLaplacian E κ u x = 0) ↔ ∃ a : ℝ, u = fun _ ↦ a :=
  ⟨hκ.exists_eq_const_of_complexLaplacian_eq_zero hu, by
    rintro ⟨a, rfl⟩ x
    exact complexLaplacian_const κ a x⟩

end Kernel

end SmoothTwoForm.Compatible

end TauCeti
