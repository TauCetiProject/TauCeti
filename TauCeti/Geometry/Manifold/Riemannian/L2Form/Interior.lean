/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Interior
public import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Measure
import TauCeti.Geometry.Manifold.DeRham.Wedge
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.Riemannian.FormMetric
import TauCeti.Geometry.Manifold.Riemannian.L2Form.Adjoint
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Dual

/-!
# The `L²` pairing of the component of a two-form along a vector field

Let `M` be an oriented Riemannian manifold, of any dimension, with a smooth vector field `T` and its
dual one-form `σ = ⟪T, ·⟫`, and let `F` be a compactly supported two-form. If `T` is a unit field,
`σ ∧ ι_T F` is the component of `F` along `T`. This file shows that `σ ∧ ι_T F` is smooth and
compactly supported, and computes and bounds its `L²` pairing with a two-form.

## Main results

* `TauCeti.SmoothForm.exists_mem_compactlySupportedForms_coe_eq_wedge_interior`: `σ ∧ ι_T F` is
  smooth and compactly supported.
* `TauCeti.SmoothForm.integral_sum_apply_mul_eq_integralTopForm`: in orthonormal bases `(eᵢ)`,
  `∫ ∑ᵢ F(T, eᵢ) ℓ(eᵢ) dV = ∫_M ⟨σ ∧ ι_T F, G⟩ vol` when `ℓ(v) = ⟨σ ∧ v♭, G⟩` for `v ⊥ T`.
* `TauCeti.SmoothForm.sq_integralTopForm_inner_wedge_interior_le`: for a unit field `T`,
  `(∫_M ⟨σ ∧ ι_T F, η⟩ vol)² ≤ ∫_M |ι_T F|² vol * ∫_M |η|² vol`.
-/

public section

noncomputable section

open MeasureTheory Module Bundle
open scoped RealInnerProductSpace Manifold ContDiff

namespace TauCeti.SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {T : (x : M) → TangentSpace I x} {σ : RoughForm I M ℝ 1}

/-- **The component of a two-form along a vector field is smooth.** For a smooth vector field `T`
with dual one-form `σ = ⟪T, ·⟫` and a compactly supported two-form `F`, the two-form `σ ∧ ι_T F` is
smooth and compactly supported. -/
theorem exists_mem_compactlySupportedForms_coe_eq_wedge_interior
    (hTs : ContMDiff I I.tangent ∞ fun x ↦ (T x : TangentBundle I M))
    (hσ : ∀ x, σ x =
      ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ 0 (innerSL ℝ (T x)))
    {F : SmoothForm I M ℝ 2} (hF : F ∈ compactlySupportedForms I M 2) :
    ∃ a ∈ compactlySupportedForms I M 2, a.val = σ.wedge (RoughForm.interior T F.val) := by
  have hσs : IsSmoothForm I ∞ σ := by
    rw [show σ = _ from funext hσ]
    exact isSmoothForm_ofSubsingleton_iff.2
      (IsContMDiffRiemannianBundle.contMDiff_innerSL.clm_bundle_apply hTs)
  obtain ⟨ιF, hc, hιF⟩ := exists_mem_compactlySupportedForms_coe_eq_interior hTs hF
  exact ⟨wedge ⟨σ, hσs.mem_smoothBundleForms⟩ ιF, wedge_mem_compactlySupportedForms _ hc,
    by rw [coe_wedge, hιF]⟩

variable [FiniteDimensional ℝ E] [SigmaCompactSpace M] {m : ℕ}

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- `contMDiff_alternatingFormInner` needs `C^(∞ + 1)` charts. -/
local instance wedgeInteriorIsManifoldTopAddOne : IsManifold I (∞ + 1) M := by
  simpa using (inferInstance : IsManifold I ∞ M)

/-- **The integral of a contraction with `ι_T F` in an orthonormal basis.** On an oriented
Riemannian manifold, let `T` be a smooth vector field, `F` a compactly supported two-form, `G` a
two-form, and `ℓ` a functional on each tangent space with `ℓ(v) = ⟨T♭ ∧ v♭, G⟩` for `v ⊥ T`.
Let `(eᵢ)` be an orthonormal basis of each tangent space; neither the bases nor `ℓ` need vary
continuously. Then `∫ ∑ᵢ F(T, eᵢ) ℓ(eᵢ) dV = ∫_M ⟨T♭ ∧ ι_T F, G⟩ vol`. -/
theorem integral_sum_apply_mul_eq_integralTopForm [MeasurableSpace M] [BorelSpace M]
    (o : Manifold.Orientation I M (Fin m))
    (hTs : ContMDiff I I.tangent ∞ fun x ↦ (T x : TangentBundle I M))
    {F : SmoothForm I M ℝ 2} (hF : F ∈ compactlySupportedForms I M 2) (G : SmoothForm I M ℝ 2)
    {ℓ : ∀ x : M, TangentSpace I x →ₗ[ℝ] ℝ}
    (hℓ : ∀ x (v : TangentSpace I x), ⟪v, T x⟫ = 0 →
      ℓ x v = alternatingFormInner (TangentSpace I x) 2
        ((ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
          (innerSL ℝ (T x))).wedge
          (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
            (innerSL ℝ v))) (G.val x))
    {ι : Type*} [Fintype ι] (b : ∀ x, OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ∫ x, ∑ i, F.val x ![T x, b x i] * ℓ x (b x i) ∂riemannianVolume I M =
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) 2
        ((RoughForm.wedge (fun x ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ 0
          (innerSL ℝ (T x))) (RoughForm.interior T F.val)) x) (G.val x) •
            riemannianVolumeForm o x) := by
  let ds : RoughForm I M ℝ 1 := fun x ↦
    ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ 0 (innerSL ℝ (T x))
  have hpt (x : M) : ∑ i, F.val x ![T x, b x i] * ℓ x (b x i) =
      alternatingFormInner (TangentSpace I x) 2 ((ds.wedge (RoughForm.interior T F.val)) x)
        (G.val x) := by
    rw [RoughForm.wedge_def, RoughForm.wedgeWith_apply', ← ContinuousAlternatingMap.wedge_def,
      RoughForm.interior_apply_eq_curryLeft]
    exact (F.val x).sum_apply_mul_eq_alternatingFormInner_wedge_curryLeft (b x) (hℓ x)
  -- The integrand is continuous and compactly supported.
  obtain ⟨a, ha, hads⟩ := exists_mem_compactlySupportedForms_coe_eq_wedge_interior hTs
    (fun _ ↦ rfl) hF
  have hcont := (a.isSmoothForm.contMDiff_alternatingFormInner G.isSmoothForm).continuous
  have hsupp := (mem_compactlySupportedForms I).mp ha
  rw [hads] at hcont hsupp
  rw [integral_congr_ae (.of_forall hpt)]
  exact (integralTopForm_smul_riemannianVolumeForm o hcont (by
    simpa only [formMetric_inner] using (formMetric I M 2).hasCompactSupport_inner
      (.inl hsupp))).symm

/-- **The component of a two-form along a unit vector field pairs with two-forms by
Cauchy–Schwarz.** On an oriented Riemannian manifold, let `T` be a smooth unit vector field
with dual one-form `σ = ⟪T, ·⟫`, and let `F` and `η` be compactly supported two-forms. Then
`(∫_M ⟨σ ∧ ι_T F, η⟩ vol)² ≤ ∫_M |ι_T F|² vol * ∫_M |η|² vol`. -/
theorem sq_integralTopForm_inner_wedge_interior_le (o : Manifold.Orientation I M (Fin m))
    (hT : ∀ x, ‖T x‖ = 1) (hTs : ContMDiff I I.tangent ∞ fun x ↦ (T x : TangentBundle I M))
    (hσ : ∀ x, σ x =
      ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ 0 (innerSL ℝ (T x)))
    {F η : SmoothForm I M ℝ 2} (hF : F ∈ compactlySupportedForms I M 2)
    (hη : η ∈ compactlySupportedForms I M 2) :
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) 2
        ((σ.wedge (RoughForm.interior T F.val)) x) (η.val x) • riemannianVolumeForm o x) ^ 2 ≤
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) 1
        (RoughForm.interior T F.val x) (RoughForm.interior T F.val x) •
          riemannianVolumeForm o x) *
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) 2 (η.val x) (η.val x) •
        riemannianVolumeForm o x) := by
  obtain ⟨a, ha, hads⟩ := exists_mem_compactlySupportedForms_coe_eq_wedge_interior hTs hσ hF
  have h := sq_integralTopForm_inner_smul_riemannianVolumeForm_le o ha hη
  -- `|σ ∧ ι_T F|² = |ι_T F|²` at every point.
  have key (x : M) : alternatingFormInner (TangentSpace I x) 2 (a.val x) (a.val x) =
      alternatingFormInner (TangentSpace I x) 1 (RoughForm.interior T F.val x)
        (RoughForm.interior T F.val x) := by
    have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
    rw [hads, RoughForm.wedge_def, RoughForm.wedgeWith_apply',
      ← ContinuousAlternatingMap.wedge_def, hσ x, RoughForm.interior_apply_eq_curryLeft]
    exact alternatingFormInner_ofSubsingleton_innerSL_wedge_curryLeft_self (hT x) (F.val x)
  simp only [key] at h
  rwa [hads] at h

end TauCeti.SmoothForm
