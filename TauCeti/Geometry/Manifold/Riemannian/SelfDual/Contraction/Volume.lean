/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.SelfDual.Contraction
public import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Measure
import TauCeti.Analysis.InnerProductSpace.AlternatingForm
import TauCeti.Geometry.Manifold.Riemannian.FormMetric
import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Pairing

/-!
# The energy identity of a two-form split along a unit vector field, in an orthonormal basis

Let `M` be an oriented Riemannian four-manifold with a unit vector field `T` and its dual
one-form `ds = ⟪T, ·⟫`, and let `F` be a two-form on `M`. In the square of a Dirac operator the
curvature `F` enters through a sum `∑ᵢ F(T, eᵢ) ℓ(eᵢ)` over an orthonormal basis `(eᵢ)`, where `ℓ`
is a functional on the tangent space made from the spinor. This file evaluates such a sum when
`ℓ(v) = ⟨ds ∧ v♭, F⁺⟩` for `v ⊥ T`, as the curvature equation of the Seiberg–Witten equations
provides. The vector `∑ᵢ F(T, eᵢ) eᵢ` is the metric dual of `ι_T F`, and it is orthogonal to `T`, so
the sum is `⟨ds ∧ ι_T F, F⁺⟩`, by
`ContinuousAlternatingMap.sum_apply_mul_eq_alternatingFormInner_wedge_curryLeft`. Its integral is

`2 ∫ ∑ᵢ F(T, eᵢ) ℓ(eᵢ) dV = ∫ |ι_T F|² dV + (∫_M F ∧ F) / 2`

for the Riemannian volume `dV`, by
`TauCeti.SmoothForm.two_mul_integralTopForm_inner_wedge_interior_selfDualPart`.

## Main results

* `TauCeti.SmoothForm.integral_alternatingFormInner_interior_eq_integralTopForm`: the energy
  `∫ |ι_T F|² dV` is the integral of the top form `|ι_T F|² vol`.
* `TauCeti.SmoothForm.integral_sum_apply_mul_eq_integralTopForm`: the integral of the sum when
  `ℓ(v) = ⟨ds ∧ v♭, G⟩` for `v ⊥ T` and any two-form `G`.
* `TauCeti.SmoothForm.two_mul_integral_sum_apply_mul_eq`: the integral of the sum for a compactly
  supported two-form, and `TauCeti.SmoothForm.two_mul_integral_sum_apply_mul_eq_sub`, the same for
  `ℓ(v) = ⟨ds ∧ v♭, F⁺ - η⟩`.
* `SmoothForm.interior_eq_zero_and_integralTopForm_wedge_eq_zero_of_integral_add_nonpos`, in the
  namespace `TauCeti`: if the right side is nonpositive and `∫_M F ∧ F ≥ 0`, then `ι_T F = 0` and
  `∫_M F ∧ F = 0`.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §5.2.
-/

public section

noncomputable section

open MeasureTheory Module Bundle
open scoped RealInnerProductSpace Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {T : (x : M) → TangentSpace I x}

namespace SmoothForm

variable [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- `contMDiff_alternatingFormInner` needs `C^(∞ + 1)` charts. -/
local instance contractionVolumeIsManifoldTopAddOne : IsManifold I (∞ + 1) M := by
  simpa using (inferInstance : IsManifold I ∞ M)

omit [T2Space M] in
/-- **The energy of `ι_T F` against the Riemannian measure.** On an oriented Riemannian manifold,
let `T` be a smooth vector field and `F` a compactly supported `(k + 1)`-form. Then the energy
`∫ |ι_T F|² dV` for the Riemannian volume is the integral `∫_M |ι_T F|² vol` of a top form. -/
theorem integral_alternatingFormInner_interior_eq_integralTopForm {m k : ℕ}
    (o : Manifold.Orientation I M (Fin m))
    (hTs : ContMDiff I I.tangent ∞ fun x ↦ (T x : TangentBundle I M))
    {F : SmoothForm I M ℝ (k + 1)} (hF : F ∈ compactlySupportedForms I M (k + 1)) :
    ∫ x, alternatingFormInner (TangentSpace I x) k (RoughForm.interior T F.val x)
        (RoughForm.interior T F.val x) ∂riemannianVolume I M =
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        (RoughForm.interior T F.val x) (RoughForm.interior T F.val x) •
          riemannianVolumeForm o x) := by
  obtain ⟨ιF, hιc, hιF⟩ := exists_mem_compactlySupportedForms_coe_eq_interior hTs hF
  rw [← hιF]
  exact (integralTopForm_inner_self_smul_riemannianVolumeForm o hιc).symm

omit [T2Space M] in
/-- **Vanishing from the energy `∫ |ι_T F|² dV + (∫_M F ∧ F) / 2`.** On an oriented Riemannian
four-manifold, let `T` be a smooth vector field and `F` a compactly supported two-form with
`∫ |ι_T F|² dV + (∫_M F ∧ F) / 2 ≤ 0` for the Riemannian volume. If `∫_M F ∧ F ≥ 0`, then
`ι_T F = 0` and `∫_M F ∧ F = 0`. -/
theorem interior_eq_zero_and_integralTopForm_wedge_eq_zero_of_integral_add_nonpos
    (o : Manifold.Orientation I M (Fin (2 + 2)))
    (hTs : ContMDiff I I.tangent ∞ fun x ↦ (T x : TangentBundle I M))
    {F : SmoothForm I M ℝ 2} (hF : F ∈ compactlySupportedForms I M 2)
    (hneg : ∫ x, alternatingFormInner (TangentSpace I x) 1 (RoughForm.interior T F.val x)
          (RoughForm.interior T F.val x) ∂riemannianVolume I M +
        integralTopForm o (RoughForm.wedge F.val F.val) / 2 ≤ 0)
    (hpos : 0 ≤ integralTopForm o (RoughForm.wedge F.val F.val)) :
    RoughForm.interior T F.val = 0 ∧ integralTopForm o (RoughForm.wedge F.val F.val) = 0 := by
  -- The energy is the integral of the top form `|ι_T F|² vol`.
  refine interior_eq_zero_and_integralTopForm_wedge_eq_zero_of_integralTopForm_add_nonpos o hTs hF
    ?_ hpos
  rwa [← integral_alternatingFormInner_interior_eq_integralTopForm o hTs hF]

omit [T2Space M] in
/-- **The integral of a contraction with `ι_T F` in an orthonormal basis.** On an oriented
Riemannian four-manifold, let `T` be a smooth vector field, `F` a compactly supported two-form,
`G` a two-form, and `ℓ` a functional on each tangent space with `ℓ(v) = ⟨T♭ ∧ v♭, G⟩` for `v ⊥ T`.
Let `(eᵢ)` be an orthonormal basis of each tangent space; neither the bases nor `ℓ` need vary
continuously. Then `∫ ∑ᵢ F(T, eᵢ) ℓ(eᵢ) dV = ∫_M ⟨T♭ ∧ ι_T F, G⟩ vol`. -/
theorem integral_sum_apply_mul_eq_integralTopForm (o : Manifold.Orientation I M (Fin (2 + 2)))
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

omit [T2Space M] in
/-- **The integrated curvature term of a two-form split along a unit vector field, with a
perturbation.** On an oriented Riemannian four-manifold, let `T` be a smooth unit vector field, `F`
a compactly supported two-form with self-dual part `F⁺`, `η` a two-form, and `ℓ` a functional on
each tangent space with `ℓ(v) = ⟨T♭ ∧ v♭, F⁺ - η⟩` for `v ⊥ T`. Let `(eᵢ)` be an orthonormal basis
of each tangent space; neither the bases nor `ℓ` need vary continuously. Then

`2 ∫ ∑ᵢ F(T, eᵢ) ℓ(eᵢ) dV = ∫ |ι_T F|² dV + (∫_M F ∧ F) / 2 - 2 ∫_M ⟨T♭ ∧ ι_T F, η⟩ vol`

for the Riemannian volume. -/
theorem two_mul_integral_sum_apply_mul_eq_sub (o : Manifold.Orientation I M (Fin (2 + 2)))
    (hT : ∀ x, ‖T x‖ = 1) (hTs : ContMDiff I I.tangent ∞ fun x ↦ (T x : TangentBundle I M))
    {F : SmoothForm I M ℝ 2} (hF : F ∈ compactlySupportedForms I M 2) (η : SmoothForm I M ℝ 2)
    {ℓ : ∀ x : M, TangentSpace I x →ₗ[ℝ] ℝ}
    (hℓ : ∀ x (v : TangentSpace I x), ⟪v, T x⟫ = 0 →
      ℓ x v = alternatingFormInner (TangentSpace I x) 2
        ((ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
          (innerSL ℝ (T x))).wedge
          (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
            (innerSL ℝ v))) ((selfDualPart o F - η).val x))
    {ι : Type*} [Fintype ι] (b : ∀ x, OrthonormalBasis ι ℝ (TangentSpace I x)) :
    2 * ∫ x, ∑ i, F.val x ![T x, b x i] * ℓ x (b x i) ∂riemannianVolume I M =
      ∫ x, alternatingFormInner (TangentSpace I x) 1 (RoughForm.interior T F.val x)
          (RoughForm.interior T F.val x) ∂riemannianVolume I M +
        integralTopForm o (RoughForm.wedge F.val F.val) / 2 -
      2 * integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) 2
        ((RoughForm.wedge (fun x ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ 0
          (innerSL ℝ (T x))) (RoughForm.interior T F.val)) x) (η.val x) •
            riemannianVolumeForm o x) := by
  rw [integral_sum_apply_mul_eq_integralTopForm o hTs hF (selfDualPart o F - η) hℓ b,
    integral_alternatingFormInner_interior_eq_integralTopForm o hTs hF,
    ← two_mul_integralTopForm_inner_wedge_interior_selfDualPart o hT hTs (fun _ ↦ rfl) hF]
  -- The pairing with `T♭ ∧ ι_T F` is additive.
  obtain ⟨a, ha, hads⟩ := exists_mem_compactlySupportedForms_coe_eq_wedge_interior hTs
    (fun _ ↦ rfl) hF
  have h := integralTopForm_inner_add_left o (show 2 + 2 = 2 + 2 from rfl)
    (selfDualPart o F - η) η a (.inr ha)
  rw [sub_add_cancel] at h
  simp only [RoughForm.integralTopForm_inner_smul_riemannianVolumeForm_comm o _ a.val] at h
  rw [hads] at h
  rw [h]
  ring

omit [T2Space M] in
/-- **The integrated curvature term of a two-form split along a unit vector field.** On an oriented
Riemannian four-manifold, let `T` be a smooth unit vector field, `F` a compactly supported two-form
with self-dual part `F⁺`, and `ℓ` a functional on each tangent space with `ℓ(v) = ⟨T♭ ∧ v♭, F⁺⟩`
for `v ⊥ T`. Let `(eᵢ)` be an orthonormal basis of each tangent space; neither the bases nor `ℓ`
need vary continuously. Then

`2 ∫ ∑ᵢ F(T, eᵢ) ℓ(eᵢ) dV = ∫ |ι_T F|² dV + (∫_M F ∧ F) / 2`

for the Riemannian volume. -/
theorem two_mul_integral_sum_apply_mul_eq (o : Manifold.Orientation I M (Fin (2 + 2)))
    (hT : ∀ x, ‖T x‖ = 1) (hTs : ContMDiff I I.tangent ∞ fun x ↦ (T x : TangentBundle I M))
    {F : SmoothForm I M ℝ 2} (hF : F ∈ compactlySupportedForms I M 2)
    {ℓ : ∀ x : M, TangentSpace I x →ₗ[ℝ] ℝ}
    (hℓ : ∀ x (v : TangentSpace I x), ⟪v, T x⟫ = 0 →
      ℓ x v = alternatingFormInner (TangentSpace I x) 2
        ((ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
          (innerSL ℝ (T x))).wedge
          (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
            (innerSL ℝ v))) ((selfDualPart o F).val x))
    {ι : Type*} [Fintype ι] (b : ∀ x, OrthonormalBasis ι ℝ (TangentSpace I x)) :
    2 * ∫ x, ∑ i, F.val x ![T x, b x i] * ℓ x (b x i) ∂riemannianVolume I M =
      ∫ x, alternatingFormInner (TangentSpace I x) 1 (RoughForm.interior T F.val x)
          (RoughForm.interior T F.val x) ∂riemannianVolume I M +
        integralTopForm o (RoughForm.wedge F.val F.val) / 2 := by
  have h := two_mul_integral_sum_apply_mul_eq_sub o hT hTs hF 0
    (fun x v hv ↦ by rw [sub_zero]; exact hℓ x v hv) b
  simpa [← Pi.zero_def] using h

end SmoothForm

end TauCeti
