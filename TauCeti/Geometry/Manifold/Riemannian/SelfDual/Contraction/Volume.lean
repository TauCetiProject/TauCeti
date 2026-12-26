/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.SelfDual.Contraction
public import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Measure
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Alternating
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.Riemannian.FormMetric

/-!
# The energy identity of a two-form split along a unit vector field, in an orthonormal basis

Let `M` be an oriented Riemannian four-manifold with a unit vector field `T` and its dual
one-form `ds = ⟪T, ·⟫`, and let `F` be a two-form on `M`. In the square of a Dirac operator the
curvature `F` enters through a sum `∑ᵢ F(T, eᵢ) ℓ(eᵢ)` over an orthonormal basis `(eᵢ)`, where `ℓ`
is a functional on the tangent space made from the spinor. This file evaluates such a sum when
`ℓ(v) = ⟨ds ∧ v♭, F⁺⟩` for `v ⊥ T`, as the curvature equation of the Seiberg–Witten equations
provides. The vector `∑ᵢ F(T, eᵢ) eᵢ` is the metric dual of `ι_T F`, and it is orthogonal to `T`, so
the sum is `⟨ds ∧ ι_T F, F⁺⟩`, and its integral is

`2 ∫ ∑ᵢ F(T, eᵢ) ℓ(eᵢ) dV = ∫ |ι_T F|² dV + (∫_M F ∧ F) / 2`

for the Riemannian volume `dV`, by
`TauCeti.SmoothForm.two_mul_integralTopForm_inner_wedge_interior_selfDualPart`.

## Main results

* `TauCeti.RoughForm.sum_apply_mul_eq_alternatingFormInner_wedge_interior`: the pointwise
  evaluation of the sum.
* `TauCeti.SmoothForm.two_mul_integral_sum_apply_mul_eq`: its integral for a compactly supported
  two-form.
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

/-- **Contraction with `ι_T F` in an orthonormal basis.** Let `F` be a two-form, `G` a two-form at
`x`, and `ℓ` a functional on the tangent space at `x` with `ℓ(v) = ⟨T♭ ∧ v♭, G⟩` for `v ⊥ T`. Then
`∑ᵢ F(T, eᵢ) ℓ(eᵢ) = ⟨T♭ ∧ ι_T F, G⟩` for every orthonormal basis `(eᵢ)` of the tangent space. -/
theorem RoughForm.sum_apply_mul_eq_alternatingFormInner_wedge_interior {x : M} {ι : Type*}
    [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (F : RoughForm I M ℝ 2)
    {G : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {ℓ : TangentSpace I x →ₗ[ℝ] ℝ}
    (hℓ : ∀ v : TangentSpace I x, ⟪v, T x⟫ = 0 → ℓ v = alternatingFormInner (TangentSpace I x) 2
      ((ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
        (innerSL ℝ (T x))).wedge
        (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
          (innerSL ℝ v))) G) :
    ∑ i, F x ![T x, b i] * ℓ (b i) = alternatingFormInner (TangentSpace I x) 2
      ((ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
        (innerSL ℝ (T x))).wedge (F.interior T x)) G := by
  set v := ∑ i, F x ![T x, b i] • b i with hv_def
  -- The contraction `ι_T F` at `x` is the metric dual of `v`.
  have hv (u : TangentSpace I x) : F x ![T x, u] = ⟪v, u⟫ := by
    simpa only [ContinuousAlternatingMap.coe_toAlternatingMap, conj_trivial] using
      (F x).toAlternatingMap.apply_vecCons_eq_inner_sum b (T x) u
  have hvT : ⟪v, T x⟫ = 0 := by
    rw [← hv]
    exact (F x).map_eq_zero_of_eq ![T x, T x] (i := 0) (j := 1) rfl (by decide)
  have hflat : ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
      (innerSL ℝ v) = F.interior T x := by
    rw [RoughForm.interior_apply_eq_curryLeft]
    ext w
    have hw : (Fin.cons (T x) w : Fin 2 → TangentSpace I x) = ![T x, w 0] := by
      ext j
      fin_cases j <;> rfl
    rw [ContinuousAlternatingMap.ofSubsingleton_apply_apply, innerSL_apply_apply]
    exact (hv (w 0)).symm.trans (congrArg (F x) hw.symm)
  rw [← hflat, ← hℓ v hvT, hv_def, map_sum]
  simp only [map_smul, smul_eq_mul]

namespace SmoothForm

variable [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]

local instance contractionVolumeIsContinuousRiemannianBundle :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)

/-- `contMDiff_alternatingFormInner` needs `C^(∞ + 1)` charts. -/
local instance contractionVolumeIsManifoldTopAddOne : IsManifold I (∞ + 1) M := by
  simpa using (inferInstance : IsManifold I ∞ M)

omit [T2Space M] in
/-- The energy `∫ |ι_T F|² dV` for the Riemannian volume is the integral of the top form
`|ι_T F|² vol`, for a compactly supported two-form `F`. -/
private theorem integralTopForm_interior_smul_riemannianVolumeForm
    (o : Manifold.Orientation I M (Fin (2 + 2)))
    (hTs : ContMDiff I I.tangent ∞ fun x ↦ (T x : TangentBundle I M))
    {F : SmoothForm I M ℝ 2} (hF : F ∈ compactlySupportedForms I M 2) :
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) 1
        (RoughForm.interior T F.val x) (RoughForm.interior T F.val x) • riemannianVolumeForm o x) =
      ∫ x, alternatingFormInner (TangentSpace I x) 1 (RoughForm.interior T F.val x)
        (RoughForm.interior T F.val x) ∂riemannianVolume I M := by
  have hι : IsSmoothForm I ∞ (RoughForm.interior T F.val) := F.isSmoothForm.interior hTs
  refine integralTopForm_smul_riemannianVolumeForm o
    (hι.contMDiff_alternatingFormInner hι).continuous ?_
  simpa only [formMetric_inner] using (formMetric I M 1).hasCompactSupport_inner
    (.inl (RoughForm.isCompact_tsupport_interior T ((mem_compactlySupportedForms I).mp hF)))

omit [T2Space M] in
/-- **Vanishing from the energy `∫ |ι_T F|² dV + (∫_M F ∧ F) / 2`.** On an oriented Riemannian
four-manifold, let `T` be a smooth unit vector field and `F` a compactly supported two-form with
`∫ |ι_T F|² dV + (∫_M F ∧ F) / 2 ≤ 0` for the Riemannian volume. If `∫_M F ∧ F ≥ 0`, then
`ι_T F = 0` and `∫_M F ∧ F = 0`. -/
theorem interior_eq_zero_and_integralTopForm_wedge_eq_zero_of_integral_add_nonpos
    (o : Manifold.Orientation I M (Fin (2 + 2))) (hT : ∀ x, ‖T x‖ = 1)
    (hTs : ContMDiff I I.tangent ∞ fun x ↦ (T x : TangentBundle I M))
    {F : SmoothForm I M ℝ 2} (hF : F ∈ compactlySupportedForms I M 2)
    (hneg : ∫ x, alternatingFormInner (TangentSpace I x) 1 (RoughForm.interior T F.val x)
          (RoughForm.interior T F.val x) ∂riemannianVolume I M +
        integralTopForm o (RoughForm.wedge F.val F.val) / 2 ≤ 0)
    (hpos : 0 ≤ integralTopForm o (RoughForm.wedge F.val F.val)) :
    RoughForm.interior T F.val = 0 ∧ integralTopForm o (RoughForm.wedge F.val F.val) = 0 := by
  have h := two_mul_integralTopForm_inner_wedge_interior_selfDualPart o hT hTs (fun _ ↦ rfl) hF
  rw [integralTopForm_interior_smul_riemannianVolumeForm o hTs hF] at h
  exact interior_eq_zero_and_integralTopForm_wedge_eq_zero_of_integralTopForm_nonpos o hT hTs
    (fun _ ↦ rfl) hF (by linarith) hpos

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
  let ds : RoughForm I M ℝ 1 := fun x ↦
    ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ 0 (innerSL ℝ (T x))
  have hpt (x : M) : ∑ i, F.val x ![T x, b x i] * ℓ x (b x i) =
      alternatingFormInner (TangentSpace I x) 2 ((ds.wedge (RoughForm.interior T F.val)) x)
        ((selfDualPart o F).val x) := by
    rw [RoughForm.sum_apply_mul_eq_alternatingFormInner_wedge_interior (b x) F.val (hℓ x),
      RoughForm.wedge_def, RoughForm.wedgeWith_apply', ← ContinuousAlternatingMap.wedge_def]
  -- The one-form `ds = ⟪T, ·⟫` is smooth, so the integrands are continuous.
  have hds : IsSmoothForm I ∞ ds := by
    let g := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun y : M ↦ TangentSpace I y)
    have hg (x : M) : g.inner x (T x) = innerSL ℝ (T x) := by
      ext w
      simp only [g, ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
      -- `RiemannianBundle` installs `RiemannianBundle.g.inner` as the fibre `Inner.inner`.
      rfl
    simp only [ds, ← hg]
    exact isSmoothForm_ofSubsingleton_iff.2 (g.contMDiff.clm_bundle_apply hTs)
  have hιs : IsSmoothForm I ∞ (RoughForm.interior T F.val) := F.isSmoothForm.interior hTs
  let dsF : SmoothForm I M ℝ 1 := ⟨ds, hds.mem_smoothBundleForms⟩
  let ιF : SmoothForm I M ℝ 1 := ⟨RoughForm.interior T F.val, hιs.mem_smoothBundleForms⟩
  have hcont := ((SmoothForm.wedge dsF ιF).isSmoothForm.contMDiff_alternatingFormInner
    (selfDualPart o F).isSmoothForm).continuous
  rw [SmoothForm.coe_wedge] at hcont
  rw [integral_congr_ae (.of_forall hpt),
    ← integralTopForm_smul_riemannianVolumeForm o hcont
      (by
        simpa only [formMetric_inner] using (formMetric I M (1 + 1)).hasCompactSupport_inner
          (ξ := RoughForm.wedge dsF.val ιF.val) (.inr ((mem_compactlySupportedForms I).mp
            (selfDualPart_mem_compactlySupportedForms o hF)))),
    two_mul_integralTopForm_inner_wedge_interior_selfDualPart o hT hTs (fun _ ↦ rfl) hF,
    integralTopForm_interior_smul_riemannianVolumeForm o hTs hF]

end SmoothForm

end TauCeti
