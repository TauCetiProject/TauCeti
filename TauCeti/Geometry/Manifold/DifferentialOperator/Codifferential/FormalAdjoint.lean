/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.Codifferential
public import TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.Basic
public import TauCeti.Geometry.Manifold.Riemannian.FormMetric
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.WithFiberMetric
import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Green
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Measure

/-!
# The codifferential is the formal adjoint of the exterior derivative on sections

Let `M` be an oriented Riemannian manifold without boundary, of dimension `m`. The exterior
derivative `d : Γ(Λᵏ T*M) → Γ(Λᵏ⁺¹ T*M)` (`TauCeti.mextDerivSection`), the codifferential
`d* : Γ(Λᵏ⁺¹ T*M) → Γ(Λᵏ T*M)` (`TauCeti.codifferentialSection`) and the Hodge Laplacian
`Δ = d*d + dd*` (`TauCeti.hodgeLaplacianSection`) act on the smooth sections of the bundles of
real forms. These bundles carry the Gram inner product of forms (`TauCeti.formMetric`), and their
copies carrying it (`TauCeti.WithFiberMetric`) are the bundles whose `L²` sections are the
square-integrable forms. Read on these copies through the identification of smooth sections
`TauCeti.WithFiberMetric.contMDiffSectionEquiv`, the three operators are operators between smooth
sections of Riemannian bundles, for which formal adjoints with respect to the Riemannian volume
are defined (`LinearMap.IsFormalAdjoint`) and unique (`LinearMap.formalAdjoint`).

This file shows that `d*` is the formal adjoint of `d`:

`∫_M ⟨d α, β⟩ d(vol_g) = ∫_M ⟨α, d* β⟩ d(vol_g)`

for smooth forms `α` and `β`, one of them compactly supported
(`TauCeti.isFormalAdjoint_mextDerivSection_codifferentialSection`). This is Green's formula
`TauCeti.SmoothForm.integralTopForm_inner_mextDeriv_eq_inner_codifferential`, an identity between
integrals of top forms, rewritten as an identity between integrals against the Riemannian volume
measure. So the formal adjoint of `d`, which the general theory provides for every differential
operator, is the codifferential (`TauCeti.formalAdjoint_mextDerivSection`), and conversely
(`TauCeti.formalAdjoint_codifferentialSection`). In particular the Hodge Laplacian is the Laplacian
`d^† d + d d^†` that the de Rham complex defines through formal adjoints alone, in every degree
(`TauCeti.hodgeLaplacianSection_add_one_add_one_eq_formalAdjoint_comp_add_comp_formalAdjoint`,
`TauCeti.hodgeLaplacianSection_zero_add_one_eq_formalAdjoint_comp`,
`TauCeti.hodgeLaplacianSection_add_one_zero_eq_comp_formalAdjoint`), and it is formally
self-adjoint (`TauCeti.isFormalAdjoint_hodgeLaplacianSection`), so it is its own formal adjoint
(`TauCeti.formalAdjoint_hodgeLaplacianSection`).

## Main results

* `TauCeti.isFormalAdjoint_mextDerivSection_codifferentialSection`: `d*` is a formal adjoint of `d`
  for the Gram inner product of forms and the Riemannian volume.
* `TauCeti.isFormalAdjoint_mextDerivSection_codifferentialSection_alternatingFormRiemannianMetric`:
  the same for the smooth Gram metrics `TauCeti.alternatingFormRiemannianMetric` on forms.
* `TauCeti.formalAdjoint_mextDerivSection`, `TauCeti.formalAdjoint_codifferentialSection`: the
  formal adjoint of `d` is `d*`, and that of `d*` is `d`.
* `TauCeti.isFormalAdjoint_hodgeLaplacianSection`, `TauCeti.formalAdjoint_hodgeLaplacianSection`:
  the Hodge Laplacian is formally self-adjoint, so it is its own formal adjoint.
* `TauCeti.isFormalAdjoint_hodgeLaplacianSection_alternatingFormRiemannianMetric`: the Hodge
  Laplacian is formally self-adjoint for the smooth Gram metric.
* `TauCeti.hodgeLaplacianSection_add_one_add_one_eq_formalAdjoint_comp_add_comp_formalAdjoint`,
  `TauCeti.hodgeLaplacianSection_zero_add_one_eq_formalAdjoint_comp`,
  `TauCeti.hodgeLaplacianSection_add_one_zero_eq_comp_formalAdjoint`: the Hodge Laplacian is
  `d^† d + d d^†`, with `d^†` the formal adjoint of `d`.

## References

* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics 94, Springer (1983), §6.1–6.2.
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {m k l : ℕ}

/-- The Gram metric of forms and the Riemannian volume need only a continuous metric. -/
local instance instIsContinuousRiemannianBundleTangentSpaceFormalAdjoint :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := 1) (F := E) (V := fun x : M ↦ TangentSpace I x)

omit [BoundarylessManifold I M] [T2Space M] in
/-- Let `P : Γ(Λⁱ T*M) → Γ(Λʲ T*M)` and `Q : Γ(Λʲ T*M) → Γ(Λⁱ T*M)` be operators on smooth sections
that do not enlarge supports and are the operators `L_P` and `L_Q` on smooth forms. If
`∫_M ⟨L_P α, β⟩ vol = ∫_M ⟨α, L_Q β⟩ vol` for smooth forms `α` and `β`, one of them compactly
supported, then `Q` is a formal adjoint of `P` for the Gram inner product of forms and the
Riemannian volume measure. -/
private theorem isFormalAdjoint_of_integralTopForm {i j : ℕ}
    (o : Manifold.Orientation I M (Fin m))
    {P : Cₛ^∞⟮I; E [⋀^Fin i]→L[ℝ] ℝ,
        fun x : M ↦ TangentSpace I x [⋀^Fin i]→L[ℝ] Trivial M ℝ x⟯ →ₗ[ℝ]
      Cₛ^∞⟮I; E [⋀^Fin j]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin j]→L[ℝ] Trivial M ℝ x⟯}
    {Q : Cₛ^∞⟮I; E [⋀^Fin j]→L[ℝ] ℝ,
        fun x : M ↦ TangentSpace I x [⋀^Fin j]→L[ℝ] Trivial M ℝ x⟯ →ₗ[ℝ]
      Cₛ^∞⟮I; E [⋀^Fin i]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin i]→L[ℝ] Trivial M ℝ x⟯}
    {LP : SmoothForm I M ℝ i →ₗ[ℝ] SmoothForm I M ℝ j}
    {LQ : SmoothForm I M ℝ j →ₗ[ℝ] SmoothForm I M ℝ i}
    (hP : ∀ s, SmoothBundleForm.ofContMDiffSection (P s) =
      LP (SmoothBundleForm.ofContMDiffSection s))
    (hQ : ∀ t, SmoothBundleForm.ofContMDiffSection (Q t) =
      LQ (SmoothBundleForm.ofContMDiffSection t))
    (hPs : ∀ s, (P s).tsupport ⊆ s.tsupport) (hQs : ∀ t, (Q t).tsupport ⊆ t.tsupport)
    (h : ∀ (α : SmoothForm I M ℝ i) (β : SmoothForm I M ℝ j),
      α ∈ compactlySupportedForms I M i ∨ β ∈ compactlySupportedForms I M j →
        integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) j
            ((LP α).val x) (β.val x) • riemannianVolumeForm o x) =
          integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) i
            (α.val x) ((LQ β).val x) • riemannianVolumeForm o x)) :
    ((WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        (formMetric I M j)).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        (formMetric I M i)).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        (formMetric I M i)).toLinearMap ∘ₗ Q ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        (formMetric I M j)).symm.toLinearMap)
      (riemannianVolume I M) := by
  set eᵢ := WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞) (formMetric I M i)
  set eⱼ := WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞) (formMetric I M j)
  rw [LinearMap.isFormalAdjoint_iff]
  intro s t hst
  obtain ⟨a, rfl⟩ := eᵢ.surjective s
  obtain ⟨b, rfl⟩ := eⱼ.surjective t
  set α : SmoothForm I M ℝ i := SmoothBundleForm.ofContMDiffSection a
  set β : SmoothForm I M ℝ j := SmoothBundleForm.ofContMDiffSection b
  -- The pointwise inner products of the copies are the Gram inner products of the forms.
  have hL (x : M) : ⟪(eⱼ.toLinearMap ∘ₗ P ∘ₗ eᵢ.symm.toLinearMap) (eᵢ a) x, eⱼ b x⟫ =
      alternatingFormInner (TangentSpace I x) j ((LP α).val x) (β.val x) := by
    simp [eᵢ, eⱼ, α, β, ← hP]
  have hR (x : M) : ⟪eᵢ a x, (eᵢ.toLinearMap ∘ₗ Q ∘ₗ eⱼ.symm.toLinearMap) (eⱼ b) x⟫ =
      alternatingFormInner (TangentSpace I x) i (α.val x) ((LQ β).val x) := by
    simp [eᵢ, eⱼ, α, β, ← hQ]
  have hPc : IsCompact ((eⱼ.toLinearMap ∘ₗ P ∘ₗ eᵢ.symm.toLinearMap) (eᵢ a)).tsupport ∨
      IsCompact (eⱼ b).tsupport := by
    refine hst.imp (fun h ↦ h.of_isClosed_subset (ContMDiffSection.isClosed_tsupport _) ?_) id
    simpa [eᵢ, eⱼ] using hPs a
  have hQc : IsCompact (eᵢ a).tsupport ∨
      IsCompact ((eᵢ.toLinearMap ∘ₗ Q ∘ₗ eⱼ.symm.toLinearMap) (eⱼ b)).tsupport := by
    refine hst.imp id (fun h ↦ h.of_isClosed_subset (ContMDiffSection.isClosed_tsupport _) ?_)
    simpa [eᵢ, eⱼ] using hQs b
  have hαβ : α ∈ compactlySupportedForms I M i ∨ β ∈ compactlySupportedForms I M j := by
    rw [WithFiberMetric.tsupport_contMDiffSectionEquiv,
      WithFiberMetric.tsupport_contMDiffSectionEquiv, ContMDiffSection.tsupport_def,
      ContMDiffSection.tsupport_def] at hst
    simp only [α, β, mem_compactlySupportedForms, SmoothBundleForm.coe_ofContMDiffSection]
    -- `tsupport ⇑a` is by definition the closure of `{x | a x ≠ 0}`.
    exact hst
  calc _ = ∫ x, alternatingFormInner (TangentSpace I x) j ((LP α).val x) (β.val x)
          ∂riemannianVolume I M := integral_congr_ae (ae_of_all _ hL)
    _ = integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) j
          ((LP α).val x) (β.val x) • riemannianVolumeForm o x) :=
        (integralTopForm_smul_riemannianVolumeForm o
          (funext hL ▸ ContMDiffSection.continuous_inner _ _)
          (funext hL ▸ ContMDiffSection.hasCompactSupport_inner hPc)).symm
    _ = integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) i
          (α.val x) ((LQ β).val x) • riemannianVolumeForm o x) := h α β hαβ
    _ = ∫ x, alternatingFormInner (TangentSpace I x) i (α.val x) ((LQ β).val x)
          ∂riemannianVolume I M :=
        integralTopForm_smul_riemannianVolumeForm o
          (funext hR ▸ ContMDiffSection.continuous_inner _ _)
          (funext hR ▸ ContMDiffSection.hasCompactSupport_inner hQc)
    _ = _ := integral_congr_ae (ae_of_all _ fun x ↦ (hR x).symm)

/-! ### The exterior derivative and the codifferential -/

/-- **The codifferential is a formal adjoint of the exterior derivative**: on an oriented
Riemannian manifold without boundary, of dimension `m = k + 1 + l`,
`∫_M ⟨d α, β⟩ d(vol_g) = ∫_M ⟨α, d* β⟩ d(vol_g)` for smooth sections `α` of `Λᵏ T*M` and `β` of
`Λᵏ⁺¹ T*M`, one of them compactly supported. Here `d` and `d*` act on the copies of the form bundles
carrying the Gram inner product of forms, and `vol_g` is the Riemannian volume measure. -/
theorem isFormalAdjoint_mextDerivSection_codifferentialSection
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m) :
    ((WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        (formMetric I M (k + 1))).toLinearMap ∘ₗ mextDerivSection I M k ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        (formMetric I M k)).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        (formMetric I M k)).toLinearMap ∘ₗ codifferentialSection o hkl ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        (formMetric I M (k + 1))).symm.toLinearMap)
      (riemannianVolume I M) :=
  isFormalAdjoint_of_integralTopForm o (ofContMDiffSection_mextDerivSection (I := I) (M := M))
    (ofContMDiffSection_codifferentialSection o hkl) (tsupport_mextDerivSection_apply_subset)
    (tsupport_codifferentialSection_apply_subset o hkl)
    (SmoothForm.integralTopForm_inner_mextDeriv_eq_inner_codifferential o hkl)

/-- **The codifferential is a formal adjoint of the exterior derivative for the smooth Gram
metrics**: `TauCeti.isFormalAdjoint_mextDerivSection_codifferentialSection`, with the bundles of
forms carrying the smooth Riemannian metrics `TauCeti.alternatingFormRiemannianMetric` instead of
the continuous metrics `TauCeti.formMetric`. Both are the Gram inner product of forms. -/
theorem isFormalAdjoint_mextDerivSection_codifferentialSection_alternatingFormRiemannianMetric
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m) :
    ((WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        (alternatingFormRiemannianMetric E I (TangentSpace I : M → Type _) ∞
          (k + 1)).toContinuousRiemannianMetric).toLinearMap ∘ₗ mextDerivSection I M k ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        (alternatingFormRiemannianMetric E I (TangentSpace I : M → Type _) ∞
          k).toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        (alternatingFormRiemannianMetric E I (TangentSpace I : M → Type _) ∞
          k).toContinuousRiemannianMetric).toLinearMap ∘ₗ codifferentialSection o hkl ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        (alternatingFormRiemannianMetric E I (TangentSpace I : M → Type _) ∞
          (k + 1)).toContinuousRiemannianMetric).symm.toLinearMap)
      (riemannianVolume I M) := by
  have h := isFormalAdjoint_mextDerivSection_codifferentialSection o hkl
  rwa [formMetric_eq_toContinuousRiemannianMetric (n := ∞),
    formMetric_eq_toContinuousRiemannianMetric (n := ∞)] at h

/-- **The formal adjoint of the exterior derivative is the codifferential**: on an oriented
Riemannian manifold without boundary, of dimension `m = k + 1 + l`, the formal adjoint of
`d : Γ(Λᵏ T*M) → Γ(Λᵏ⁺¹ T*M)` for the Gram inner product of forms and the Riemannian volume is
`d*`. -/
theorem formalAdjoint_mextDerivSection (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) :
    ((WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        (formMetric I M (k + 1))).toLinearMap ∘ₗ mextDerivSection I M k ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        (formMetric I M k)).symm.toLinearMap).formalAdjoint (riemannianVolume I M) =
      (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        (formMetric I M k)).toLinearMap ∘ₗ codifferentialSection o hkl ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        (formMetric I M (k + 1))).symm.toLinearMap :=
  (isFormalAdjoint_mextDerivSection_codifferentialSection o hkl).formalAdjoint_eq

/-- **The formal adjoint of the codifferential is the exterior derivative**: on an oriented
Riemannian manifold without boundary, of dimension `m = k + 1 + l`, the formal adjoint of
`d* : Γ(Λᵏ⁺¹ T*M) → Γ(Λᵏ T*M)` for the Gram inner product of forms and the Riemannian volume is
`d`. -/
@[simp]
theorem formalAdjoint_codifferentialSection (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) :
    ((WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        (formMetric I M k)).toLinearMap ∘ₗ codifferentialSection o hkl ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        (formMetric I M (k + 1))).symm.toLinearMap).formalAdjoint (riemannianVolume I M) =
      (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        (formMetric I M (k + 1))).toLinearMap ∘ₗ mextDerivSection I M k ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        (formMetric I M k)).symm.toLinearMap :=
  (isFormalAdjoint_mextDerivSection_codifferentialSection o hkl).symm.formalAdjoint_eq

/-! ### The Hodge Laplacian -/

/-- **The Hodge Laplacian is formally self-adjoint**: on an oriented Riemannian manifold without
boundary, of dimension `m = k + l`, `∫_M ⟨Δ α, β⟩ d(vol_g) = ∫_M ⟨α, Δ β⟩ d(vol_g)` for smooth
sections `α` and `β` of `Λᵏ T*M`, one of them compactly supported, with the Gram inner product of
forms and the Riemannian volume measure. -/
theorem isFormalAdjoint_hodgeLaplacianSection (o : Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) :
    ((WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        (formMetric I M k)).toLinearMap ∘ₗ hodgeLaplacianSection o hkl ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        (formMetric I M k)).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        (formMetric I M k)).toLinearMap ∘ₗ hodgeLaplacianSection o hkl ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        (formMetric I M k)).symm.toLinearMap)
      (riemannianVolume I M) :=
  isFormalAdjoint_of_integralTopForm o (ofContMDiffSection_hodgeLaplacianSection o hkl)
    (ofContMDiffSection_hodgeLaplacianSection o hkl)
    (tsupport_hodgeLaplacianSection_apply_subset o hkl)
    (tsupport_hodgeLaplacianSection_apply_subset o hkl)
    (SmoothForm.integralTopForm_inner_hodgeLaplacian_eq_inner_hodgeLaplacian o hkl)

/-- **The Hodge Laplacian is formally self-adjoint for the smooth Gram metric**:
`TauCeti.isFormalAdjoint_hodgeLaplacianSection`, with the bundle of forms carrying the smooth
Riemannian metric `TauCeti.alternatingFormRiemannianMetric` instead of the continuous metric
`TauCeti.formMetric`. Both are the Gram inner product of forms. -/
theorem isFormalAdjoint_hodgeLaplacianSection_alternatingFormRiemannianMetric
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    ((WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        (alternatingFormRiemannianMetric E I (TangentSpace I : M → Type _) ∞
          k).toContinuousRiemannianMetric).toLinearMap ∘ₗ hodgeLaplacianSection o hkl ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        (alternatingFormRiemannianMetric E I (TangentSpace I : M → Type _) ∞
          k).toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        (alternatingFormRiemannianMetric E I (TangentSpace I : M → Type _) ∞
          k).toContinuousRiemannianMetric).toLinearMap ∘ₗ hodgeLaplacianSection o hkl ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        (alternatingFormRiemannianMetric E I (TangentSpace I : M → Type _) ∞
          k).toContinuousRiemannianMetric).symm.toLinearMap)
      (riemannianVolume I M) := by
  have h := isFormalAdjoint_hodgeLaplacianSection o hkl
  rwa [formMetric_eq_toContinuousRiemannianMetric (n := ∞)] at h

/-- **The formal adjoint of the Hodge Laplacian is the Hodge Laplacian**: on an oriented
Riemannian manifold without boundary, of dimension `m = k + l`, the formal adjoint of
`Δ : Γ(Λᵏ T*M) → Γ(Λᵏ T*M)` for the Gram inner product of forms and the Riemannian volume is `Δ`. -/
@[simp]
theorem formalAdjoint_hodgeLaplacianSection (o : Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) :
    ((WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        (formMetric I M k)).toLinearMap ∘ₗ hodgeLaplacianSection o hkl ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        (formMetric I M k)).symm.toLinearMap).formalAdjoint (riemannianVolume I M) =
      (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        (formMetric I M k)).toLinearMap ∘ₗ hodgeLaplacianSection o hkl ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        (formMetric I M k)).symm.toLinearMap :=
  (isFormalAdjoint_hodgeLaplacianSection o hkl).formalAdjoint_eq

/-- **The Hodge Laplacian is the Laplacian of the de Rham complex** strictly between degree `0` and
the top degree: on an oriented Riemannian manifold without boundary, of dimension
`m = k + 1 + (l + 1)`, the Hodge Laplacian on `Λᵏ⁺¹ T*M` is `d^† d + d d^†`, where `d^†` is the
formal adjoint of `d` for the Gram inner product of forms and the Riemannian volume. -/
theorem hodgeLaplacianSection_add_one_add_one_eq_formalAdjoint_comp_add_comp_formalAdjoint
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + (l + 1) = m) :
    (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        (formMetric I M (k + 1))).toLinearMap ∘ₗ hodgeLaplacianSection o hkl ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        (formMetric I M (k + 1))).symm.toLinearMap =
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
          (formMetric I M (k + 1 + 1))).toLinearMap ∘ₗ mextDerivSection I M (k + 1) ∘ₗ
        (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
          (formMetric I M (k + 1))).symm.toLinearMap).formalAdjoint (riemannianVolume I M) ∘ₗ
        ((WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
          (formMetric I M (k + 1 + 1))).toLinearMap ∘ₗ mextDerivSection I M (k + 1) ∘ₗ
        (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
          (formMetric I M (k + 1))).symm.toLinearMap) +
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
          (formMetric I M (k + 1))).toLinearMap ∘ₗ mextDerivSection I M k ∘ₗ
        (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
          (formMetric I M k)).symm.toLinearMap) ∘ₗ
        ((WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
          (formMetric I M (k + 1))).toLinearMap ∘ₗ mextDerivSection I M k ∘ₗ
        (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
          (formMetric I M k)).symm.toLinearMap).formalAdjoint (riemannianVolume I M) := by
  have hkl' : k + 1 + 1 + l = m := by omega
  rw [formalAdjoint_mextDerivSection o hkl', formalAdjoint_mextDerivSection o hkl,
    hodgeLaplacianSection_add_one_add_one_eq_comp_add_comp o hkl hkl']
  ext s : 1
  simp

/-- **The Hodge Laplacian is the Laplacian of the de Rham complex** in degree `0`: on an oriented
Riemannian manifold without boundary, of positive dimension `m = l + 1`, the Hodge Laplacian on
functions is `d^† d`, where `d^†` is the formal adjoint of `d` for the Gram inner product of forms
and the Riemannian volume. -/
theorem hodgeLaplacianSection_zero_add_one_eq_formalAdjoint_comp
    (o : Manifold.Orientation I M (Fin m)) (hkl : 0 + (l + 1) = m) :
    (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        (formMetric I M 0)).toLinearMap ∘ₗ hodgeLaplacianSection o hkl ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        (formMetric I M 0)).symm.toLinearMap =
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
          (formMetric I M (0 + 1))).toLinearMap ∘ₗ mextDerivSection I M 0 ∘ₗ
        (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
          (formMetric I M 0)).symm.toLinearMap).formalAdjoint (riemannianVolume I M) ∘ₗ
        ((WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
          (formMetric I M (0 + 1))).toLinearMap ∘ₗ mextDerivSection I M 0 ∘ₗ
        (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
          (formMetric I M 0)).symm.toLinearMap) := by
  have hkl' : 0 + 1 + l = m := by omega
  rw [formalAdjoint_mextDerivSection o hkl', hodgeLaplacianSection_zero_add_one_eq_comp o hkl hkl']
  ext s : 1
  simp

/-- **The Hodge Laplacian is the Laplacian of the de Rham complex** in the top degree: on an
oriented Riemannian manifold without boundary, of dimension `m = k + 1`, the Hodge Laplacian on
`Λᵏ⁺¹ T*M` is `d d^†`, where `d^†` is the formal adjoint of `d` for the Gram inner product of forms
and the Riemannian volume. -/
theorem hodgeLaplacianSection_add_one_zero_eq_comp_formalAdjoint
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + 0 = m) :
    (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        (formMetric I M (k + 1))).toLinearMap ∘ₗ hodgeLaplacianSection o hkl ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        (formMetric I M (k + 1))).symm.toLinearMap =
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
          (formMetric I M (k + 1))).toLinearMap ∘ₗ mextDerivSection I M k ∘ₗ
        (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
          (formMetric I M k)).symm.toLinearMap) ∘ₗ
        ((WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
          (formMetric I M (k + 1))).toLinearMap ∘ₗ mextDerivSection I M k ∘ₗ
        (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
          (formMetric I M k)).symm.toLinearMap).formalAdjoint (riemannianVolume I M) := by
  rw [formalAdjoint_mextDerivSection o hkl, hodgeLaplacianSection_add_one_zero_eq_comp o hkl]
  ext s : 1
  simp

end TauCeti
