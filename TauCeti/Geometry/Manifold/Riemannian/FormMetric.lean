/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.AlternatingForm
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import TauCeti.Analysis.InnerProductSpace.Comass
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Wedge
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# Regularity of the pointwise metric on differential forms

The Gram pairing of real differential forms has the regularity of the forms and the
Riemannian metric. This is a scalar function on the manifold, without an orientation
hypothesis. In particular, smooth forms have smooth pointwise squared lengths, as needed
for their geometric integral pairing.

The pairing is `TauCeti.alternatingFormInner` on the existing alternating tangent fibres.
On a manifold with a continuous Riemannian metric it is a continuous fibre metric on the bundle
of forms, `TauCeti.formMetric`; this is data, not an instance, so no new norm is installed on
those fibres.

## Main definitions

* `TauCeti.formMetric I M k`: the Gram inner product of `k`-forms as a continuous fibre metric.

## Main results

* `TauCeti.IsSmoothForm.contMDiff_alternatingFormInner`,
  `TauCeti.IsSmoothForm.continuous_alternatingFormInner`: the Gram pairing of `C^n` forms is `C^n`,
  and that of continuous forms is continuous for a continuous metric.
* `TauCeti.formMetric_eq_toContinuousRiemannianMetric`: for a `C^n` metric, `TauCeti.formMetric`
  is the `C^n` Riemannian metric `TauCeti.alternatingFormRiemannianMetric` on the bundle of forms.
* `TauCeti.IsSmoothForm.exists_bound_norm_of_isCompact`: for a continuous metric, the comass of a
  continuous form is bounded on compact sets.
* `TauCeti.RoughForm.norm_wedge_apply_le`: pointwise, the comass of `φ ∧ ψ` for a one-form `φ` is
  at most the product of the comasses.
-/

public section

open Bundle
open scoped Manifold ContDiff NNReal

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {k : ℕ}

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] in
/-- Pointwise, the comass of the wedge of a one-form `φ` with a real form `ψ` is at most the
product of their comasses. -/
theorem RoughForm.norm_wedge_apply_le (φ : RoughForm I M ℝ 1) (ψ : RoughForm I M ℝ k) (x : M) :
    ‖φ.wedge ψ x‖ ≤ ‖φ x‖ * ‖ψ x‖ := by
  rw [RoughForm.wedge_def, RoughForm.wedgeWith_apply', ← ContinuousAlternatingMap.wedge_def]
  exact ContinuousAlternatingMap.norm_wedge_le_norm_mul_norm _ _

section Continuous

variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

variable (I M k) in
/-- The Gram inner product `TauCeti.alternatingFormInner` of real `k`-forms on a manifold with a
continuous Riemannian metric, as a continuous fibre metric on the bundle of `k`-forms. -/
noncomputable def formMetric : ContinuousRiemannianMetric (E [⋀^Fin k]→L[ℝ] ℝ)
    (fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :=
  haveI : IsManifold I (0 + 1) M := by simpa using (inferInstance : IsManifold I 1 M)
  letI : ContMDiffVectorBundle 0 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  letI : IsContMDiffRiemannianBundle I 0 E (TangentSpace I : M → Type _) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
  (alternatingFormRiemannianMetric E I (TangentSpace I : M → Type _) 0
    k).toContinuousRiemannianMetric

/-- The metric `TauCeti.formMetric` is the Gram inner product of forms. -/
@[simp]
theorem formMetric_inner (x : M) (v w : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    (formMetric I M k).inner x v w = alternatingFormInner (TangentSpace I x) k v w := by
  have : IsManifold I (0 + 1) M := by simpa using (inferInstance : IsManifold I 1 M)
  have : ContMDiffVectorBundle 0 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have : IsContMDiffRiemannianBundle I 0 E (TangentSpace I : M → Type _) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
  exact alternatingFormRiemannianMetric_inner (I := I) (V := (TangentSpace I : M → Type _)) x v w

end Continuous

variable {n : ℕ∞ω} [IsManifold I (n + 1) M]
  [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)]

/-- The Gram pairing of `C^n` real forms on a manifold with a `C^n` Riemannian metric
is `C^n`, without requiring orientability. -/
theorem IsSmoothForm.contMDiff_alternatingFormInner {α β : RoughForm I M ℝ k}
    (hα : IsSmoothForm I n α) (hβ : IsSmoothForm I n β) :
    ContMDiff I 𝓘(ℝ) n
      (fun x ↦ alternatingFormInner (TangentSpace I x) k (α x) (β x)) := by
  let : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  exact hα.contMDiff.alternatingFormInner_bundle hβ.contMDiff

/-- For a `C^n` Riemannian metric, the continuous fibre metric `TauCeti.formMetric` on `k`-forms is
the underlying continuous metric of the `C^n` Riemannian metric
`TauCeti.alternatingFormRiemannianMetric` of the bundle of `k`-forms: both are the Gram inner
product. -/
theorem formMetric_eq_toContinuousRiemannianMetric
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] :
    letI : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
      TangentBundle.contMDiffVectorBundle
    formMetric I M k = (alternatingFormRiemannianMetric E I (TangentSpace I : M → Type _) n
      k).toContinuousRiemannianMetric := by
  let : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  -- A continuous Riemannian metric is determined by its inner product.
  suffices h : ∀ g g' : ContinuousRiemannianMetric (E [⋀^Fin k]→L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ), g.inner = g'.inner → g = g' from
    h _ _ <| funext fun x ↦ ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ by
      rw [formMetric_inner]
      exact (alternatingFormRiemannianMetric_inner (I := I) (n := n)
        (V := (TangentSpace I : M → Type _)) x v w).symm
  rintro ⟨⟩ ⟨⟩ rfl
  rfl

/-- The Gram pairing of continuous real forms on a manifold with a continuous Riemannian metric is
continuous, without requiring orientability. -/
theorem IsSmoothForm.continuous_alternatingFormInner
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {α β : RoughForm I M ℝ k}
    (hα : IsSmoothForm I 0 α) (hβ : IsSmoothForm I 0 β) :
    Continuous fun x ↦ alternatingFormInner (TangentSpace I x) k (α x) (β x) := by
  have : IsManifold I ((0 : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I 1 M)
  have : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
  exact (hα.contMDiff_alternatingFormInner hβ).continuous

/-- The comass of a continuous real form is bounded on each compact set when the Riemannian
metric is continuous. -/
theorem IsSmoothForm.exists_bound_norm_of_isCompact
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {α : RoughForm I M ℝ k}
    (hα : IsSmoothForm I 0 α) {K : Set M} (hK : IsCompact K) :
    ∃ C : ℝ≥0, ∀ x ∈ K, ‖α x‖ ≤ C := by
  have hcont := (hα.continuous_alternatingFormInner hα).sqrt
  obtain ⟨C, hC⟩ := hK.bddAbove_image hcont.continuousOn
  exact ⟨C.toNNReal, fun x hx ↦ (α x).norm_le_sqrt_alternatingFormInner_self.trans <|
    (hC (Set.mem_image_of_mem _ hx)).trans (Real.le_coe_toNNReal C)⟩

end TauCeti
