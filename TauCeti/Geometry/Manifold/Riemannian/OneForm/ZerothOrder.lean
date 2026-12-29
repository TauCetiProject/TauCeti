/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Geometry.Manifold.Riemannian.OneForm.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.ZerothOrder

/-!
# Operators of order zero on one-forms are bounded

Let `M` be a compact Riemannian manifold and `L` a real-linear operator from smooth real one-forms
to sections of a family of normed spaces. If `L` commutes with multiplication by smooth functions,
then `L a` at `x` depends only on `a` at `x`, and `|L a (x)| ≤ C |a(x)|` with a constant `C`
independent of `a` and `x`, as soon as every single `L a` is bounded
(`TauCeti.SmoothForm.exists_forall_norm_apply_le_of_map_funSMulₗ`).

This is the case of the tangent bundle in
`ContMDiffSection.exists_forall_norm_apply_le_of_map_smul`, read through the metric identification
`X ↦ X♭` of vector fields with one-forms (`TauCeti.SmoothForm.metricFlat`).
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti.SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **An operator of order zero on one-forms of a compact manifold is bounded.** Let `L` be a
real-linear operator from the smooth real one-forms on a compact Riemannian manifold to sections of
a family of normed spaces that commutes with multiplication by smooth functions. If every `L a` is
a bounded section, then `‖L a (x)‖ ≤ C ‖a♯ (x)‖` for a constant `C` independent of `a` and `x`,
where `a♯` is the metric dual of `a`. -/
theorem exists_forall_norm_apply_le_of_map_funSMulₗ [T2Space M] [CompactSpace M] {G : M → Type*}
    [∀ x, SeminormedAddCommGroup (G x)] [∀ x, NormedSpace ℝ (G x)]
    (L : SmoothForm I M ℝ 1 →ₗ[ℝ] ∀ x, G x)
    (hL : ∀ (f : C^∞⟮I, M; ℝ⟯) (a : SmoothForm I M ℝ 1) x, L (funSMulₗ f a) x = f x • L a x)
    (hbdd : ∀ a, ∃ C, ∀ x, ‖L a x‖ ≤ C) :
    ∃ C, ∀ (a : SmoothForm I M ℝ 1) x, ‖L a x‖ ≤ C * ‖RoughForm.metricDual a.val x‖ := by
  -- Fixing the bundle first lets the instances on the tangent spaces be found before unifying `L`.
  have key := ContMDiffSection.exists_forall_norm_apply_le_of_map_smul (I := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x) (G := G)
  obtain ⟨C, hC⟩ := key (L ∘ₗ metricFlat)
    (fun f X x ↦ (congrArg (L · x) (metricFlat_smul_function f X)).trans (hL f _ x))
    fun X ↦ hbdd (metricFlat X)
  refine ⟨C, fun a x ↦ ?_⟩
  have h := hC ⟨RoughForm.metricDual a.val, a.contMDiff_metricDual⟩ x
  rwa [LinearMap.comp_apply, metricFlat_metricDual] at h

end TauCeti.SmoothForm
