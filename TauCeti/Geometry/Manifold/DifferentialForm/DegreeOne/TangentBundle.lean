/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne

/-!
# Smooth one-forms as functions on the tangent bundle

A smooth one-form `φ` on a manifold `M`, with values in a normed space `F`, evaluates tangent
vectors. This file shows that the resulting function `v ↦ φ (v)` on the total space of the tangent
bundle is smooth (`TauCeti.SmoothForm.contMDiff_apply_tangentBundle`).
-/

public section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti.SmoothForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **A smooth one-form is a smooth function on the tangent bundle**: `v ↦ φ (v)` is smooth on the
total space of the tangent bundle. -/
theorem contMDiff_apply_tangentBundle (φ : SmoothForm I M F 1) :
    ContMDiff I.tangent 𝓘(ℝ, F) ∞ (fun v : TangentBundle I M ↦ φ.val v.proj ![v.snd]) := by
  intro v₀
  have hφ : ContMDiffAt I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] F)) ∞
      (fun v : TangentBundle I M ↦ TotalSpace.mk' (E →L[ℝ] F)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] Trivial M F x) v.proj
        (degreeOneEquiv φ v.proj)) v₀ :=
    ((degreeOneEquiv φ).contMDiff v₀.proj).comp v₀ (contMDiffAt_proj (TangentSpace I))
  have h := ContMDiffAt.clm_bundle_apply (E₂ := Trivial M F) hφ
    (v := fun v : TangentBundle I M ↦ v.snd) contMDiffAt_id
  rw [contMDiffAt_totalSpace_iff] at h
  simpa using h.2

end TauCeti.SmoothForm
