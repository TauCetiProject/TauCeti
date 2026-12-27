/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.OneForm.Basic

/-!
# The metric dual of smooth one-forms, on sections

Let `M` be a manifold with a smooth Riemannian metric. The metric dual `θ ↦ θ♯` of one-forms
(`TauCeti.RoughForm.metricDual`), with `⟪θ♯, v⟫ = θ(v)`, sends smooth sections of `Λ¹ T*M` to smooth
vector fields. This file bundles it as a map linear over the smooth functions
(`TauCeti.metricDualSection`), the form in which it enters differential operators on one-forms such
as `θ ↦ div θ♯`.

## Main definitions

* `TauCeti.metricDualSection`: the metric dual on smooth sections.
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I M) in
/-- **The metric dual on smooth sections**, `θ ↦ θ♯`, from the smooth sections of `Λ¹ T*M` to the
smooth vector fields, linear over the smooth functions. -/
def metricDualSection :
    Cₛ^∞⟮I; E [⋀^Fin 1]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯
      →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ where
  toFun θ := ⟨RoughForm.metricDual fun x ↦ θ x, by
    simpa using SmoothForm.contMDiff_metricDual
      (SmoothBundleForm.ofContMDiffSection θ : SmoothForm I M ℝ 1)⟩
  map_add' θ θ' := ContMDiffSection.ext fun x ↦
    congrFun (RoughForm.metricDual_add (fun x ↦ θ x) fun x ↦ θ' x) x
  map_smul' f θ := ContMDiffSection.ext fun x ↦ by
    -- At `x` the function `f` acts through the constant `f x`.
    have h := congrFun (RoughForm.metricDual_smul (f x) fun x ↦ θ x) x
    simp only [RoughForm.metricDual_def, Pi.smul_apply] at h
    simpa only [ContMDiffSection.coeFn_mk, ContMDiffSection.smul_apply, RingHom.id_apply,
      RoughForm.metricDual_def] using h

@[simp]
theorem metricDualSection_apply
    (θ : Cₛ^∞⟮I; E [⋀^Fin 1]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯)
    (x : M) : metricDualSection I M θ x = RoughForm.metricDual (fun x ↦ θ x) x :=
  (rfl)

end TauCeti
