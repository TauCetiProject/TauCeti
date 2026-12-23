/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.DdbarForm.Basic
public import TauCeti.Geometry.Manifold.DeRham.Wedge
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
import TauCeti.Analysis.Normed.Module.Alternating.Wedge.ContinuousLinearMap
import TauCeti.Geometry.Manifold.Complex.DdbarForm.Continuity
import TauCeti.Geometry.Manifold.Complex.DdbarForm.DC
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Smoothing
import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Family
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz

/-!
# Kähler invariance of mixed volumes

Let `X` be a compact oriented complex manifold, `χ` a closed smooth real two-form, `Θ` a closed
smooth real form and `φ` a real `C²` function. This file proves

`∫ (χ + i∂∂bar φ)^k ∧ Θ = ∫ χ^k ∧ Θ`

(`TauCeti.integralTopForm_wedgePow_add_ddbarForm_wedge`). For `Θ = ω^(n-k)`, with `ω` a Kähler
metric, the mixed volumes `∫ χ_φ^k ∧ ω^(n-k)` of `χ_φ = χ + i∂∂bar φ` do not depend on `φ`.

For smooth `φ` the form `i∂∂bar φ` is exact (`TauCeti.exists_mem_exactForms_val_eq_ddbarForm`), so
`(χ + i∂∂bar φ)^k ∧ Θ - χ^k ∧ Θ` is exact and its integral vanishes by Stokes's theorem. For `φ`
only `C²`, the form `i∂∂bar φ` is only continuous. Smooth functions are dense in the `C²` functions
for the weak Whitney topology, and the left side is continuous in `φ` for this topology, because the
coordinate expressions of `i∂∂bar φ` depend jointly continuously on `φ` and the point
(`TauCeti.continuousOn_inChartAt_ddbarForm`).

## Main results

* `TauCeti.integralTopForm_wedgePow_add_ddbarForm_wedge`: invariance of `∫ χ_φ^k ∧ Θ`.
* `TauCeti.integralTopForm_wedgePow_add_ddbarForm`: invariance of `∫ χ_φ^k`.

## References

* B. Guo, D. H. Phong, and F. Tong, *On L∞ estimates for complex Monge–Ampère equations*,
  Ann. of Math. 198 (2023), [arXiv:2106.02224v1](https://arxiv.org/abs/2106.02224v1).
-/

public section

noncomputable section

open Complex Filter Set Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold TauCeti.ManifoldWeakWhitney

namespace TauCeti

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [FiniteDimensional ℂ E] [T2Space X] [CompactSpace X]

/-- The invariance of `∫ χ_φ^k ∧ Θ` for smooth `φ`, where `χ_φ - χ` is exact. -/
private theorem integralTopForm_wedgePow_add_ddbarForm_wedge_of_smooth {k m : ℕ}
    (o : Manifold.Orientation 𝓘(ℝ, E) X (Fin (2 * k + m))) {χ : SmoothForm 𝓘(ℝ, E) X ℝ 2}
    (hχ : χ ∈ closedForms 𝓘(ℝ, E) X 2) {Θ : SmoothForm 𝓘(ℝ, E) X ℝ m}
    (hΘ : Θ ∈ closedForms 𝓘(ℝ, E) X m) {φ : X → ℝ} (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ) :
    integralTopForm o (RoughForm.wedge (fun x ↦ ((χ.val + ddbarForm E φ) x).wedgePow k) Θ.val) =
      integralTopForm o (SmoothForm.wedge (χ.wedgePow k) Θ).val := by
  obtain ⟨α, hα, hαφ⟩ := exists_mem_exactForms_val_eq_ddbarForm hφ
  have hpow : (fun x ↦ ((χ.val + ddbarForm E φ) x).wedgePow k) = ((χ + α).wedgePow k).val := by
    funext x
    rw [SmoothForm.wedgePow_apply, ← hαφ, SmoothForm.add_toRoughForm]
  have hex : (χ + α).wedgePow k - χ.wedgePow k ∈ exactForms 𝓘(ℝ, E) X (2 * k) :=
    SmoothForm.wedgePow_sub_wedgePow_mem_exactForms
      (add_mem hχ (exactForms_le_closedForms _ 2 hα)) (by simpa using hα) k
  have h₀ := integralTopForm_eq_zero_of_mem_exactForms o
    (SmoothForm.wedge_mem_exactForms_of_left_mem hex hΘ)
  rw [map_sub, LinearMap.sub_apply, ← SmoothForm.integralTopFormₗ_apply, map_sub,
    SmoothForm.integralTopFormₗ_apply, SmoothForm.integralTopFormₗ_apply, sub_eq_zero] at h₀
  rw [hpow, ← h₀, SmoothForm.coe_wedge]

/-- **Kähler invariance of mixed volumes.** On a compact oriented complex manifold, a closed real
two-form `χ`, a closed real form `Θ` and a real `C²` function `φ` satisfy
`∫ (χ + i∂∂bar φ)^k ∧ Θ = ∫ χ^k ∧ Θ`. -/
theorem integralTopForm_wedgePow_add_ddbarForm_wedge {k m : ℕ}
    (o : Manifold.Orientation 𝓘(ℝ, E) X (Fin (2 * k + m))) {χ : SmoothForm 𝓘(ℝ, E) X ℝ 2}
    (hχ : χ ∈ closedForms 𝓘(ℝ, E) X 2) {Θ : SmoothForm 𝓘(ℝ, E) X ℝ m}
    (hΘ : Θ ∈ closedForms 𝓘(ℝ, E) X m) {φ : X → ℝ} (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 φ) :
    integralTopForm o (RoughForm.wedge (fun x ↦ ((χ.val + ddbarForm E φ) x).wedgePow k) Θ.val) =
      integralTopForm o (SmoothForm.wedge (χ.wedgePow k) Θ).val := by
  have hcont : Continuous fun u : C^2⟮𝓘(ℝ, E), X; 𝓘(ℝ), ℝ⟯ ↦ integralTopForm o
      (RoughForm.wedge (fun x ↦ ((χ.val + ddbarForm E u) x).wedgePow k) Θ.val) := by
    refine continuous_integralTopForm_of_continuousOn_inChartAt o isCompact_univ
      (fun _ ↦ subset_univ _) fun x₀ ↦ ?_
    simp only [RoughForm.wedge_def, RoughForm.inChartAt_wedgeWith, RoughForm.inChartAt_wedgePow,
      RoughForm.inChartAt_add, ← ContinuousAlternatingMap.pairedWedgeCLM_apply]
    have hfix {l : ℕ} (β : SmoothForm 𝓘(ℝ, E) X ℝ l) :
        ContinuousOn (fun q : C^2⟮𝓘(ℝ, E), X; 𝓘(ℝ), ℝ⟯ × E ↦ RoughForm.inChartAt β.val x₀ q.2)
          (univ ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target) :=
      (β.isSmoothForm.continuousOn_inChartAt x₀).comp continuousOn_snd fun _ hq ↦ hq.2
    exact (ContinuousAlternatingMap.pairedWedgeCLM
      (ContinuousLinearMap.mul ℝ ℝ)).continuous₂.comp_continuousOn
        (((ContinuousAlternatingMap.continuous_wedgePow k).comp_continuousOn
          ((hfix χ).add (continuousOn_inChartAt_ddbarForm x₀))).prodMk (hfix Θ))
  have hsub : {u : C^2⟮𝓘(ℝ, E), X; 𝓘(ℝ), ℝ⟯ | ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ u} ⊆
      {u | integralTopForm o
        (RoughForm.wedge (fun x ↦ ((χ.val + ddbarForm E u) x).wedgePow k) Θ.val) =
          integralTopForm o (SmoothForm.wedge (χ.wedgePow k) Θ).val} := fun u hu ↦
    integralTopForm_wedgePow_add_ddbarForm_wedge_of_smooth o hχ hΘ hu
  exact (isClosed_eq hcont continuous_const).closure_subset_iff.2 hsub
    (ContMDiffMap.dense_setOf_contMDiff (N := 2) ⟨φ, hφ⟩)

/-- **Kähler invariance of the volume.** On a compact oriented complex manifold, for a closed real
two-form `χ` and a real `C²` function `φ`, `∫ (χ + i∂∂bar φ)^k = ∫ χ^k`. -/
theorem integralTopForm_wedgePow_add_ddbarForm {k : ℕ}
    (o : Manifold.Orientation 𝓘(ℝ, E) X (Fin (2 * k))) {χ : SmoothForm 𝓘(ℝ, E) X ℝ 2}
    (hχ : χ ∈ closedForms 𝓘(ℝ, E) X 2) {φ : X → ℝ} (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 φ) :
    integralTopForm o (fun x ↦ ((χ.val + ddbarForm E φ) x).wedgePow k) =
      integralTopForm o (χ.wedgePow k).val := by
  -- The case `Θ = 1` of the general statement.
  have h := integralTopForm_wedgePow_add_ddbarForm_wedge (k := k) (m := 0) o hχ
    (SmoothForm.wedgePow_mem_closedForms hχ 0) hφ
  have h₁ (ψ : RoughForm 𝓘(ℝ, E) X ℝ (2 * k)) :
      ψ.wedge (RoughForm.ofFunction 𝓘(ℝ, E) fun _ ↦ (1 : ℝ)) = ψ := by
    rw [RoughForm.wedge_ofFunction]
    exact funext fun x ↦ one_smul ℝ (ψ x)
  rw [SmoothForm.coe_wedge, SmoothForm.wedgePow_zero] at h
  exact ((congrArg (integralTopForm o) (h₁ _)).symm.trans h).trans
    (congrArg (integralTopForm o) (h₁ _))

end TauCeti
