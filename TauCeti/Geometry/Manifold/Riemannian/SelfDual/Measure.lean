/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.SelfDual.Energy
public import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Measure
import TauCeti.Geometry.Manifold.Riemannian.FormMetric

/-!
# Self-dual energies against the Riemannian measure

On an oriented Riemannian manifold of dimension `k + k`,
`TauCeti.Geometry.Manifold.Riemannian.SelfDual.Energy` states its energy identities for integrals
of top forms `∫_M f vol`. This file restates the Chern–Weil identity
`∫ |α|² = 2 ∫ |α⁺|² - ∫_M α ∧ α`, its consequences for exact forms, and the cohomological formula
for the pairing with a closed self-dual form against the Riemannian volume measure, through
`TauCeti.integralTopForm_smul_riemannianVolumeForm`.

## Main results

* `TauCeti.SmoothForm.integral_inner_self_eq_two_mul_sub`: **Chern–Weil against the Riemannian
  measure**, `∫ |α|² = 2 ∫ |α⁺|² - ∫_M α ∧ α` for a compactly supported smooth `k`-form `α`. For
  the curvature of a connection on a line bundle over a closed four-manifold, `∫_M α ∧ α` is a
  characteristic number, so the self-dual energy controls the whole energy.
* `TauCeti.SmoothForm.integral_inner_selfDualPart_eq_inner_antiSelfDualPart`,
  `TauCeti.SmoothForm.integral_inner_self_eq_two_mul_selfDualPart_of_mem_exactForms`: on a
  boundaryless manifold, a compactly supported exact form `β` has `∫ |β⁺|² = ∫ |β⁻|²`, hence
  `∫ |β|² = 2 ∫ |β⁺|²`.
* `TauCeti.SmoothForm.integral_inner_eq_poincarePairing`: on a boundaryless manifold,
  `∫ ⟨φ, γ⟩` is the Poincaré pairing of `[φ]` and `[γ]` for a closed form `φ` and a compactly
  supported closed self-dual form `γ`.
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped Manifold ContDiff

namespace TauCeti.SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] {k : ℕ}

/-- The Riemannian volume measure needs only a continuous metric. -/
local instance : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := 1) (F := E) (V := fun x : M ↦ TangentSpace I x)

/-- **Chern–Weil against the Riemannian measure.** On an oriented Riemannian manifold of dimension
`k + k`, a compactly supported smooth `k`-form `α` has
`∫ |α|² = 2 ∫ |α⁺|² - ∫_M α ∧ α`, with the energies integrated against the Riemannian volume
measure. This combines
`TauCeti.SmoothForm.integralTopForm_inner_self_smul_riemannianVolumeForm_eq_add` and
`TauCeti.SmoothForm.integralTopForm_wedge_self`. -/
theorem integral_inner_self_eq_two_mul_sub (o : Manifold.Orientation I M (Fin (k + k)))
    {α : SmoothForm I M ℝ k} (hα : α ∈ compactlySupportedForms I M k) :
    ∫ x, alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x) ∂riemannianVolume I M =
      2 * ∫ x, alternatingFormInner (TangentSpace I x) k ((selfDualPart o α).val x)
        ((selfDualPart o α).val x) ∂riemannianVolume I M -
      integralTopForm o (RoughForm.wedge α.val α.val) := by
  have h₁ := integralTopForm_inner_self_smul_riemannianVolumeForm_eq_add o hα
  have h₂ := integralTopForm_wedge_self o hα
  rw [integralTopForm_inner_self_smul_riemannianVolumeForm o
      (selfDualPart_mem_compactlySupportedForms o hα),
    integralTopForm_inner_self_smul_riemannianVolumeForm o
      (antiSelfDualPart_mem_compactlySupportedForms o hα)] at h₁ h₂
  rw [integralTopForm_inner_self_smul_riemannianVolumeForm o hα] at h₁
  linarith

/-! ### Exact forms on a boundaryless manifold -/

section Exact

variable [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

/-- **The self-dual and anti-self-dual parts of an exact form have equal energy against the
Riemannian measure**: on an oriented boundaryless Riemannian manifold of dimension `k + k`, a
compactly supported exact `k`-form `β` satisfies `∫ |β⁺|² = ∫ |β⁻|²`. This is
`TauCeti.SmoothForm.integralTopForm_inner_selfDualPart_eq_inner_antiSelfDualPart` against the
Riemannian volume measure. -/
theorem integral_inner_selfDualPart_eq_inner_antiSelfDualPart
    (o : Manifold.Orientation I M (Fin (k + k))) {β : SmoothForm I M ℝ k}
    (hβ : β ∈ exactForms I M k) (hc : β ∈ compactlySupportedForms I M k) :
    ∫ x, alternatingFormInner (TangentSpace I x) k ((selfDualPart o β).val x)
        ((selfDualPart o β).val x) ∂riemannianVolume I M =
      ∫ x, alternatingFormInner (TangentSpace I x) k ((antiSelfDualPart o β).val x)
        ((antiSelfDualPart o β).val x) ∂riemannianVolume I M := by
  have h := integralTopForm_inner_selfDualPart_eq_inner_antiSelfDualPart o hβ hc
  rwa [integralTopForm_inner_self_smul_riemannianVolumeForm o
      (selfDualPart_mem_compactlySupportedForms o hc),
    integralTopForm_inner_self_smul_riemannianVolumeForm o
      (antiSelfDualPart_mem_compactlySupportedForms o hc)] at h

/-- **The energy of an exact form is twice its self-dual energy**: on an oriented boundaryless
Riemannian manifold of dimension `k + k`, a compactly supported exact `k`-form `β` satisfies
`∫ |β|² = 2 ∫ |β⁺|²` against the Riemannian volume measure, since `∫_M β ∧ β = 0`. -/
theorem integral_inner_self_eq_two_mul_selfDualPart_of_mem_exactForms
    (o : Manifold.Orientation I M (Fin (k + k))) {β : SmoothForm I M ℝ k}
    (hβ : β ∈ exactForms I M k) (hc : β ∈ compactlySupportedForms I M k) :
    ∫ x, alternatingFormInner (TangentSpace I x) k (β.val x) (β.val x) ∂riemannianVolume I M =
      2 * ∫ x, alternatingFormInner (TangentSpace I x) k ((selfDualPart o β).val x)
        ((selfDualPart o β).val x) ∂riemannianVolume I M := by
  rw [integral_inner_self_eq_two_mul_sub o hc, integralTopForm_wedge_self o hc,
    integralTopForm_inner_selfDualPart_eq_inner_antiSelfDualPart o hβ hc, sub_self, sub_zero]

/-- **Pairings with a closed self-dual form are cohomological, against the Riemannian measure**: on
an oriented boundaryless Riemannian manifold of dimension `k + k`, for a closed `k`-form `φ` and a
compactly supported closed self-dual `k`-form `γ`, the integral `∫ ⟨φ, γ⟩` against the Riemannian
volume measure is the Poincaré pairing of the de Rham classes `[φ]` and `[γ]`. This is
`TauCeti.SmoothForm.integralTopForm_inner_smul_riemannianVolumeForm_eq_poincarePairing` against the
Riemannian volume measure. -/
theorem integral_inner_eq_poincarePairing (o : Manifold.Orientation I M (Fin (k + k)))
    {φ γ : SmoothForm I M ℝ k} (hφ : φ ∈ closedForms I M k)
    (hγ : γ ∈ compactlySupportedClosedForms I M k) (hγ' : γ ∈ selfDualForms o) :
    ∫ x, alternatingFormInner (TangentSpace I x) k (φ.val x) (γ.val x) ∂riemannianVolume I M =
      poincarePairing I M o (deRhamCohomology.mk I k ⟨φ, hφ⟩)
        (compactlySupportedDeRhamCohomology.mk I k ⟨γ, hγ⟩) := by
  -- `contMDiff_alternatingFormInner` needs `C^(∞ + 1)` charts.
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hc := (mem_compactlySupportedForms I).1
    (compactlySupportedClosedForms_le_compactlySupportedForms I k hγ)
  rw [← integralTopForm_inner_smul_riemannianVolumeForm_eq_poincarePairing o hφ hγ hγ',
    integralTopForm_smul_riemannianVolumeForm o
      (φ.isSmoothForm.contMDiff_alternatingFormInner γ.isSmoothForm).continuous
      (by simpa only [formMetric_inner] using
        (formMetric I M k).hasCompactSupport_inner (ξ := φ.val) (.inr hc))]

end Exact

end TauCeti.SmoothForm
