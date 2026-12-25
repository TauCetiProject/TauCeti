/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.ContractibleAction.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Cylinder

/-!
# The action of a reversed loop

Let `φ` be a continuous weakly exact two-form (`TauCeti.IsWeaklyExact`). Running a loop `γ` in the
opposite direction reflects its caps, so it changes the sign of the cap area:
`capArea φ (t ↦ γ(-t)) = -capArea φ γ`. For a one-periodic Hamiltonian `H` and a one-periodic loop
`γ`, the action of the reversed loop for the reversed Hamiltonian `(t, x) ↦ -H(-t, x)` is therefore
minus the action of `γ`. This is the change of sign between the output end of a pair of pants
and its input ends, once every end is read as a positive half-cylinder.

## Main results

* `TauCeti.IsCap.comp_prodMap_id_one_sub`: the reflection of a cap is a cap of the reversed loop.
* `TauCeti.IsWeaklyExact.capArea_comp_neg`: the cap area of a reversed loop.
* `TauCeti.IsWeaklyExact.contractibleLoopAction_comp_neg`: the action of a reversed loop.
-/

public section

open Function
open scoped Manifold

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {γ : ℝ → M}

/-- The reflection `(s, t) ↦ u (s, 1 - t)` of a cap of `γ` is a cap of the reversed loop
`t ↦ γ (-t)`. -/
theorem IsCap.comp_prodMap_id_one_sub {u : ℝ × ℝ → M} (hu : IsCap I u γ) :
    IsCap I (u ∘ Prod.map id fun t ↦ 1 - t) fun t ↦ γ (-t) := by
  obtain ⟨x, hx⟩ := isCap_iff.1 hu
  have hγ : (fun t ↦ γ (1 - t)) = fun t ↦ γ (-t) := funext fun t ↦ by
    rw [← hx.periodic_left (-t), neg_add_eq_sub]
  exact hγ ▸ hx.comp_prodMap_id_one_sub.isCap

variable [IsManifold I 1 M]

/-- **The cap area of a reversed loop.** For a continuous weakly exact form, running a loop in the
opposite direction changes the sign of its cap area. -/
theorem IsWeaklyExact.capArea_comp_neg {φ : RoughForm I M F 2} (hφ : IsSmoothForm I 0 φ)
    (hw : IsWeaklyExact φ) (γ : ℝ → M) : capArea φ (fun t ↦ γ (-t)) = -capArea φ γ := by
  by_cases h : ∃ u, IsCap I u γ
  · obtain ⟨u, hu⟩ := h
    rw [hw.capArea_eq hφ hu.comp_prodMap_id_one_sub, hw.capArea_eq hφ hu,
      rectangleIntegral_comp_prodMap_id_one_sub φ (hu.contMDiff.mdifferentiable two_ne_zero)]
  · rw [capArea_of_not_exists_isCap h, capArea_of_not_exists_isCap, neg_zero]
    rintro ⟨u, hu⟩
    exact h ⟨_, by simpa using hu.comp_prodMap_id_one_sub⟩

/-- **The action of a reversed loop.** For a continuous weakly exact form, a one-periodic
Hamiltonian `H` and a one-periodic loop `γ`, the action of the reversed loop `t ↦ γ (-t)` for the
reversed Hamiltonian `(t, x) ↦ -H (-t, x)` is minus the action of `γ` for `H`. -/
theorem IsWeaklyExact.contractibleLoopAction_comp_neg {ω : RoughForm I M ℝ 2}
    (hω : IsSmoothForm I 0 ω) (hw : IsWeaklyExact ω) {Ham : ℝ → M → ℝ} (hHam : Periodic Ham 1)
    (hγ : Periodic γ 1) :
    contractibleLoopAction ω (fun t x ↦ -Ham (-t) x) (fun t ↦ γ (-t)) =
      -contractibleLoopAction ω Ham γ := by
  have hper : Periodic (fun t ↦ Ham t (γ t)) 1 := fun t ↦ by simp only [hHam t, hγ t]
  have hint : ∫ t in (0 : ℝ)..1, Ham (-t) (γ (-t)) = ∫ t in (0 : ℝ)..1, Ham t (γ t) := by
    rw [intervalIntegral.integral_comp_neg fun t ↦ Ham t (γ t)]
    simpa using hper.intervalIntegral_add_eq (-1) 0
  rw [contractibleLoopAction_def, contractibleLoopAction_def, hw.capArea_comp_neg hω,
    intervalIntegral.integral_neg, hint]
  ring

end TauCeti
