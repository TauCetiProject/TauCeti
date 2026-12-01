/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.Varifold.Stationary
import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.TestFunction.Banach

/-!
# Stationarity tested on smooth vector fields

A varifold on an open subset of a finite-dimensional Euclidean space is stationary if its first
variation vanishes on all smooth compactly supported test fields. Localization reduces the
extension to the density of smooth functions with support in a fixed convex compact ball.
The open set itself may be arbitrary.
-/

public section

open MeasureTheory Metric Set TestFunction TopologicalSpace
open scoped Distributions

namespace Euclidean

private theorem eq_zero_of_forall_monoCLM_apply_eq_zero
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {Ω : Opens E} {n₁ n₂ : ℕ∞}
    (T : 𝓓^{n₂}(Ω, F) →L[ℝ] G) (hn : n₂ ≤ n₁)
    (hT : ∀ φ : 𝓓^{n₁}(Ω, F), T (monoCLM ℝ φ) = 0) : T = 0 := by
  have hex (x : Ω) : ∃ ρ > 0, closedBall (x : E) ρ ⊆ Ω :=
    nhds_basis_closedBall.mem_iff.mp (Ω.isOpen.mem_nhds x.property)
  choose ρ hρ hsub using hex
  have hv : Distribution.IsVanishingOn T (Ω : Set E) := by
    refine Distribution.isVanishingOn_of_forall_inter T
      (U := fun x ↦ ball (x : E) (ρ x)) (fun _ ↦ isOpen_ball)
      (fun x ↦ mem_ball_self (hρ x)) Ω.isOpen ?_
    intro x φ hφ
    let K : Compacts E := ⟨closedBall (x : E) (ρ x), isCompact_closedBall _ _⟩
    have hK : (K : Set E) ⊆ Ω := hsub x
    have hφK : Function.support φ ⊆ (K : Set E) :=
      (subset_tsupport _).trans (hφ.trans (inter_subset_left.trans ball_subset_closedBall))
    let ψ : 𝓓^{n₂}_{K}(E, F) := ContDiffMapSupportedIn.of_support_subset φ.contDiff hφK
    let L : 𝓓^{n₂}_{K}(E, F) →L[ℝ] G := T ∘L ofSupportedInCLM ℝ hK
    let i : 𝓓^{n₁}_{K}(E, F) →L[ℝ] 𝓓^{n₂}_{K}(E, F) := ContDiffMapSupportedIn.monoCLM ℝ
    have hi : DenseRange i := ContDiffMapSupportedIn.denseRange_monoCLM ℝ hn
      (convex_closedBall _ _)
    have hL : (L : 𝓓^{n₂}_{K}(E, F) → G) = fun _ ↦ 0 := by
      apply hi.equalizer L.continuous continuous_const
      funext f
      have hf : ofSupportedInCLM ℝ hK (i f) =
          (monoCLM ℝ (ofSupportedInCLM ℝ hK f) : 𝓓^{n₂}(Ω, F)) := by
        ext y
        simp [i, hn]
      change T (ofSupportedInCLM ℝ hK (i f)) = 0
      rw [hf]
      exact hT _
    have hψ : ofSupportedInCLM ℝ hK ψ = φ := by
      ext y
      simp [ψ, ContDiffMapSupportedIn.coe_of_support_subset]
    simpa only [L, ContinuousLinearMap.comp_apply, hψ] using congrFun hL ψ
  ext φ
  exact hv φ φ.tsupport_subset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {k : ℕ} {W : Opens E}
  {V : Measure (W × grassmannian ℝ E k)}

/-- Stationarity is equivalent to vanishing of the first variation on smooth compactly supported
test fields. The inclusion `monoCLM` regards each smooth field as a `C¹` field. -/
theorem isStationary_iff_forall_smooth_test :
    IsStationary V ↔ ∀ X : 𝓓(W, E), firstVariation V (monoCLM ℝ X) = 0 := by
  rw [isStationary_iff]
  refine ⟨fun h X ↦ h _, fun h X ↦ ?_⟩
  have hzero := eq_zero_of_forall_monoCLM_apply_eq_zero (firstVariation V) le_top h
  rw [hzero, zero_apply]

end Euclidean
