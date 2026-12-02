/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Support
public import TauCeti.Analysis.Distribution.TestFunction.Banach

/-!
# Distributions determined by tests of higher regularity

A continuous linear map on test functions of class `C^{n₂}` is zero if it vanishes on all
`C^{n₁}` tests, where `n₂ ≤ n₁`. This applies on arbitrary open subsets of finite-dimensional
real normed spaces, with Banach-valued tests. In particular, a distribution of finite order is
determined by its values on smooth tests.
-/

public section

open Metric Set TestFunction TopologicalSpace
open scoped Distributions

namespace Distribution

/-- A continuous linear map on `C^{n₂}` test functions is zero if it vanishes on the images
of all `C^{n₁}` test functions under the regularity inclusion, for `n₂ ≤ n₁`. -/
theorem eq_zero_of_forall_monoCLM_apply_eq_zero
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
      simp only [Function.comp_apply, L, ContinuousLinearMap.comp_apply]
      rw [hf]
      exact hT _
    have hψ : ofSupportedInCLM ℝ hK ψ = φ := by
      ext y
      simp [ψ, ContDiffMapSupportedIn.coe_of_support_subset]
    simpa only [L, ContinuousLinearMap.comp_apply, hψ] using congrFun hL ψ
  ext φ
  exact hv φ φ.tsupport_subset

end Distribution
