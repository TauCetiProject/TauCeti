/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TestFunction
import TauCeti.Analysis.Distribution.TestFunction.Banach
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity

/-!
# Density of tests of higher regularity

On any open subset of a real normed space, the inclusion from `C^{n₁}` tests to `C^{n₂}` tests
has dense range when `n₂ ≤ n₁` and the values lie in a Banach space. In infinite dimension both
test spaces are zero. Consequently, a continuous linear map to a Hausdorff topological module
is determined by its values on smooth tests.
-/

public section

open Metric Set TestFunction TopologicalSpace
open scoped Distributions

namespace TestFunction

/-- The regularity inclusion on the same open set has dense range for Banach-valued tests.
In particular, smooth compactly supported tests are dense among tests of any regularity. -/
theorem denseRange_monoCLM
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F] [Algebra ℝ 𝕜]
    [IsScalarTower ℝ 𝕜 F] {Ω : Opens E} {n₁ n₂ : ℕ∞} (hn : n₂ ≤ n₁) :
    DenseRange (monoCLM 𝕜 : 𝓓^{n₁}(Ω, F) →L[𝕜] 𝓓^{n₂}(Ω, F)) := by
  classical
  by_cases hE : FiniteDimensional ℝ E
  swap
  · exact Function.Surjective.denseRange fun φ ↦
      ⟨0, by simp [eq_zero_of_not_finiteDimensional φ hE]⟩
  let S := ((monoCLM 𝕜 : 𝓓^{n₁}(Ω, F) →L[𝕜] 𝓓^{n₂}(Ω, F)).restrictScalars
    ℝ).range.topologicalClosure
  have hex (x : Ω) : ∃ ρ > 0, closedBall (x : E) ρ ⊆ Ω :=
    nhds_basis_closedBall.mem_iff.mp (Ω.isOpen.mem_nhds x.property)
  choose ρ hρ hsub using hex
  have hlocal (x : Ω) (φ : 𝓓^{n₂}(Ω, F)) (hφ : tsupport φ ⊆ ball (x : E) (ρ x)) :
      φ ∈ S := by
    let K : Compacts E := ⟨closedBall (x : E) (ρ x), isCompact_closedBall _ _⟩
    have hK : (K : Set E) ⊆ Ω := hsub x
    have hφK : Function.support φ ⊆ (K : Set E) :=
      (subset_tsupport _).trans (hφ.trans ball_subset_closedBall)
    have hi := ContDiffMapSupportedIn.denseRange_monoCLM (F := F) 𝕜 hn
      (K := K) (convex_closedBall _ _)
    have hmem : ∀ ψ : 𝓓^{n₂}_{K}(E, F), ofSupportedInCLM 𝕜 hK ψ ∈ S := by
      apply isClosed_property hi
        ((Submodule.isClosed_topologicalClosure _).preimage (ofSupportedInCLM 𝕜 hK).continuous)
      intro f
      have hf : ofSupportedInCLM 𝕜 hK (ContDiffMapSupportedIn.monoCLM 𝕜 f) =
          (monoCLM 𝕜 (ofSupportedInCLM 𝕜 hK f) : 𝓓^{n₂}(Ω, F)) := by
        ext y
        simp [hn]
      rw [hf]
      exact Submodule.le_topologicalClosure _ ⟨_, rfl⟩
    simpa only [ofSupportedInCLM_of_support_subset] using
      hmem (ContDiffMapSupportedIn.of_support_subset φ.contDiff hφK)
  intro φ
  obtain ⟨s, ψ, hψ, hsum, -⟩ := φ.exists_sum_subordinate
    (fun x : Ω ↦ ball (x : E) (ρ x)) (fun _ ↦ isOpen_ball) fun y hy ↦
      mem_iUnion.2 ⟨⟨y, φ.tsupport_subset hy⟩, mem_ball_self (hρ _)⟩
  have hmem : φ ∈ S := hsum ▸ S.sum_mem fun i _ ↦ hlocal i (ψ i) (hψ i)
  exact hmem

end TestFunction

namespace Distribution

/-- Continuous linear maps on `C^{n₂}` test functions agree if they agree on the images
of all `C^{n₁}` test functions under the regularity inclusion, for `n₂ ≤ n₁`. -/
theorem ext_of_monoCLM
    {E F G 𝕜 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F] [Algebra ℝ 𝕜] [IsScalarTower ℝ 𝕜 F]
    [AddCommMonoid G] [Module 𝕜 G] [TopologicalSpace G] [T2Space G]
    {Ω : Opens E} {n₁ n₂ : ℕ∞} {T₁ T₂ : 𝓓^{n₂}(Ω, F) →L[𝕜] G} (hn : n₂ ≤ n₁)
    (h : ∀ φ : 𝓓^{n₁}(Ω, F), T₁ (monoCLM 𝕜 φ) = T₂ (monoCLM 𝕜 φ)) : T₁ = T₂ := by
  apply DFunLike.coe_injective
  exact (TestFunction.denseRange_monoCLM 𝕜 hn).equalizer T₁.continuous T₂.continuous
    (funext h)

/-- A continuous linear map on `C^{n₂}` test functions is zero if it vanishes on the images
of all `C^{n₁}` test functions under the regularity inclusion, for `n₂ ≤ n₁`. -/
theorem eq_zero_of_forall_monoCLM_apply_eq_zero
    {E F G 𝕜 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F] [Algebra ℝ 𝕜] [IsScalarTower ℝ 𝕜 F]
    [AddCommMonoid G] [Module 𝕜 G] [TopologicalSpace G] [T2Space G]
    {Ω : Opens E} {n₁ n₂ : ℕ∞}
    (T : 𝓓^{n₂}(Ω, F) →L[𝕜] G) (hn : n₂ ≤ n₁)
    (hT : ∀ φ : 𝓓^{n₁}(Ω, F), T (monoCLM 𝕜 φ) = 0) : T = 0 :=
  ext_of_monoCLM hn hT

end Distribution
