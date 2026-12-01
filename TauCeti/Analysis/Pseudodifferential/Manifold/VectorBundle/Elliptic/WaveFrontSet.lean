/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Microlocality
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Parametrix

/-!
# Elliptic operators between bundles preserve wave front sets

Let `M` be a compact manifold modelled on `ℝⁿ`, let `E`, `F` be smooth complex vector bundles over
`M` with finite-dimensional model fibres, and let `P : Γ(E) → Γ(F)` be an elliptic classical
pseudodifferential operator of order `m` (`TauCeti.IsSectionClassicalElliptic`). Its transpose
`T ↦ T ∘ P` (`TauCeti.BundleTest.sectionPseudodifferentialDualCLM`) acts on the real functionals on
the bundle tests of `F`, for instance on distributional sections of a bundle. A classical
pseudodifferential operator never enlarges wave front sets
(`TauCeti.BundleTest.waveFrontSet_sectionPseudodifferentialDualCLM_subset`); this file proves that
an elliptic one does not shrink them either (Hörmander III, §18.1):

* `TauCeti.IsSectionClassicalElliptic.isMicrolocallySmoothAt_sectionPseudodifferentialDualCLM_iff`:
  `T ∘ P` is microlocally smooth at a nonzero covector `ξ` exactly when `T` is;
* `TauCeti.IsSectionClassicalElliptic.waveFrontSet_sectionPseudodifferentialDualCLM`:
  `WF(T ∘ P) = WF(T)`;
* `TauCeti.IsSectionClassicalElliptic.singularSupport_sectionPseudodifferentialDualCLM`: the
  singular supports of `T ∘ P` and `T` agree.

In particular every distributional solution of the transposed equation `T ∘ P = 0` is smooth: its
singular support is that of `0`, which is empty.

The proof is the parametrix argument. On a compact manifold `P` has a parametrix `Q` of order `-m`
for which `P ∘ Q - 1` has every order `-N`
(`IsSectionClassicalElliptic.exists_comp_sub_id_mem_sectionClassicalPseudodifferentialOperators`),
that is order `-∞` (`TauCeti.mem_sectionSmoothingPseudodifferentialOperators_iff_forall_mem`).
Then `T = (T ∘ P) ∘ Q - T ∘ (P ∘ Q - 1)`, where `Q` does not enlarge wave front sets and the
transpose by an operator of order `-∞` is smooth
(`TauCeti.BundleTest.IsMicrolocallySmoothAt.of_sectionPseudodifferentialDualCLM`).

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  §18.1 (parametrices of elliptic operators and the wave front sets of their values).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §7.
-/

public section

noncomputable section

open Bundle Set
open scoped ContDiff Manifold CompactConvergenceCLM

namespace TauCeti

variable {n : ℕ}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [∀ x, TopologicalSpace (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}

open BundleTest

/-- **Microlocal elliptic regularity between bundles.** On a compact manifold, let
`P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator. The transpose `T ∘ P` of a
functional `T` on the bundle tests of `F` is microlocally smooth at a nonzero covector `ξ` exactly
when `T` is. -/
theorem IsSectionClassicalElliptic.isMicrolocallySmoothAt_sectionPseudodifferentialDualCLM_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P)
    {T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ} {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    IsMicrolocallySmoothAt (sectionPseudodifferentialDualCLM P hP T) x ξ ↔
      IsMicrolocallySmoothAt T x ξ := by
  obtain ⟨Q, hQ, hQN⟩ :=
    hPe.exists_comp_sub_id_mem_sectionClassicalPseudodifferentialOperators hP
  have hPQ : P ∘ₗ Q - LinearMap.id ∈ sectionSmoothingPseudodifferentialOperators :=
    (mem_sectionSmoothingPseudodifferentialOperators_iff_forall_mem 0).2 fun N ↦ by
      simpa using (hQN N).1
  exact ⟨IsMicrolocallySmoothAt.of_sectionPseudodifferentialDualCLM hP hQ hPQ hξ,
    fun h ↦ h.sectionPseudodifferentialDualCLM hP hξ⟩

/-- **Elliptic operators between bundles preserve wave front sets.** On a compact manifold, the
transpose `T ∘ P` of a functional `T` on the bundle tests of `F` by an elliptic classical
pseudodifferential operator `P : Γ(E) → Γ(F)` has the wave front set of `T`. -/
theorem IsSectionClassicalElliptic.waveFrontSet_sectionPseudodifferentialDualCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P)
    (T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ) :
    waveFrontSet 𝓘(ℝ, CoordinateSpace n) (sectionPseudodifferentialDualCLM P hP T) =
      waveFrontSet 𝓘(ℝ, CoordinateSpace n) T := by
  ext p
  simp only [mem_waveFrontSet_iff]
  exact and_congr_right fun hξ ↦
    not_congr (hPe.isMicrolocallySmoothAt_sectionPseudodifferentialDualCLM_iff hP hξ)

/-- **Elliptic operators between bundles preserve singular supports.** On a compact manifold, the
transpose `T ∘ P` of a functional `T` on the bundle tests of `F` by an elliptic classical
pseudodifferential operator `P : Γ(E) → Γ(F)` has the singular support of `T`. -/
theorem IsSectionClassicalElliptic.singularSupport_sectionPseudodifferentialDualCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P)
    (T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ) :
    singularSupport 𝓘(ℝ, CoordinateSpace n) (sectionPseudodifferentialDualCLM P hP T) =
      singularSupport 𝓘(ℝ, CoordinateSpace n) T := by
  rw [← proj_image_waveFrontSet, ← proj_image_waveFrontSet,
    hPe.waveFrontSet_sectionPseudodifferentialDualCLM hP T]

end TauCeti
