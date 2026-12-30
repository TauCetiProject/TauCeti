/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Basic
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Continuity
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.TrivialLineBundle

/-!
# Pseudodifferential operators map smooth families of functions to continuous families

Let `P` be a classical pseudodifferential operator on the complex-valued smooth functions on a
`σ`-compact manifold `M`. If `u y` is a family of smooth functions on `M`, smooth jointly in a
parameter `y` of a manifold and the point, then `(y, x) ↦ P (u y) x` is continuous
(`TauCeti.continuous_apply_of_mem_classicalPseudodifferentialOperators`). For instance `y` can be an
element of a Lie group moving a fixed function by a smooth action.

A smooth function is a section of the trivial line bundle, and `P` is an operator between the
sections of that bundle (`TauCeti.classicalPseudodifferentialOperators.trivialLineBundleCLE`), so
this is a case of the statement for operators between vector bundles,
`TauCeti.continuous_totalSpaceMk_apply_of_mem_sectionClassicalPseudodifferentialOperators`.

## References

* M. Taylor, *Pseudodifferential Operators*, Princeton University Press, 1981, Chapter II, §5
  (pseudodifferential operators on manifolds).
-/

public section

open Bundle ContMDiffSection Set
open TopologicalSpace (Opens)
open scoped ContDiff Manifold

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {m : ℝ}

/-- **Pseudodifferential operators map smooth families of functions to continuous families.** On a
`σ`-compact manifold, let `P` be a classical pseudodifferential operator and `u y` a family of
smooth functions, indexed by a smooth manifold `Y`, such that `(y, x) ↦ u y x` is smooth. Then
`(y, x) ↦ P (u y) x` is continuous. -/
theorem continuous_apply_of_mem_classicalPseudodifferentialOperators
    (hP : P ∈ classicalPseudodifferentialOperators m) {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace H Y] [IsManifold I ∞ Y]
    {u : Y → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hu : ContMDiff (I.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞ fun z : Y × M ↦ u z.1 z.2) :
    Continuous fun z : Y × M ↦ P (u z.1) z.2 := by
  -- Read `P` as the operator `s ↦ P s` on the sections of the trivial line bundle.
  have hu' : ContMDiff (I.prod 𝓘(ℝ, CoordinateSpace n)) (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, ℂ)) ∞
      fun z : Y × M ↦ TotalSpace.mk' ℂ z.2 (ContMDiffSection.trivialEquiv.symm (u z.1) z.2) :=
    Bundle.Trivial.contMDiff_mk_iff.2 ⟨contMDiff_snd, by simpa using hu⟩
  have h := continuous_totalSpaceMk_apply_of_mem_sectionClassicalPseudodifferentialOperators
    (classicalPseudodifferentialOperators.trivialLineBundleCLE ⟨P, hP⟩).property (IY := I)
    (u := fun y ↦ ContMDiffSection.trivialEquiv.symm (u y)) hu'
  refine ((Bundle.Trivial.homeomorphProd M ℂ).continuous.comp h).snd.congr fun z ↦ ?_
  simp

end TauCeti
