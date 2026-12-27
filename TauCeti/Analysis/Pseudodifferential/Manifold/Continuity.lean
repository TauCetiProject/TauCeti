/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Basic
import TauCeti.Analysis.Pseudodifferential.Manifold.BundleTest

/-!
# Pseudodifferential operators map smooth families of functions to continuous families

Let `P` be a classical pseudodifferential operator on the complex-valued smooth functions on a
compact manifold `M`. If `u y` is a family of smooth functions on `M`, smooth jointly in a parameter
`y` of a manifold and the point, then `(y, x) ↦ P (u y) x` is continuous
(`TauCeti.continuous_apply_of_mem_classicalPseudodifferentialOperators`). For instance `y` can be an
element of a Lie group moving a fixed function by a smooth action.

A smooth function is a section of the trivial bundle, on which `P` acts continuously for the `C^∞`
topology (`TauCeti.BundleTest.pseudodifferentialCLM`). The version for operators between vector
bundles is
`TauCeti.continuous_totalSpaceMk_apply_of_mem_sectionClassicalPseudodifferentialOperators`.

## References

* M. Taylor, *Pseudodifferential Operators*, Princeton University Press, 1981, Chapter II, §5
  (pseudodifferential operators on compact manifolds).
-/

public section

open Bundle ContMDiffSection Set
open TopologicalSpace (Opens)
open scoped ContDiff Manifold

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [CompactSpace M]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {m : ℝ}

/-- **Pseudodifferential operators map smooth families of functions to continuous families.** On a
compact manifold, let `P` be a classical pseudodifferential operator and `u y` a family of smooth
functions, indexed by a smooth manifold `Y`, such that `(y, x) ↦ u y x` is smooth. Then
`(y, x) ↦ P (u y) x` is continuous. -/
theorem continuous_apply_of_mem_classicalPseudodifferentialOperators
    (hP : P ∈ classicalPseudodifferentialOperators m) {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace H Y] [IsManifold I ∞ Y]
    {u : Y → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hu : ContMDiff (I.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞ fun z : Y × M ↦ u z.1 z.2) :
    Continuous fun z : Y × M ↦ P (u z.1) z.2 := by
  -- Read functions as sections of the trivial bundle, whose trivializations are global.
  let e (x : M) := trivializationAt ℂ (Bundle.Trivial M ℂ) x
  let U (_ : M) : Opens M := ⊤
  have hU (x : M) : (U x : Set M) ⊆ (e x).baseSet := subset_univ _
  have hcover (x : M) : ∃ y, x ∈ U y := ⟨x, trivial⟩
  let := frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) e U hU
  let Θ := BundleTest.ofCompactSpaceCLE (I := 𝓘(ℝ, CoordinateSpace n)) e U hU hcover
  let s (y : Y) : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); ℂ, Bundle.Trivial M ℂ⟯ :=
    Θ.symm ((BundleTest.contMDiffMapEquiv _ M ℂ).symm (u y))
  have hs : Continuous s := by
    refine continuous_frameTopology_of_contMDiff (I' := I) e U hU fun z ↦
      contMDiffAt_totalSpace_iff.2 ⟨contMDiff_snd z, ?_⟩
    exact (hu z).congr_of_eventuallyEq (.of_forall fun z ↦ by simp [s, Θ])
  have h := (continuous_totalSpace_eval e U hU hcover).comp
    (((Θ.symm.continuous.comp ((BundleTest.pseudodifferentialCLM hP).continuous.comp
      (Θ.continuous.comp hs))).comp continuous_fst).prodMk continuous_snd)
  refine ((Bundle.Trivial.homeomorphProd M ℂ).continuous.comp h).snd.congr fun z ↦ ?_
  simp [s, Θ]

end TauCeti
