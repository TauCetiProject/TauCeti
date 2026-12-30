/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Complete
import TauCeti.Analysis.Normed.Ring.PseudoUniformizer
import TauCeti.Analysis.Pseudodifferential.Manifold.PatchedQuantization
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Continuity
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.TrivialLineBundle
import TauCeti.Geometry.Manifold.PartitionOfUnity.Complex
import TauCeti.Topology.Algebra.OpenMapping.FSpace

/-!
# Pseudodifferential operators and continuous families of functions

Let `P` be a classical pseudodifferential operator on the complex-valued smooth functions on a
`σ`-compact manifold `M`. If `u y` is a family of smooth functions on `M`, smooth jointly in a
parameter `y` of a manifold and the point, then `(y, x) ↦ P (u y) x` is continuous
(`TauCeti.continuous_apply_of_mem_classicalPseudodifferentialOperators`). For instance `y` can be an
element of a Lie group moving a fixed function by a smooth action.

A smooth function is a section of the trivial line bundle, and `P` is an operator between the
sections of that bundle (`TauCeti.classicalPseudodifferentialOperators.trivialLineBundleCLE`), so
this is a case of the statement for operators between vector bundles,
`TauCeti.continuous_totalSpaceMk_apply_of_mem_sectionClassicalPseudodifferentialOperators`.

On a manifold modelled on `ℝⁿ`, `n ≠ 0`, not necessarily compact, a classical pseudodifferential
operator `P` also preserves pointwise continuity of linear families: if `a ↦ T a` is a linear map
from a Fréchet space, or more generally a complete metrizable topological vector space, to the
smooth functions, and all values `(T a)(x)` depend continuously on `a`, then so do all values
`(P (T a))(x)` (`TauCeti.continuous_apply_comp_of_mem_classicalPseudodifferentialOperators`). Near
a point, `P` is a finite sum of chart quantizations, and by the closed graph theorem the readings of
`T a` in a chart, cut off to a compact set, depend continuously on `a` in the Schwartz space.

## References

* M. Taylor, *Pseudodifferential Operators*, Princeton University Press, 1981, Chapter II, §5
  (pseudodifferential operators on manifolds).
* W. Rudin, *Functional Analysis*, 2nd ed., Theorem 2.15 (the closed graph theorem).
-/

public section

open Bundle ContMDiffSection Filter Set Topology
open TopologicalSpace (Opens)
open scoped ContDiff Manifold Distributions SchwartzMap

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M] [T2Space M]
  {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {m : ℝ}

/-! ### Smooth families of functions -/

section SmoothFamilies

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [SigmaCompactSpace M]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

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

end SmoothFamilies

/-! ### Linear families of functions -/

section LinearFamilies

variable {A : Type*} [AddCommGroup A] [Module ℂ A] [UniformSpace A] [IsUniformAddGroup A]
  [CompleteSpace A] [(𝓝 (0 : A)).IsCountablyGenerated] [T0Space A] [ContinuousSMul ℂ A]
  {T : A →ₗ[ℂ] C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}

/-- Chart quantizations preserve pointwise continuity of linear families of smooth functions
indexed by a Fréchet space. -/
private theorem _root_.OpenPartialHomeomorph.continuous_chartQuantization_apply_comp
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (c : ClassicalSymbol n ℂ ℂ m)
    (hT : ∀ x, Continuous fun a ↦ T a x) (x : M) :
    Continuous fun a ↦ e.chartQuantization he φ ψ c (T a) x := by
  by_cases hx : x ∈ e.source
  · -- By the closed graph theorem the readings of `T a` in the chart, cut off by `ψ`, depend
    -- continuously on `a` in the Schwartz space.
    have hL : Continuous (e.cutoffPushforwardSchwartz he ψ ∘ₗ T) :=
      LinearMap.continuous_of_injective_comp_eq _
        (f := fun a y ↦ ψ y • T a (e.symm y)) (g := fun u y ↦ u y)
        (continuous_pi fun y ↦ (hT (e.symm y)).const_smul (ψ y))
        (continuous_pi fun y ↦ (BoundedContinuousFunction.evalCLM ℂ y ∘L
          SchwartzMap.toBoundedContinuousFunctionCLM ℂ (CoordinateSpace n) ℂ).continuous)
        DFunLike.coe_injective fun a ↦ funext fun y ↦
          OpenPartialHomeomorph.cutoffPushforwardSchwartz_apply he ψ (T a) y
    obtain ⟨C, -, hC⟩ := c.toSymbol.exists_bound_coefficient_slice (e x)
    simp only [e.chartQuantization_apply_of_mem he φ ψ c _
      (OpenPartialHomeomorph.cutoffPushforwardSchwartz_apply he ψ _) hx]
    exact ((continuous_quantizeSchwartzValue_input
      (c.toSymbol.contDiff_coefficient.continuous.comp (.prodMk_right _)) hC).comp hL).const_smul
        (φ (e x))
  · simpa only [e.chartQuantization_apply_of_notMem he φ ψ c _ hx] using continuous_const

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [NeZero n]

/-- **Pseudodifferential operators preserve pointwise continuity of linear families.** Let `P` be a
classical pseudodifferential operator on a manifold modelled on `ℝⁿ`, `n ≠ 0`, not necessarily
compact, and `a ↦ T a` a linear map from a Fréchet space, or more generally a complete metrizable
topological vector space, to the smooth functions. If all values `(T a)(x)` depend continuously on
`a`, then so do all values `(P (T a))(x)`. -/
theorem continuous_apply_comp_of_mem_classicalPseudodifferentialOperators
    (hP : P ∈ classicalPseudodifferentialOperators m) (hT : ∀ x, Continuous fun a ↦ T a x) (x : M) :
    Continuous fun a ↦ P (T a) x := by
  -- With cutoffs `f = 1` at `x` and `θ` such that `f P = f P θ`, split `f P θ` into chart
  -- quantizations.
  obtain ⟨f, hfc, hf⟩ :=
    (isCompact_singleton (x := x)).exists_contMDiffMap_complex_one_nhds_hasCompactSupport
      𝓘(ℝ, CoordinateSpace n)
  obtain ⟨θ, hθc, hθ⟩ := (mem_classicalPseudodifferentialOperators_iff.1 hP).1
    |>.exists_hasCompactSupport_mulLeft_comp_comp_mulLeft_eq hfc
  obtain ⟨ι, _, e, he, φ, ψ, φ₁, ψ₁, hsplit⟩ :=
    exists_forall_mulLeft_comp_comp_mulLeft_eq_sum_chartQuantization (m := m) hfc hθc
  have hfx : f x = 1 := hf.self_of_nhdsSet x rfl
  have h (a : A) : P (T a) x = ∑ i, (e i).chartQuantization (he i) (φ₁ i) (ψ₁ i)
      ((e i).chartCompressionSymbol (he i) (φ i) (ψ i) ⟨P, hP⟩)
        ((LinearMap.mulLeft ℂ θ ∘ₗ T) a) x := by
    have hPa := congrArg (fun R ↦ R (T a) x) (hθ.symm.trans (hsplit ⟨P, hP⟩))
    simpa [hfx] using hPa
  simp only [h]
  refine continuous_finsetSum _ fun i _ ↦
    OpenPartialHomeomorph.continuous_chartQuantization_apply_comp (he i) _ _ _ (fun y ↦ ?_) x
  simpa using (hT y).const_mul (θ y)

end LinearFamilies

end TauCeti
