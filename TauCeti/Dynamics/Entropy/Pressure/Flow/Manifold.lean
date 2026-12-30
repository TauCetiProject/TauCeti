/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Entropy.Pressure.Flow.Equilibrium.Coboundary
public import TauCeti.Dynamics.Flow.Generator
import TauCeti.Dynamics.Flow.OrbitIntegral

/-!
# Flow coboundaries from `C¹` functions on manifolds

For a `C¹` real flow `ϕ` on a `C¹` manifold `M` and a `C¹` function `ψ : M → ℝ`, the derivative
`L_ϕ ψ : x ↦ mvfderiv I ψ x (ϕ.generator I x)` along the generator is continuous and satisfies
`ψ (ϕ t x) - ψ x = ∫ s in 0..t, L_ϕ ψ (ϕ s x)`. On a compact manifold, adding `L_ϕ ψ` to a
continuous potential therefore leaves both the flow topological pressure and the flow equilibrium
states unchanged, while adding `L_ϕ ψ + c` shifts the pressure by `c` and preserves the
equilibrium states.

## Main results

* `Flow.sub_eq_intervalIntegral_mvfderiv_generator`: orbit integrals of `L_ϕ ψ` are the increments
  of `ψ` along orbits.
* `TauCeti.flowTopologicalPressure_add_mvfderiv_generator` and
  `TauCeti.flowTopologicalPressure_add_mvfderiv_generator_add_const`: invariance (and constant
  shift) of flow topological pressure.
* `Flow.isFlowEquilibriumState_add_mvfderiv_generator_iff` and
  `Flow.isFlowEquilibriumState_add_mvfderiv_generator_add_const_iff`: invariance of flow
  equilibrium states.

## References

* R. Bowen and D. Ruelle, *The ergodic theory of Axiom A flows*, Invent. Math. 29 (1975),
  181–202, Section 3 and Remark 4.5.
-/

public section

open Function MeasureTheory TauCeti
open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- For a `C¹` flow `ϕ` and a `C¹` function `ψ : M → ℝ`, the orbit integral of the directional
derivative `x ↦ mvfderiv I ψ x (ϕ.generator I x)` over `[0, t]` equals `ψ (ϕ t x) - ψ x`. -/
theorem Flow.sub_eq_intervalIntegral_mvfderiv_generator {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] (ϕ : Flow ℝ M) {ψ : M → ℝ}
    (hϕ : ContMDiff (𝓘(ℝ).prod I) I 1 (uncurry ϕ.toFun))
    (hψ : ContMDiff I 𝓘(ℝ) 1 ψ) (t : ℝ) (x : M) :
    ψ (ϕ t x) - ψ x = ∫ s in (0 : ℝ)..t, mvfderiv I ψ (ϕ s x) (ϕ.generator I (ϕ s x)) :=
  ϕ.sub_eq_intervalIntegral_of_hasDerivAt (Flow.continuous_mvfderiv_generator hϕ hψ)
    (fun y ↦ Flow.hasDerivAt_comp_orbit (hψ.mdifferentiable one_ne_zero y)
      (Flow.mdifferentiable_orbit (hϕ.mdifferentiable one_ne_zero) y 0)) t x

section Compact

variable {M : Type*} [UniformSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {ϕ : Flow ℝ M}

namespace TauCeti

/-- Adding the directional derivative of a `C¹` function `ψ` along a `C¹` flow `ϕ` does not change
the flow topological pressure on a compact manifold. -/
theorem flowTopologicalPressure_add_mvfderiv_generator (F : C(M, ℝ)) {ψ : M → ℝ}
    (hϕ : ContMDiff (𝓘(ℝ).prod I) I 1 (uncurry ϕ.toFun))
    (hψ : ContMDiff I 𝓘(ℝ) 1 ψ) :
    flowTopologicalPressure ϕ
        (F + ⟨fun x ↦ mvfderiv I ψ x (ϕ.generator I x), Flow.continuous_mvfderiv_generator hϕ hψ⟩) =
      flowTopologicalPressure ϕ F :=
  flowTopologicalPressure_add_coboundary F (ψ := ⟨ψ, hψ.continuous⟩)
    (ϕ.sub_eq_intervalIntegral_mvfderiv_generator hϕ hψ)

/-- Adding the directional derivative of a `C¹` function `ψ` along a `C¹` flow `ϕ` and a constant
`c` adds `c` to the flow topological pressure on a compact manifold. -/
theorem flowTopologicalPressure_add_mvfderiv_generator_add_const (F : C(M, ℝ)) {ψ : M → ℝ}
    (hϕ : ContMDiff (𝓘(ℝ).prod I) I 1 (uncurry ϕ.toFun))
    (hψ : ContMDiff I 𝓘(ℝ) 1 ψ) (c : ℝ) :
    flowTopologicalPressure ϕ
        (F + ⟨fun x ↦ mvfderiv I ψ x (ϕ.generator I x), Flow.continuous_mvfderiv_generator hϕ hψ⟩ +
          ContinuousMap.const M c) =
      flowTopologicalPressure ϕ F + c :=
  flowTopologicalPressure_add_coboundary_add_const F (ψ := ⟨ψ, hψ.continuous⟩)
    (ϕ.sub_eq_intervalIntegral_mvfderiv_generator hϕ hψ) c

end TauCeti

namespace Flow

variable [MeasurableSpace M] [BorelSpace M] {ν : ProbabilityMeasure M}

/-- Adding the directional derivative of a `C¹` function `ψ` along a `C¹` flow `ϕ` does not change
its flow equilibrium states on a compact manifold. -/
theorem isFlowEquilibriumState_add_mvfderiv_generator_iff (F : C(M, ℝ)) {ψ : M → ℝ}
    (hϕ : ContMDiff (𝓘(ℝ).prod I) I 1 (uncurry ϕ.toFun))
    (hψ : ContMDiff I 𝓘(ℝ) 1 ψ) :
    IsFlowEquilibriumState ϕ
        (F + ⟨fun x ↦ mvfderiv I ψ x (ϕ.generator I x), continuous_mvfderiv_generator hϕ hψ⟩) ν ↔
      IsFlowEquilibriumState ϕ F ν :=
  isFlowEquilibriumState_add_coboundary_iff F (u := ⟨ψ, hψ.continuous⟩)
    (ϕ.sub_eq_intervalIntegral_mvfderiv_generator hϕ hψ)

/-- Adding the directional derivative of a `C¹` function `ψ` along a `C¹` flow `ϕ` and a constant
`c` does not change the flow equilibrium states on a compact manifold. -/
theorem isFlowEquilibriumState_add_mvfderiv_generator_add_const_iff (F : C(M, ℝ)) {ψ : M → ℝ}
    (hϕ : ContMDiff (𝓘(ℝ).prod I) I 1 (uncurry ϕ.toFun))
    (hψ : ContMDiff I 𝓘(ℝ) 1 ψ) (c : ℝ) :
    IsFlowEquilibriumState ϕ
        (F + ⟨fun x ↦ mvfderiv I ψ x (ϕ.generator I x), continuous_mvfderiv_generator hϕ hψ⟩ +
          ContinuousMap.const M c) ν ↔
      IsFlowEquilibriumState ϕ F ν :=
  isFlowEquilibriumState_add_coboundary_add_const_iff F (u := ⟨ψ, hψ.continuous⟩)
    (ϕ.sub_eq_intervalIntegral_mvfderiv_generator hϕ hψ) c

end Flow

end Compact
