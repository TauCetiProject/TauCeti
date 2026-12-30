/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Entropy.Pressure.Flow.Equilibrium.Basic
public import TauCeti.Dynamics.Flow.Generator
import TauCeti.Dynamics.Entropy.Pressure.Flow.Equilibrium.Coboundary
import TauCeti.Dynamics.Flow.Generator.OrbitIntegral

/-!
# Flow equilibrium states and `C¹` coboundaries on manifolds

For a `C¹` real flow `ϕ` on a compact `C¹` manifold `M` and a `C¹` function `ψ : M → ℝ`, adding
the derivative `L_ϕ ψ : x ↦ mvfderiv I ψ x (ϕ.generator I x)` along the generator — or `L_ϕ ψ + c`
for a real constant `c` — to a continuous potential leaves its flow equilibrium states unchanged.

## Main results

* `Flow.isFlowEquilibriumState_add_mvfderiv_generator_iff`: invariance of flow equilibrium states
  under adding `L_ϕ ψ`.
* `Flow.isFlowEquilibriumState_add_mvfderiv_generator_add_const_iff`: invariance of flow
  equilibrium states under adding `L_ϕ ψ + c`.

## References

* R. Bowen and D. Ruelle, *The ergodic theory of Axiom A flows*, Invent. Math. 29 (1975),
  181–202, Section 3 and Remark 4.5.
-/

public section

open Function MeasureTheory
open scoped ContDiff Manifold

namespace Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [UniformSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] {ϕ : Flow ℝ M} {ν : ProbabilityMeasure M}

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
