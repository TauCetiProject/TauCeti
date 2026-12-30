/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Entropy.Pressure.Flow
public import TauCeti.Dynamics.Flow.Generator
import TauCeti.Dynamics.Flow.Generator.OrbitIntegral

/-!
# Flow pressure and `C¹` coboundaries on manifolds

For a `C¹` real flow `ϕ` on a compact `C¹` manifold `M` and a `C¹` function `ψ : M → ℝ`, adding
the derivative `L_ϕ ψ : x ↦ mvfderiv I ψ x (ϕ.generator I x)` along the generator to a continuous
potential leaves the flow topological pressure unchanged, while adding `L_ϕ ψ + c` shifts the
pressure by `c`.

## Main results

* `TauCeti.flowTopologicalPressure_add_mvfderiv_generator`: invariance of flow topological pressure
  under adding `L_ϕ ψ`.
* `TauCeti.flowTopologicalPressure_add_mvfderiv_generator_add_const`: constant shift of flow
  topological pressure under adding `L_ϕ ψ + c`.

## References

* R. Bowen and D. Ruelle, *The ergodic theory of Axiom A flows*, Invent. Math. 29 (1975),
  181–202, Section 3 and Remark 4.5.
-/

public section

open Function
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [UniformSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {ϕ : Flow ℝ M}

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
