/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication
import TauCeti.Analysis.Normed.Operator.FiniteDimensional

/-!
# Uniformly small tails on finite-dimensional spaces of `Lᵖ` classes

Cutting a single `Lᵖ` class, `p < ∞`, off to the sets of a decreasing family with empty
intersection gives classes whose norms tend to zero
(`MeasureTheory.Lp.tendsto_norm_indicatorMultiplication`). On a finite-dimensional space `K` of
`Lᵖ` classes the convergence is uniform: eventually every class in `K` has its cut-off at most `θ`
times its norm (`MeasureTheory.Lp.eventually_forall_norm_indicatorMultiplication_le_mul`), since
pointwise convergence to zero of operators on a finite-dimensional space is convergence in operator
norm (`ContinuousLinearMap.tendsto_opNorm_zero_of_forall_tendsto_zero`). In gluing arguments this
makes the tails of the elements of finite-dimensional kernels uniformly small beyond a long neck.
-/

public section

open Filter Topology
open scoped ENNReal

namespace MeasureTheory.Lp

variable {α 𝕜 E : Type*} {m : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Uniformly small tails.** For `p < ∞` and a decreasing family of measurable sets `s i` with
empty intersection, the cut-offs to `s i` of the classes in a finite-dimensional space `K` of `Lᵖ`
classes are eventually at most `θ` times the norms of the classes, for every `θ > 0`. -/
theorem eventually_forall_norm_indicatorMultiplication_le_mul {ι : Type*} [Preorder ι]
    [IsCountablyGenerated (atTop : Filter ι)] (hp : p ≠ ∞) (K : Submodule 𝕜 (Lp E p μ))
    [FiniteDimensional 𝕜 K] {s : ι → Set α} (hs : ∀ i, MeasurableSet (s i)) (hanti : Antitone s)
    (hempty : ⋂ i, s i = ∅) {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ i in atTop, ∀ f ∈ K, ‖indicatorMultiplication 𝕜 p (hs i) f‖ ≤ θ * ‖f‖ := by
  let A (i : ι) : K →L[𝕜] Lp E p μ := (indicatorMultiplication 𝕜 p (hs i)).comp K.subtypeL
  have hA : Tendsto (fun i ↦ ‖A i‖) atTop (𝓝 0) :=
    ContinuousLinearMap.tendsto_opNorm_zero_of_forall_tendsto_zero fun f ↦
      tendsto_zero_iff_norm_tendsto_zero.2
        (tendsto_norm_indicatorMultiplication hp hs hanti hempty _)
  filter_upwards [hA.eventually (ge_mem_nhds hθ)] with i hi f hf
  exact ((A i).le_opNorm ⟨f, hf⟩).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))

end MeasureTheory.Lp
