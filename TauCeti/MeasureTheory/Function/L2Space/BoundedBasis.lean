/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Extension
import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense

/-!
# Orthonormal bases of `L²` lying in other `Lʳ` spaces

The functions of `L²(μ; E)` that also lie in `Lʳ` form a dense subspace, since they contain the
square integrable simple functions. Hence a separable infinite-dimensional `L²(μ; E)` has an
orthonormal basis, indexed by `ℕ`, of functions in `Lʳ`. For `r = ∞` this is a basis of bounded
functions, against which every integrable function has coordinates.

## Main results

* `MeasureTheory.L2.exists_hilbertBasis_memLp`: the basis of functions in `Lʳ`.
-/

public section

open scoped ENNReal

namespace MeasureTheory.L2

variable {α 𝕜 E : Type*} [MeasurableSpace α] {μ : Measure α} [RCLike 𝕜] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- An `L²` space which is separable and infinite-dimensional has an orthonormal basis consisting of
functions in `Lʳ`, for every exponent `r`. For `r = ∞` the basis consists of bounded functions. -/
theorem exists_hilbertBasis_memLp [TopologicalSpace.SeparableSpace (Lp E 2 μ)]
    (hμ : ¬ FiniteDimensional 𝕜 (Lp E 2 μ)) (r : ℝ≥0∞) :
    ∃ b : HilbertBasis ℕ 𝕜 (Lp E 2 μ), ∀ n, MemLp (b n) r μ := by
  have hS : Dense (memLpSubmodule 𝕜 (E := E) (p := 2) (μ := μ) r : Set (Lp E 2 μ)) :=
    (Lp.dense_setOf_memLp (p := 2) ENNReal.ofNat_ne_top r).mono fun _ hf ↦ mem_memLpSubmodule.2 hf
  obtain ⟨b, hb⟩ := TauCeti.exists_hilbertBasis_nat_mem_of_dense hμ hS
  exact ⟨b, fun n ↦ mem_memLpSubmodule.1 (hb n)⟩

end MeasureTheory.L2
