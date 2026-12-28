/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Order.Lattice.Power.Basic
public import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex

/-!
# Lattice square sums and complex coefficients

The lattice square sum of a pair is the least upper bound of its real linear combinations
with coefficients in the complex closed unit disc.
-/

public section

open Complex
open scoped ENNReal

namespace TauCeti

variable {E : Type*}

section Defs

variable [AddCommMonoid E] [Module ℝ E] [PartialOrder E]

/-- The lattice `ℓ²` sum of a pair `x, y` is the least upper bound of the combinations
`β.re • x + β.im • y` with complex coefficients `β` in the closed unit disc. -/
theorem latticePower_two_fin_two_iff {x y u : E} :
    LatticePower 2 ![x, y] u ↔
      IsLUB ((fun β : ℂ ↦ β.re • x + β.im • y) '' Metric.closedBall 0 1) u := by
  have hS (v : E) : (∀ b : Fin 2 → ℝ, ‖WithLp.toLp (2 : ℝ≥0∞).conjExponent b‖ ≤ 1 →
      ∑ i, b i • ![x, y] i ≤ v) ↔
        v ∈ upperBounds ((fun β : ℂ ↦ β.re • x + β.im • y) '' Metric.closedBall 0 1) := by
    rw [ENNReal.HolderConjugate.conjExponent_eq (p := 2) (q := 2), upperBounds,
      Set.mem_ofPred_eq, Set.forall_mem_image]
    constructor
    · intro h β hβ
      simpa [Fin.sum_univ_two] using h ![β.re, β.im] (by
        rw [norm_toLp_two_fin_two]
        simpa [Complex.re_add_im] using hβ)
    · intro h b hb
      simpa [Fin.sum_univ_two] using h (x := b 0 + b 1 * I)
        (by rwa [mem_closedBall_zero_iff, ← norm_toLp_two_fin_two])
  simp_rw [latticePower_iff, hS]
  simp only [IsLUB, IsLeast, mem_lowerBounds]

end Defs

end TauCeti
