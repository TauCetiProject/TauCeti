/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Infinite-dimensional `L²` spaces

If a measure has infinitely many pairwise disjoint measurable sets of finite positive measure,
then `L²(μ)` is infinite dimensional: the indicators of the sets are nonzero and pairwise
orthogonal, hence linearly independent
(`TauCeti.not_finiteDimensional_Lp_two_of_pairwise_disjoint`). For instance, the intervals
`(1/(n + 2), 1/(n + 1)]` show that `L²([0, 1])` is infinite dimensional.
-/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace TauCeti

variable {α 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace α] {μ : Measure α}

/-- **`L²` is infinite dimensional** as soon as the measure has infinitely many pairwise disjoint
measurable sets of finite positive measure: their indicators are nonzero and pairwise orthogonal.
-/
theorem not_finiteDimensional_Lp_two_of_pairwise_disjoint {s : ℕ → Set α}
    (hs : ∀ n, MeasurableSet (s n)) (hfin : ∀ n, μ (s n) ≠ ∞) (hpos : ∀ n, μ (s n) ≠ 0)
    (hd : Pairwise (Function.onFun Disjoint s)) : ¬FiniteDimensional 𝕜 (Lp 𝕜 2 μ) := by
  intro h
  set v : ℕ → Lp 𝕜 2 μ := fun n ↦ indicatorConstLp 2 (hs n) (hfin n) (1 : 𝕜)
  have hz (n : ℕ) : v n ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_one,
      one_mul]
    exact (Real.rpow_pos_of_pos (ENNReal.toReal_pos (hpos n) (hfin n)) _).ne'
  have ho : Pairwise fun i j ↦ ⟪v i, v j⟫_𝕜 = 0 := fun i j hij ↦ by
    simp only [v]
    rw [L2.inner_indicatorConstLp_indicatorConstLp (hs i) (hs j) (hfin i) (hfin j),
      (hd hij).inter_eq, measureReal_empty, zero_smul]
  exact Module.Finite.not_linearIndependent_of_infinite v
    (linearIndependent_of_ne_zero_of_inner_eq_zero hz ho)

end TauCeti
