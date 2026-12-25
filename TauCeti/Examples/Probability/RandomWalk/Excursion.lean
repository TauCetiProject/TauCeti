/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomWalk.Excursion

/-!
# Examples: the simple random walk excursion

At the middle time, the local limit of the walk conditioned to be at `-1` for the first time at the
odd time `n` is the density `(8 √2 / √π) x² exp (-2x²)` of the normalized Brownian excursion at time
`1 / 2`.
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Topology

namespace TauCeti.Examples.RandomWalk.Excursion

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → ℤ}

/-- At the times `2 i + 2` of the walk conditioned to be at `-1` for the first time at time
`4 i + 3`, the probability of the even height `2 y i` with `2 y i / √(4 i + 3) → x`, multiplied by
`√(4 i + 3) / 2`, tends to the density at time `1 / 2` of the normalized excursion. -/
example (h : IsSimpleRandomWalk P ξ) {y : ℕ → ℕ} {x : ℝ}
    (hy : Tendsto (fun i ↦ ((2 * y i : ℕ) : ℝ) / √((4 * i + 3 : ℕ) : ℝ)) atTop (𝓝 x)) :
    Tendsto (fun i : ℕ ↦ √((4 * i + 3 : ℕ) : ℝ) / 2 *
        (P[|{ω | (∀ j < 4 * i + 3, 0 ≤ partialSum ξ j ω) ∧
          partialSum ξ (4 * i + 3) ω = -1}]).real {ω | partialSum ξ (2 * i + 2) ω = (2 * y i : ℕ)})
      atTop (𝓝 (8 * √2 / √Real.pi * x ^ 2 * Real.exp (-2 * x ^ 2))) := by
  have hn : Tendsto (fun i : ℕ ↦ 4 * i + 3) atTop atTop :=
    tendsto_atTop_mono (fun i ↦ by rw [id]; omega) tendsto_id
  have hk : Tendsto (fun i : ℕ ↦ ((2 * i + 2 : ℕ) : ℝ) / ((4 * i + 3 : ℕ) : ℝ)) atTop
      (𝓝 (1 / 2)) := by
    have hlim := tendsto_add_mul_div_add_mul_atTop_nhds (2 : ℝ) 3 2 (d := 4) (by norm_num)
    rw [show (2 / 4 : ℝ) = 1 / 2 by norm_num] at hlim
    refine hlim.congr fun i ↦ ?_
    push_cast
    rw [add_comm (2 : ℝ), add_comm (3 : ℝ)]
  have hlim := h.tendsto_pow_mul_cond_real_forall_partialSum_eq (p := 0) hn
    (.of_forall fun i ↦ ⟨2 * i + 1, by ring⟩) (k := fun i _ ↦ 2 * i + 2) (y := fun i _ ↦ 2 * y i)
    (t := fun _ ↦ 1 / 2) (x := fun _ ↦ x)
    (Subsingleton.strictMono (α := Fin 1) _) (by norm_num) (by norm_num) (fun _ ↦ hk) (fun _ ↦ hy)
    (.of_forall fun i _ ↦ ⟨i + 1 + y i, by ring⟩)
  rw [excursionDensity_half] at hlim
  simpa using hlim

end TauCeti.Examples.RandomWalk.Excursion
