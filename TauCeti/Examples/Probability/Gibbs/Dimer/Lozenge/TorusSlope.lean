/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Dimer.Lozenge.TorusSlope
public import TauCeti.Examples.Combinatorics.Tiling.Lozenge.Torus.Boltzmann

/-!
# Checks for the slopes of the torus measures

* For `n = 3` and `(s, t) = (1/3, 1/3)`, `μ^{1/3,1/3}_3` is the uniform measure on the torus
  tilings with height change `(1, 1)`, and its slope is exactly `(1/3, 1/3)`
  (`torusMeasure_three_third_third`, `lozengeSlope_torusMeasure_three_third_third`).
* For `(s, t) = (0, 0)` every `μ^{0,0}_n` with `n ≥ 1` has slope `(0, 0)`
  (`lozengeSlope_torusMeasure_zero_zero`).
* On the `2 × 2` torus with unit weights the Boltzmann measure `μ^w_{2,2}` is uniform on the nine
  torus tilings, three of which contain the edge `⟨0, k⟩` for each direction `k`, so its slope is
  `(1/3, 1/3)` (`lozengeSlope_torusBoltzmannMeasure_two_two_one`).
-/

public section

namespace TauCeti.Examples.LozengeTorusSlope

open TauCeti

/-- `μ^{1/3,1/3}_3` is the uniform measure on the `3 × 3` torus tilings with height change
`(1, 1)`. -/
theorem torusMeasure_three_third_third :
    torusMeasure 3 (1 / 3) (1 / 3) = torusHeightMeasure 3 3 1 1 := by
  rw [torusMeasure_def]
  norm_num

/-- **The slope of `μ^{1/3,1/3}_3` is exactly `(1/3, 1/3)`.** -/
theorem lozengeSlope_torusMeasure_three_third_third :
    lozengeSlope (torusMeasure 3 (1 / 3) (1 / 3)) = (1 / 3, 1 / 3) := by
  rw [torusMeasure_three_third_third, lozengeSlope_torusHeightMeasure (by norm_num) (by norm_num)
    (by norm_num)]
  norm_num

/-- Every `μ^{0,0}_n` with `n ≥ 1` has slope `(0, 0)`. -/
theorem lozengeSlope_torusMeasure_zero_zero {n : ℕ} (hn : 0 < n) :
    lozengeSlope (torusMeasure n 0 0) = (0, 0) := by
  rw [lozengeSlope_torusMeasure hn le_rfl le_rfl (by norm_num)]
  simp

/-! ### The `2 × 2` torus Boltzmann measure at unit weights -/

open TauCeti.Examples.TorusBoltzmannChecks

/-- Under the unit-weight `2 × 2` torus Boltzmann measure, an edge `e` is present with probability
the proportion of the choices `f` picking the direction of `e` at the class of its white face. -/
theorem torusBoltzmannMeasure_two_two_one_real_edge (e : TriEdge) :
    (torusBoltzmannMeasure 2 2 fun _ => 1).real {ω | ω e = true} =
      (Nat.card {f : Fin 2 × Fin 2 → Fin 3 // Function.Bijective (fun u => columnTwoTwo u (f u)) ∧
        e.k = f (torusIndex 2 2 e.whiteFace.v)} : ℝ) / 9 := by
  rw [torusBoltzmannMeasure_one_real_setOf_apply,
    card_bijective_torusColumn_two_two_eq_card_bijective_columnTwoTwo,
    card_bijective_torusColumn_two_two_eq_nine]
  norm_num

/-- **The slope of the unit-weight `2 × 2` torus Boltzmann measure is `(1/3, 1/3)`**: three of
the nine torus tilings contain `⟨0, 0⟩` and three contain `⟨0, 1⟩`. -/
theorem lozengeSlope_torusBoltzmannMeasure_two_two_one :
    lozengeSlope (torusBoltzmannMeasure 2 2 fun _ => 1) = (1 / 3, 1 / 3) := by
  rw [lozengeSlope_def, torusBoltzmannMeasure_two_two_one_real_edge,
    torusBoltzmannMeasure_two_two_one_real_edge]
  have h₀ : torusIndex 2 2 (TriEdge.whiteFace ⟨0, 0⟩).v = (0, 0) := by
    simp [torusIndex_def]
  have h₁ : torusIndex 2 2 (TriEdge.whiteFace ⟨0, 1⟩).v = (1, 0) := by
    simpa [torusIndex_def] using (by decide : (-1 : Fin 2) = 1)
  rw [h₀, h₁]
  rw [card_bijective_columnTwoTwo_and_apply_zero_zero_eq_three,
    card_bijective_columnTwoTwo_and_apply_one_zero_eq_three]
  norm_num

end TauCeti.Examples.LozengeTorusSlope
