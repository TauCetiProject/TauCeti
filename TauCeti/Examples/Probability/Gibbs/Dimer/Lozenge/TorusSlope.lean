/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Dimer.Lozenge.TorusSlope
public import TauCeti.Examples.Combinatorics.Tiling.Lozenge.Torus.Boltzmann
import TauCeti.Probability.UniformSampling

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

open _root_.MeasureTheory TauCeti.Examples.TorusBoltzmannChecks

/-- Under the unit-weight `2 × 2` torus Boltzmann measure, an edge `e` is present with probability
the proportion of the choices `f` picking the direction of `e` at the class of its white face. -/
theorem torusBoltzmannMeasure_two_two_one_real_edge (e : TriEdge) :
    (torusBoltzmannMeasure 2 2 fun _ => 1).real {ω | ω e = true} =
      (Nat.card {f : Fin 2 × Fin 2 → Fin 3 // Function.Bijective (fun u => columnTwoTwo u (f u)) ∧
        e.k = f (torusIndex 2 2 e.whiteFace.v)} : ℝ) / 9 := by
  have hset : torusTilingConfigurations 2 2 ∩ {ω | ω e = true} =
      {ω | ω ∈ torusTilingConfigurations 2 2 ∧
        e.k = torusChoice 2 2 {e | ω e = true} (torusIndex 2 2 e.whiteFace.v)} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact and_congr_right fun hω =>
      (mem_torusTilingConfigurations.1 hω).mem_iff_k_eq_torusChoice (e := e)
  have hP := ncard_setOf_torusTilingConfigurations (n₁ := 2) (n₂ := 2)
    fun f => e.k = f (torusIndex 2 2 e.whiteFace.v)
  have hT := ncard_setOf_torusTilingConfigurations (n₁ := 2) (n₂ := 2) fun _ => True
  simp only [and_true, Set.ofPred_mem_eq] at hT
  rw [measureReal_def, torusBoltzmannMeasure_one, Probability.uniformOn_toReal,
    Nat.card_coe_set_eq, Nat.card_coe_set_eq, hset, hP, card_bijective_torusColumn_two_two, hT,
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
    simp [torusIndex_def]
    rfl
  rw [h₀, h₁]
  rw [card_bijective_columnTwoTwo_zero, card_bijective_columnTwoTwo_one]
  norm_num

end TauCeti.Examples.LozengeTorusSlope
