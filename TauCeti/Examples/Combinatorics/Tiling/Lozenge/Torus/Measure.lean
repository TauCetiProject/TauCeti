/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Lozenge.Torus.Measure
public import TauCeti.Examples.Combinatorics.Tiling.Lozenge.Torus.Basic

/-!
# Checks: uniform measures on torus tilings

* `μ^{0,0}_1 = δ_{M₃}`: on the `1 × 1` torus the only torus tiling with height change `(0, 0)` is
  the all-type-3 tiling `M₃ = edgesOfDir 2`, so `torusMeasure 1 0 0` is the point mass at its
  configuration. For every `n ≥ 1` (the first Check of the roadmap's §7.3), `μ^{0,0}_n = δ_{M₃}`
  by `TauCeti.torusMeasure_zero_zero`; it is checked here on the `5 × 5` torus.
* `n = 2`, `(s, t) = (1/2, 0)`: `μ^{1/2,0}_2` is the uniform measure on the `2 × 2` torus tilings
  with height change `(1, 0)`, and its slope is `(1/2, 0)`: the edge `(0, 1)` has probability
  `1/2` and the edge `(0, 2)` probability `0`.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti.Examples.LozengeTorusMeasureChecks

open TauCeti TauCeti.Examples.LozengeTorusChecks

/-! ### `μ^{0,0}_1 = δ_{M₃}` -/

open Classical in
/-- On the `1 × 1` torus the configurations of torus tilings with height change `(0, 0)` are the
configuration of the all-type-3 tiling `M₃` alone. -/
theorem torusConfigurations_one_one_zero_zero :
    torusConfigurations 1 1 0 0 = {fun e => decide (e ∈ edgesOfDir 2)} := by
  ext ω
  rw [mem_torusConfigurations, isTorusTiling_one_one_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨j, hj⟩, hc⟩
    have hj2 : j = 2 := by
      rw [hj] at hc
      fin_cases j <;> simp_all [heightChange_def, Finset.filter_singleton]
    subst hj2
    funext e
    have := congrArg (e ∈ ·) hj
    simp only [Set.mem_ofPred_eq] at this
    simp [← this]
  · rintro rfl
    have : {e : TriEdge | decide (e ∈ edgesOfDir 2) = true} = edgesOfDir 2 := by
      ext e
      simp
    rw [this]
    exact ⟨⟨2, rfl⟩, by simp [heightChange_def, Finset.filter_singleton]⟩

open Classical in
/-- **`μ^{0,0}_1 = δ_{M₃}`**: the torus measure of slope `(0, 0)` on the `1 × 1` torus is the
point mass at the configuration of the all-type-3 tiling. -/
theorem torusMeasure_one_zero_zero :
    torusMeasure 1 0 0 = Measure.dirac fun e => decide (e ∈ edgesOfDir 2) := by
  ext t ht
  rw [torusMeasure_def, torusHeightMeasure_def]
  simp only [Nat.cast_one, mul_zero, Nat.floor_zero]
  rw [torusConfigurations_one_one_zero_zero, uniformOn_singleton, Measure.dirac_apply' _ ht,
    Set.indicator_apply]
  simp

/-- **`μ^{0,0}_5 = δ_{M₃}`**, an instance of `μ^{0,0}_n = δ_{M₃}` for every `n ≥ 1`. -/
example : torusMeasure 5 0 0 = Measure.dirac fun e => decide (e.k = 2) :=
  torusMeasure_zero_zero (by norm_num)

/-! ### `μ^{1/2,0}_2` -/

/-- `μ^{1/2,0}_2` is the uniform measure on the `2 × 2` torus tilings with height change
`(1, 0)`. -/
theorem torusMeasure_two_half_zero :
    torusMeasure 2 (1 / 2) 0 = torusHeightMeasure 2 2 1 0 := by
  rw [torusMeasure_def]
  norm_num

/-- **The slope of `μ^{1/2,0}_2` is `(1/2, 0)`**: the edge `(0, 1)` has probability `1/2` and the
edge `(0, 2)` probability `0`. -/
theorem torusMeasure_two_half_zero_slope :
    (torusMeasure 2 (1 / 2) 0).real {ω | ω ⟨0, 0⟩ = true} = 1 / 2 ∧
      (torusMeasure 2 (1 / 2) 0).real {ω | ω ⟨0, 1⟩ = true} = 0 := by
  rw [torusMeasure_two_half_zero, torusHeightMeasure_real_edge_fst (by norm_num) (by norm_num)
    (by norm_num), torusHeightMeasure_real_edge_snd (by norm_num) (by norm_num) (by norm_num)]
  norm_num

end TauCeti.Examples.LozengeTorusMeasureChecks
