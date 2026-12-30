/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure

/-!
# `Lᵖ` seminorms on a ball from those on smaller balls

In a finite-dimensional real seminormed space of dimension `d`, the closed ball of radius `R`
about `x₀` is covered by at most `(1 + 4 R / ρ) ^ d` balls `B(y, ρ)` with centres `y` in it
(`TauCeti.exists_finset_subset_closedBall_forall_dist_le`). Since the `Lᵖ` seminorm, `1 ≤ p`, is
subadditive over finite unions (`TauCeti.eLpNorm_restrict_biUnion_finset_le`), a bound
`‖g‖_{Lᵖ(B(y, ρ))} ≤ M` at every such centre gives `‖g‖_{Lᵖ(B(x₀, R))} ≤ (1 + 4 R / ρ) ^ d M`,
for every measure. Interior estimates on small balls pass in this way to larger balls.

## Main declarations

* `TauCeti.eLpNorm_restrict_ball_le_of_forall_eLpNorm_restrict_ball_le`: the bound on the large
  ball.
-/

public section

namespace TauCeti

open MeasureTheory Metric Module
open scoped ENNReal

variable {E ε : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [TopologicalSpace ε] [ContinuousENorm ε]
  [TopologicalSpace.PseudoMetrizableSpace ε] {μ : Measure E} {p : ℝ≥0∞}

/-- **An `Lᵖ` bound on a ball from bounds on smaller balls.** Let `1 ≤ p`, `R ≥ 0` and `ρ > 0`.
If `‖g‖_{Lᵖ(B(y, ρ))} ≤ M` at every `y` in the closed ball of radius `R` about `x₀`, then
`‖g‖_{Lᵖ(B(x₀, R))} ≤ (1 + 4 R / ρ) ^ d M`, where `d` is the dimension of the space. -/
theorem eLpNorm_restrict_ball_le_of_forall_eLpNorm_restrict_ball_le (hp : 1 ≤ p) {g : E → ε}
    {x₀ : E} {R ρ : ℝ} (hR : 0 ≤ R) (hρ : 0 < ρ) {M : ℝ≥0∞}
    (h : ∀ y ∈ closedBall x₀ R, eLpNorm g p (μ.restrict (ball y ρ)) ≤ M) :
    eLpNorm g p (μ.restrict (ball x₀ R)) ≤
      ENNReal.ofReal ((1 + 4 * R / ρ) ^ finrank ℝ E) * M := by
  obtain ⟨N, hN, hcard, hcov⟩ := exists_finset_subset_closedBall_forall_dist_le (y := x₀) hR
    (half_pos hρ)
  have hsub : ball x₀ R ⊆ ⋃ y ∈ N, ball y ρ := fun z hz => by
    obtain ⟨w, hw, hzw⟩ := hcov z (ball_subset_closedBall hz)
    exact Set.mem_iUnion₂.2 ⟨w, hw, mem_ball.2 (by linarith)⟩
  have hcard' : (N.card : ℝ) ≤ (1 + 4 * R / ρ) ^ finrank ℝ E := by
    refine hcard.trans_eq ?_
    congr 2
    field_simp
    ring
  calc _ ≤ ∑ y ∈ N, eLpNorm g p (μ.restrict (ball y ρ)) :=
        (eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)).trans
          (eLpNorm_restrict_biUnion_finset_le g hp N _)
    _ ≤ N.card * M := by
        rw [← nsmul_eq_mul]
        exact Finset.sum_le_card_nsmul _ _ _ fun y hy => h y (hN hy)
    _ ≤ _ := by
        gcongr
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal hcard'

end TauCeti
