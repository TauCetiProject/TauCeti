/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.MeasureTheory.Function.Lp.SequenceValued.Truncation
import TauCeti.Topology.MetricSpace.Contracting

/-!
# Projected fixed points of contractions on sequence-valued Lp

Projection onto finite coordinate sets preserves contraction bounds. Their fixed points
converge to a full fixed point as the coordinate sets exhaust the index type.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Filter
open scoped ENNReal NNReal Topology lp

namespace MeasureTheory.Lp

variable {α ι 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α} [DecidableEq ι]
  [NontriviallyNormedField 𝕜] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  {r : ℝ} {K : ℝ≥0}

local notation "𝓕" => Lp ℓ^p(ι, 𝕜) q μ

/-- Projecting a contraction onto finitely many coordinates gives a fixed point in the
original closed norm ball, supported on those coordinates. -/
theorem exists_projected_fixedPoint [CompleteSpace 𝓕] (R : 𝓕 → 𝓕) (hK : K < 1)
    (hzero : ‖R 0‖ ≤ (1 - (K : ℝ)) * r)
    (hLip : ∀ F G : 𝓕, ‖F‖ ≤ r → ‖G‖ ≤ r → ‖R F - R G‖ ≤ (K : ℝ) * ‖F - G‖)
    (s : Finset ι) :
    ∃ F : 𝓕, ‖F‖ ≤ r ∧ coordinateTruncation s (R F) = F ∧ coordinateTruncation s F = F :=
  TauCeti.exists_projected_fixedPoint R hK hzero hLip _ (norm_coordinateTruncation_le s)
    (coordinateTruncation_idempotent s)

/-- The contraction-gap-scaled error of a projected fixed point is bounded by the
tail of the full fixed point. -/
theorem mul_norm_sub_le_norm_coordinateTruncation_sub (R : 𝓕 → 𝓕) (s : Finset ι)
    {F G : 𝓕} (hF : ‖F‖ ≤ r) (hG : ‖G‖ ≤ r)
    (hfix : R F = F) (hproj : coordinateTruncation s (R G) = G)
    (hLip : ∀ U V : 𝓕, ‖U‖ ≤ r → ‖V‖ ≤ r → ‖R U - R V‖ ≤ (K : ℝ) * ‖U - V‖) :
    (1 - (K : ℝ)) * ‖G - F‖ ≤ ‖coordinateTruncation s F - F‖ :=
  TauCeti.mul_norm_sub_le_norm_projected_sub R _ (norm_coordinateTruncation_le s) hF hG hfix
    hproj hLip

/-- Contracting forcing maps on a closed ball admit finite-coordinate projected fixed points
converging in the original `Lp` space to an unprojected fixed point. -/
theorem exists_projected_fixedPoints [CompleteSpace 𝓕] {J : Type*} {l : Filter J}
    (hp : p ≠ ∞) (hq : q ≠ ∞) (R : 𝓕 → 𝓕) (hK : K < 1)
    (hzero : ‖R 0‖ ≤ (1 - (K : ℝ)) * r)
    (hLip : ∀ F G : 𝓕, ‖F‖ ≤ r → ‖G‖ ≤ r → ‖R F - R G‖ ≤ (K : ℝ) * ‖F - G‖)
    (s : J → Finset ι) (hs : Tendsto s l atTop) :
    ∃ (F : 𝓕) (G : J → 𝓕), ‖F‖ ≤ r ∧ R F = F ∧
      (∀ n, ‖G n‖ ≤ r ∧ coordinateTruncation (s n) (R (G n)) = G n ∧
        coordinateTruncation (s n) (G n) = G n) ∧
      (∀ n, (1 - (K : ℝ)) * ‖G n - F‖ ≤ ‖coordinateTruncation (s n) F - F‖) ∧
      Tendsto G l (𝓝 F) :=
  TauCeti.exists_projected_fixedPoints R hK hzero hLip (fun n ↦ coordinateTruncation (s n))
    (fun n ↦ norm_coordinateTruncation_le (s n)) (fun n ↦ coordinateTruncation_idempotent (s n))
    (tendsto_coordinateTruncation_apply_of_tendsto hp hq s hs)

end MeasureTheory.Lp
