/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# The `W₁`-distance from the Rademacher law to a symmetric law

Let `μ` be a negation-invariant probability law on `ℝ` with no atom at `0` and a finite first
moment. Its `1`-Wasserstein distance to the Rademacher law, with masses `1/2` at `±1`, is
`E | |X| - 1 |` for `X ∼ μ`. An optimal plan sends each half-line to the atom of the same sign,
which is a coupling because each half-line has `μ`-mass `1/2`. The `1`-Lipschitz function
`x ↦ | |x| - 1 |`, which vanishes at both atoms, certifies optimality by Kantorovich–Rubinstein
weak duality.

## Main results

* `TauCeti.wassersteinEDist_rademacherMeasure_of_isNegInvariant`: the `W₁`-distance from the
  Rademacher law to a negation-invariant law with no atom at `0` and a finite first moment is
  `E | |X| - 1 |`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti

/-- The Rademacher law, with masses `1/2` at `±1`, is at `1`-Wasserstein distance
`E | |X| - 1 |` from a negation-invariant probability law `X ∼ μ` on `ℝ` with no atom at `0` and
a finite first moment. An optimal plan sends the half-line `[0, ∞)` to `1` and `(-∞, 0)` to `-1`;
the `1`-Lipschitz function `x ↦ | |x| - 1 |`, which vanishes at both atoms, shows that no plan
does better. -/
theorem wassersteinEDist_rademacherMeasure_of_isNegInvariant {μ : Measure ℝ}
    [IsProbabilityMeasure μ] [μ.IsNegInvariant] (h0 : μ {0} = 0) (hμ : HasFiniteMoment 1 μ) :
    wassersteinEDist 1 Probability.rademacherMeasure μ = ENNReal.ofReal (∫ x, |(|x| - 1)| ∂μ) := by
  set g : ℝ → ℝ := fun x => |(|x| - 1)|
  have hg : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun x y => by
    simp only [g, Real.dist_eq, NNReal.coe_one, one_mul]
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    rw [sub_sub_sub_cancel_right]
    exact abs_abs_sub_abs_le_abs_sub x y
  have hgμ := hμ.integrable_of_lipschitzWith hg
  refine le_antisymm ?_ ?_
  · -- the plan `y ↦ (T y, y)` pushes `μ` onto the Rademacher law at cost `E | |X| - 1 |`
    set T : ℝ → ℝ := fun y => if 0 ≤ y then 1 else -1
    have hT : Measurable T := Measurable.ite measurableSet_Ici measurable_const measurable_const
    rw [← Probability.map_ite_nonneg_eq_rademacherMeasure h0,
      wassersteinEDist_comm measurable_edist]
    refine (wassersteinEDist_map_le measurable_edist hT.aemeasurable 1).trans_eq ?_
    have hd : AEStronglyMeasurable (fun y => edist y (T y)) μ :=
      (measurable_id.edist hT).aestronglyMeasurable
    rw [eLpNorm_one_eq_lintegral_eNorm hd,
      ofReal_integral_eq_lintegral_ofReal hgμ (.of_forall fun x => abs_nonneg _)]
    refine lintegral_congr fun y => ?_
    rw [eNorm_eq_self, edist_dist, Real.dist_eq]
    by_cases hy : 0 ≤ y
    · simp only [T, g, hy, ↓reduceIte, abs_of_nonneg hy]
    · simp only [T, g, hy, ↓reduceIte, abs_of_neg (not_le.1 hy)]
      rw [show y - -1 = -(-y - 1) by ring, abs_neg]
  · -- Kantorovich–Rubinstein weak duality with the test function `-g`, which vanishes at `±1`
    have h := ofReal_integral_sub_integral_le_wassersteinEDist_one hg.neg
      (Probability.integrable_rademacherMeasure _) hgμ.neg
    simpa [g, Probability.integral_rademacherMeasure, integral_neg] using h

end TauCeti
