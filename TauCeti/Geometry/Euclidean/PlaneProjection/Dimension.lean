/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Euclidean.PlaneProjection.Basic
import TauCeti.Geometry.Euclidean.PlaneProjection.Capacity
import TauCeti.MeasureTheory.Measure.Hausdorff.Capacity

/-!
# Marstrand's projection theorem

A compact set `K` in the Euclidean plane projects, in almost every direction `θ`, onto a set
`planeLineProj θ '' K ⊆ ℝ` of Hausdorff dimension `min (dimH K) 1`
(`TauCeti.ae_dimH_image_planeLineProj_eq`).

The upper bound holds in every direction, a projection being `1`-Lipschitz with values in a line
(`TauCeti.dimH_image_planeLineProj_le`). For the lower bound, every rational `q` with
`q < min (dimH K) 1` is an exponent of nonzero capacity of `K`
(`TauCeti.capacity_ne_zero_of_lt_dimH`). Since `q < 1`, Kaufman's theorem
`TauCeti.ae_capacity_image_planeLineProj_ne_zero` gives nonzero `q`-capacity of the projections in
almost every direction, hence dimension at least `q` (`TauCeti.le_dimH_of_capacity_ne_zero`). The
countably many exceptional sets of directions are null together.

Some directions may be exceptional: the projection of a segment onto the line perpendicular to it
is a point.

## Main results

* `TauCeti.ae_dimH_image_planeLineProj_eq`: Marstrand's projection theorem for compact sets.

## References

* J. M. Marstrand, *Some fundamental geometrical properties of plane sets of fractional
  dimensions*, Proc. London Math. Soc. (3) 4 (1954), 257–302.
* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, draft of 1 December 2015,
  Corollary 3.5.2.
* M. Hochman, *Lectures on fractal geometry and dynamics*, notes of 27 June 2012, Theorem 7.2.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-- **Marstrand's projection theorem.** A compact set `K` in the plane projects, in almost every
direction `θ`, onto a set of Hausdorff dimension `min (dimH K) 1`. -/
theorem ae_dimH_image_planeLineProj_eq {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K) :
    ∀ᵐ θ, dimH (planeLineProj θ '' K) = min (dimH K) 1 := by
  -- for each rational `q` below `min (dimH K) 1`, almost every projection has dimension `≥ q`
  have h : ∀ᵐ θ, ∀ q : ℚ, ENNReal.ofReal q < min (dimH K) 1 →
      ENNReal.ofReal q ≤ dimH (planeLineProj θ '' K) := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : ENNReal.ofReal q < min (dimH K) 1
    · have hq1 : (q : ℝ) < 1 := ENNReal.ofReal_lt_one.1 (hq.trans_le (min_le_right _ _))
      filter_upwards [ae_capacity_image_planeLineProj_ne_zero hq1
        (capacity_ne_zero_of_lt_dimH hK (hq.trans_le (min_le_left _ _)))] with θ hθ
      exact fun _ => le_dimH_of_capacity_ne_zero hθ
    · exact Filter.Eventually.of_forall fun _ h => absurd h hq
  filter_upwards [h] with θ hθ
  refine le_antisymm (dimH_image_planeLineProj_le θ K) (le_of_forall_lt fun c hc => ?_)
  obtain ⟨q, -, hcq, hqK⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hc
  exact hcq.trans_le (hθ q hqK)

end TauCeti
