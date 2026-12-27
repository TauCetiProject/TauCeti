/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Rooted.Space
public import TauCeti.Topology.MetricSpace.GromovHausdorff.Diameter
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Continuity
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Rooted.Continuity
import TauCeti.Topology.MetricSpace.Bounded

/-!
# The height of a rooted compact metric probability space

The height of a compact metric space `X` rooted at `x₀` is the largest distance `⨆ x, dist x₀ x` of
a point to the root. It does not change under isometries that send root to root, so it is a function
`TauCeti.RootedGHPSpace.height` of the class in the rooted Gromov–Hausdorff–Prokhorov space. This
function is `1`-Lipschitz. So the heights of convergent rooted spaces converge, and the height of a
random rooted space is a random variable.

## Main definition

* `TauCeti.RootedGHPSpace.height p`: the largest distance to the root in the class `p`.

## Main results

* `TauCeti.RootedGHPSpace.height_toRootedGHPSpace`: the height of the class of `(X, x₀, μ)` is
  `⨆ x, dist x₀ x`, whatever the measure `μ`.
* `TauCeti.RootedGHPSpace.height_le_diam`, `TauCeti.RootedGHPSpace.diam_le_two_mul_height`: the
  diameter of a class is between its height and twice its height.
* `TauCeti.RootedGHPSpace.measurable_diam_toGHSpace_forgetRoot`: the diameter is a Borel measurable
  function of the rooted class.
* `TauCeti.RootedGHPSpace.lipschitzWith_height`: the height is `1`-Lipschitz; hence it is continuous
  and Borel measurable.
-/

public section

noncomputable section

open GromovHausdorff MeasureTheory

namespace TauCeti.RootedGHPSpace

/-- The height of a rooted class: the largest distance of a point to the root. It is computed on any
rooted space in the class by `TauCeti.RootedGHPSpace.height_toRootedGHPSpace`. -/
def height (p : RootedGHPSpace) : ℝ :=
  ⨆ x : p.Rep, dist p.root x

/-- The height of a class is the largest distance to the root in its chosen space. -/
theorem height_def (p : RootedGHPSpace) : p.height = ⨆ x : p.Rep, dist p.root x :=
  (rfl)

/-- The height of the class of `(X, x₀, μ)` is the largest distance of a point of `X` to `x₀`. It
does not depend on the measure `μ`. -/
@[simp]
theorem height_toRootedGHPSpace {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (x₀ : X) (μ : ProbabilityMeasure X) :
    (toRootedGHPSpace X x₀ μ).height = ⨆ x, dist x₀ x := by
  obtain ⟨e, -, he⟩ := exists_isometryEquiv_rep_toRootedGHPSpace x₀ μ
  rw [height_def, ← e.surjective.iSup_comp]
  simp only [← he, e.dist_eq]

/-- The height of a class is nonnegative. -/
theorem height_nonneg (p : RootedGHPSpace) : 0 ≤ p.height :=
  Real.iSup_nonneg fun _ ↦ dist_nonneg

/-- Every point is at distance at most the height from the root. -/
theorem dist_root_le_height (p : RootedGHPSpace) (x : p.Rep) : dist p.root x ≤ p.height :=
  le_ciSup (isCompact_range (continuous_const.dist continuous_id)).bddAbove x

/-- The diameter of the Gromov–Hausdorff class of a rooted class `p` is the diameter of the space
chosen in `p`. -/
theorem diam_toGHSpace_forgetRoot (p : RootedGHPSpace) :
    p.forgetRoot.toGHSpace.diam = Metric.diam (Set.univ : Set p.Rep) := by
  rw [forgetRoot_def, ProbabilityMeasure.toGHSpace_toGHPSpace, GHSpace.diam_toGHSpace]

/-- The height of a rooted class is at most its diameter. -/
theorem height_le_diam (p : RootedGHPSpace) : p.height ≤ p.forgetRoot.toGHSpace.diam := by
  rw [diam_toGHSpace_forgetRoot]
  exact ciSup_le fun _ ↦ Metric.dist_le_diam_of_mem (Bornology.IsBounded.all _) (Set.mem_univ _)
    (Set.mem_univ _)

/-- The diameter of a rooted class is at most twice its height. -/
theorem diam_le_two_mul_height (p : RootedGHPSpace) :
    p.forgetRoot.toGHSpace.diam ≤ 2 * p.height := by
  rw [diam_toGHSpace_forgetRoot]
  exact Metric.diam_le_of_subset_closedBall p.height_nonneg fun x _ ↦
    Metric.mem_closedBall'.2 (p.dist_root_le_height x)

/-- The height is the real number given by the largest extended distance to the root. -/
theorem height_eq_toReal_iSup_edist (p : RootedGHPSpace) :
    p.height = (⨆ x : p.Rep, edist p.root x).toReal := by
  rw [height_def, ENNReal.toReal_iSup fun x ↦ edist_ne_top _ x]
  simp only [dist_edist]

/-- The height is a `1`-Lipschitz function of the rooted class. -/
theorem lipschitzWith_height : LipschitzWith 1 height :=
  .of_le_add fun p q ↦ by
    have hq : ⨆ x : q.Rep, edist q.root x ≠ ⊤ :=
      Metric.isBounded_of_compactSpace.iSup_edist_ne_top Metric.isBounded_of_compactSpace
    have hd := rootedGHPEDist_ne_top (μ := (q.measure : Measure q.Rep))
      (ν := (p.measure : Measure p.Rep)) (by simp) q.root p.root
    have hdist : dist p q = (rootedGHPEDist (q.measure : Measure q.Rep)
        (p.measure : Measure p.Rep) q.root p.root).toReal := by
      rw [dist_comm, dist_def, rootedGHPDist_def]
    rw [height_eq_toReal_iSup_edist, height_eq_toReal_iSup_edist, hdist]
    exact ENNReal.toReal_le_add (iSup_edist_le_iSup_edist_add_rootedGHPEDist _ _ _ _) hq hd

/-- The height is a continuous function of the rooted class. -/
@[continuity, fun_prop]
theorem continuous_height : Continuous height :=
  lipschitzWith_height.continuous

/-- The height is a Borel measurable function of the rooted class. So the height of a random rooted
compact metric probability space is a random variable. -/
@[fun_prop]
theorem measurable_height : Measurable height :=
  continuous_height.measurable

/-- The diameter is a Borel measurable function of the rooted class. So the diameter of a random
rooted compact metric probability space is a random variable. -/
theorem measurable_diam_toGHSpace_forgetRoot :
    Measurable fun p : RootedGHPSpace ↦ p.forgetRoot.toGHSpace.diam :=
  Continuous.measurable (by fun_prop)

end TauCeti.RootedGHPSpace
