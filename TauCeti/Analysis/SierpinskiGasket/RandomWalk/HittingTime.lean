/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Analysis.SierpinskiGasket.Network
public import TauCeti.Combinatorics.ElectricalNetwork.RandomWalk
public import TauCeti.Probability.MarkovChain.MeanHittingTime.Basic
import TauCeti.Analysis.SierpinskiGasket.Neighbors
import TauCeti.Analysis.SierpinskiGasket.Resistance
import TauCeti.Analysis.SierpinskiGasket.Symmetry.Basic
import TauCeti.Combinatorics.ElectricalNetwork.CommuteTime

/-!
# Hitting times of the corners of the Sierpiński gasket

The walk of `levelNetwork n` is the simple random walk on the level-`n` graph of the Sierpiński
gasket, because every edge has the same conductance. This file computes its mean hitting times
between the corners `p₀, p₁, p₂`:

* the mean time to go from one corner to another and back is `4 · 5^n`
  (`meanHittingTime_cornerVertex_add_meanHittingTime_cornerVertex`);
* the mean time to go from one corner to another is `2 · 5^n` (`meanHittingTime_cornerVertex`);
* the mean time to go from one corner to either of the two others is `5^n`
  (`meanHittingTime_cornerVertex_pair`).

So one more level, which halves the lengths of the edges, multiplies these times by `5`, not by `4`
as for the walk on a segment.

The first statement is the commute time identity: the total weight of the network is `6 · 5^n`, and
the effective resistance between two corners is `2/3` at every level. The reflection exchanging the
two corners is an automorphism of the network, so the two directions take the same mean time. The
last statement is the formula for the mean hitting time of a pair of states in terms of those of its
members.

## References

* M. T. Barlow, *Diffusions on fractals*, Lectures on probability theory and statistics
  (Saint-Flour, 1995), Lecture Notes in Math. 1690, Springer, 1998, §2.
* A. K. Chandra, P. Raghavan, W. L. Ruzzo, R. Smolensky and P. Tiwari, The electrical resistance
  of a graph captures its commute and cover times, *Computational Complexity* 6 (1996/97),
  312–340.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.SierpinskiGasket

/-- **The commute time between two corners** of the level-`n` graph is `4 · 5^n`. -/
theorem meanHittingTime_cornerVertex_add_meanHittingTime_cornerVertex (n : ℕ) {i j : Fin 3}
    (hij : i ≠ j) :
    (levelNetwork n).walk.meanHittingTime (Measure.dirac (cornerVertex n i)) {cornerVertex n j} +
        (levelNetwork n).walk.meanHittingTime (Measure.dirac (cornerVertex n j))
          {cornerVertex n i} = 4 * 5 ^ n := by
  classical
  rw [ElectricalNetwork.meanHittingTime_add_meanHittingTime _
      (connected_levelNetwork n).preconnected, totalWeight_levelNetwork,
    effResistance_levelNetwork_corner n hij,
    show (6 * 5 ^ n * (2 / 3) : ℝ) = ((4 * 5 ^ n : ℕ) : ℝ) by push_cast; ring,
    ENNReal.ofReal_natCast]
  simp

/-- The mean hitting times between two corners are symmetric, by the reflection exchanging them. -/
private theorem meanHittingTime_cornerVertex_comm (n : ℕ) (i j : Fin 3) :
    (levelNetwork n).walk.meanHittingTime (Measure.dirac (cornerVertex n i)) {cornerVertex n j} =
      (levelNetwork n).walk.meanHittingTime (Measure.dirac (cornerVertex n j))
        {cornerVertex n i} := by
  let σ := EuclideanGeometry.reflection (AffineSubspace.perpBisector (corner i) (corner j))
  have hσ (k : Fin 3) : σ.toAffineEquiv.toAffineMap (corner k) = corner (Equiv.swap i j k) :=
    reflection_perpBisector_corner i j k
  have hV (x : Plane) : x ∈ vertices n ↔ σ x ∈ vertices n := by
    simpa using (σ.injective.mem_set_image (s := (vertices n : Set Plane)) (a := x)).symm.trans
      (Set.ext_iff.1 (image_vertices_of_corner hσ n) (σ x))
  have hE (x y : Plane) : s(σ x, σ y) ∈ edges n ↔ s(x, y) ∈ edges n := by
    simpa using (Set.ext_iff.1 (image_edges_of_corner hσ n) (Sym2.map σ s(x, y))).symm.trans
      ((Sym2.map.injective σ.injective).mem_set_image (s := (edges n : Set (Sym2 Plane))))
  let e : ↥(vertices n) ≃ ↥(vertices n) := σ.toEquiv.subtypeEquiv hV
  have he (x : ↥(vertices n)) : (e x : Plane) = σ x := rfl
  have hcond (x y : ↥(vertices n)) :
      (levelNetwork n).cond (e x) (e y) = (levelNetwork n).cond x y := by
    simp only [levelNetwork_cond, he, hE]
  have hei : e (cornerVertex n i) = cornerVertex n j := by
    simpa [Subtype.ext_iff, he] using hσ i
  have hej : e (cornerVertex n j) = cornerVertex n i := by
    simpa [Subtype.ext_iff, he] using hσ j
  have hpre : e ⁻¹' {cornerVertex n i} = {cornerVertex n j} := by
    rw [← hej, ← Set.image_singleton, e.preimage_image]
  have h := Kernel.meanHittingTime_preimage_of_map_apply (f := e) .of_discrete
    (fun x ↦ ElectricalNetwork.map_walk_equiv e (hcond x))
    (measurableSet_singleton (cornerVertex n i)) (Measure.dirac (cornerVertex n i))
  rwa [Measure.map_dirac' (.of_discrete : Measurable e), hei, hpre] at h

/-- **Hitting times between corners.** The simple random walk on the level-`n` graph started at a
corner takes `2 · 5^n` steps on average to reach another given corner. -/
theorem meanHittingTime_cornerVertex (n : ℕ) {i j : Fin 3} (hij : i ≠ j) :
    (levelNetwork n).walk.meanHittingTime (Measure.dirac (cornerVertex n i)) {cornerVertex n j} =
      2 * 5 ^ n := by
  have h := meanHittingTime_cornerVertex_add_meanHittingTime_cornerVertex n hij
  rw [← meanHittingTime_cornerVertex_comm n i j, ← two_mul,
    show (4 * 5 ^ n : ℝ≥0∞) = 2 * (2 * 5 ^ n) by ring] at h
  exact (ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top).1 h

/-- **The mean crossing time.** The simple random walk on the level-`n` graph started at a corner
takes `5^n` steps on average to reach either of the two other corners. -/
theorem meanHittingTime_cornerVertex_pair (n : ℕ) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) :
    (levelNetwork n).walk.meanHittingTime (Measure.dirac (cornerVertex n i))
      {cornerVertex n j, cornerVertex n k} = 5 ^ n := by
  have hreach (b x : ↥(vertices n)) : ∃ l : ℕ, 0 < ((levelNetwork n).walk ^ l) x {b} :=
    (Kernel.reaches_def x b).1 ((levelNetwork n).reaches_walk_of_reachable
      ((connected_levelNetwork n).preconnected x b)
      (ElectricalNetwork.isLocallyFiniteNetwork_of_finite _).tsum_ofReal_cond_ne_top)
  have h := Kernel.add_mul_toReal_meanHittingTime_dirac_pair (hreach (cornerVertex n j))
    (hreach (cornerVertex n k)) (cornerVertex n i)
  simp only [meanHittingTime_cornerVertex n hij, meanHittingTime_cornerVertex n hik,
    meanHittingTime_cornerVertex n hjk, meanHittingTime_cornerVertex n hjk.symm,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat] at h
  have h5 : (0 : ℝ) < 5 ^ n := by positivity
  have hfin := Kernel.meanHittingTime_dirac_ne_top (κ := (levelNetwork n).walk)
    (A := {cornerVertex n j, cornerVertex n k}) (fun x ↦ (hreach (cornerVertex n j) x).imp
      fun l hl ↦ hl.trans_le (measure_mono (by simp))) (cornerVertex n i)
  rw [← ENNReal.toReal_eq_toReal_iff' hfin (by simp)]
  simp only [ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  exact mul_left_cancel₀ (mul_pos four_pos h5).ne' (by linear_combination h)

end TauCeti.SierpinskiGasket
