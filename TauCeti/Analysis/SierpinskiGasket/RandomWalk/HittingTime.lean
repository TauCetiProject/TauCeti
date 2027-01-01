/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.RandomWalk.Crossing.Time
import TauCeti.Analysis.SierpinskiGasket.Resistance
import TauCeti.Analysis.SierpinskiGasket.Symmetry.Basic
import TauCeti.Combinatorics.ElectricalNetwork.CommuteTime
import TauCeti.Probability.Independence.ConvolutionPower
import TauCeti.Probability.MarkovChain.GeometricEntrance
import TauCeti.Topology.UnitInterval.Half

/-!
# Hitting times of the corners of the Sierpiński gasket

The walk of `levelNetwork n` is the simple random walk on the level-`n` graph of the Sierpiński
gasket, because every edge has the same conductance. This file studies its hitting times between the
corners `p₀, p₁, p₂`. Their means are:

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

The law of the time from one corner to another is that of a random sum of crossing times
(`map_hittingAfter_cornerVertex`, `identDistrib_hittingAfter_cornerVertex_sum`). On the triangle
every step reaches the target with probability `1/2`, so the time `N` that the walk needs there has
`ℙ(N = c) = 2^(-c)` for `c ≥ 1` (`map_hittingAfter_cornerVertex_zero`). On the level-`n` graph each
of these `N` steps takes an independent time with the law of the crossing time of that graph. This
agrees with the means above: `N` has mean `2` and the crossing time has mean `5^n`.

## References

* M. T. Barlow, *Diffusions on fractals*, Lectures on probability theory and statistics
  (Saint-Flour, 1995), Lecture Notes in Math. 1690, Springer, 1998, §2.
* A. K. Chandra, P. Raghavan, W. L. Ruzzo, R. Smolensky and P. Tiwari, The electrical resistance
  of a graph captures its commute and cover times, *Computational Complexity* 6 (1996/97),
  312–340.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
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
    (fun x ↦ (levelNetwork n).map_walk_equiv e (hcond x))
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
  have hfin := (levelNetwork n).meanHittingTime_walk_ne_top_of_forall_reachable
    (B := {cornerVertex n j, cornerVertex n k}) (fun x ↦ ⟨cornerVertex n j, by simp,
      (connected_levelNetwork n).preconnected x _⟩) (cornerVertex n i)
  rw [← ENNReal.toReal_eq_toReal_iff' hfin (by simp)]
  simp only [ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  exact mul_left_cancel₀ (mul_pos four_pos h5).ne' (by linear_combination h)

/-! ### The law of the hitting time of a corner -/

/-- On the triangle, the time that the walk started at a corner needs to reach another given corner
is geometric on `{1, 2, …}` with success probability `1/2`: every step from a corner other than the
target reaches the target with probability `1/2`. -/
theorem map_hittingAfter_cornerVertex_zero {i j : Fin 3} (hij : i ≠ j) :
    (walkLaw 0 (cornerVertex 0 i)).map (Function.hittingAfter · {cornerVertex 0 j} 0) =
      ((geometricMeasure unitInterval.half).map (· + 1)).map (Nat.cast : ℕ → WithTop ℕ) := by
  have hstart : Measure.dirac (cornerVertex 0 i) {cornerVertex 0 j} = 0 := by
    simpa [Subtype.ext_iff] using corner_injective.ne hij
  have hstep (y : ↥(vertices 0)) (hy : y ∉ ({cornerVertex 0 j} : Set ↥(vertices 0))) :
      (levelNetwork 0).walk y {cornerVertex 0 j} = ENNReal.ofReal unitInterval.half := by
    obtain ⟨k, hk⟩ := mem_vertices_zero.1 y.property
    have hkj : k ≠ j := by
      rintro rfl
      exact hy (Subtype.ext (by simp [hk]))
    rw [levelNetwork_walk_apply_singleton, ite_eq_left, ← hk, card_neighbors_corner]
    · simp
    · rw [← mem_neighbors, ← hk, neighbors_zero_corner, coe_cornerVertex]
      fin_cases k <;> fin_cases j <;> simp at hkj ⊢
  rw [walkLaw_def, (Measure.hasLaw_hittingAfter_zero_geometricMeasure _
    (measurableSet_singleton _) unitInterval.half_ne_zero hstart hstep).map_eq,
    Measure.map_map .of_discrete .of_discrete]
  simp only [Function.comp_def]

/-- **The law of the hitting time of a corner.** The time that the simple random walk on the
level-`n` graph started at a corner needs to reach another given corner has the law of a sum of `N`
independent crossing times, with `N` independent of them and `ℙ(N = c) = 2^(-c)` for `c ≥ 1`. In
particular it is almost surely finite. The crossing time of the level-`n` graph enters through its
law, generation `n` of a Galton–Watson process (`map_crossingTime`);
`identDistrib_hittingAfter_cornerVertex_sum` is the statement for random variables. -/
theorem map_hittingAfter_cornerVertex (n : ℕ) {i j : Fin 3} (hij : i ≠ j) :
    (walkLaw n (cornerVertex n i)).map (Function.hittingAfter · {cornerVertex n j} 0) =
      (((geometricMeasure unitInterval.half).map (· + 1)).bind
        ((crossingLaw.gwKernel ^ n) 1).convolutionPower).map (Nat.cast : ℕ → WithTop ℕ) := by
  have hset (k : ℕ) :
      ({cornerVertex k j} : Set ↥(vertices k)) = Subtype.val ⁻¹' {corner j} := by
    ext y
    simp [Subtype.ext_iff]
  rw [hset]
  exact map_hittingAfter_preimage_of_le n.zero_le (by simp) (by simp)
    (hset 0 ▸ map_hittingAfter_cornerVertex_zero hij)

/-- **The hitting time of a corner is a random sum of crossing times.** Let `T 0, T 1, …` be
independent copies of the crossing time of the level-`n` graph for the walk started at `p₀`, and let
`N` be independent of them with `ℙ(N = c) = 2^(-c)` for `c ≥ 1`, that is, one more than a geometric
variable of parameter `1/2`. The time that the walk started at a corner needs to reach another given
corner has the law of `T 0 + ⋯ + T (N - 1)`. -/
theorem identDistrib_hittingAfter_cornerVertex_sum (n : ℕ) {i j : Fin 3} (hij : i ≠ j)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → WithTop ℕ} {N : Ω → ℕ}
    (hT : ∀ k, IdentDistrib (T k) (crossingTime n) P (walkLaw n (cornerVertex n 0)))
    (hindep : iIndepFun T P)
    (hN : HasLaw N ((geometricMeasure unitInterval.half).map (· + 1)) P)
    (hNT : IndepFun N (fun ω k ↦ T k ω) P) :
    IdentDistrib (Function.hittingAfter · {cornerVertex n j} 0)
      (fun ω ↦ ∑ k ∈ Finset.range (N ω), T k ω) (walkLaw n (cornerVertex n i)) P := by
  have hsum := hindep.hasLaw_sum_range_bind (fun k ↦ (hT k).symm.hasLaw
    ⟨(measurable_crossingTime n).aemeasurable, map_crossingTime n⟩) hN hNT
  refine HasLaw.identDistrib ⟨?_, ?_⟩ hsum
  · exact (measurable_hittingAfter_coord (measurableSet_singleton _) 0).aemeasurable
  · rw [map_hittingAfter_cornerVertex n hij, Measure.map_bind
      (measurable_of_countable _).aemeasurable (Measurable.of_discrete).aemeasurable]
    congr 1 with c : 1
    exact Measure.map_convolutionPower _ (Nat.castAddMonoidHom (WithTop ℕ)) .of_discrete c

end TauCeti.SierpinskiGasket
