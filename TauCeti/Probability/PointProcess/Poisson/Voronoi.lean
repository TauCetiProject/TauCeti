/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import TauCeti.Analysis.SpecialFunctions.Exp.Negative
public import TauCeti.Geometry.Euclidean.Voronoi.Flower
public import TauCeti.Geometry.Euclidean.Voronoi.Tessellation
public import TauCeti.Probability.PointProcess.Poisson.Laplace
import TauCeti.Probability.PointProcess.Poisson.ConvexHull
import TauCeti.Probability.PointProcess.Poisson.IntegerValued

/-!
# The Poisson–Voronoi tessellation and its containment probabilities

Let `N` be a Poisson random measure on a nontrivial finite-dimensional real inner product space
`E` whose intensity is an additive Haar measure, for instance `γ` times Lebesgue measure with
`γ > 0`. Almost surely its atoms form a closed discrete set whose convex hull is the whole space,
so by the Voronoi tessellation theorem their Voronoi cells form a tessellation of `E`, face to
face (`TauCeti.isFaceToFace_voronoiTess`), in which every cell is the cell of exactly one atom.

Let `N` be a Poisson random measure on a normed group `E` with σ-finite intensity `Λ`, and
consider the Voronoi tessellation of its atoms together with the origin. A set `K` lies in the
Voronoi cell of the origin exactly when no atom of `N` lies in the Voronoi flower
`D(K) = ⋃_{x ∈ K} B°(x, ‖x‖)` of `K`, so by the void probability of a Poisson random measure this
happens with probability `exp(-Λ(D(K)))`. No compactness of `K` is needed; when `Λ(D(K)) = ∞` the
probability is `0`.

For the intensity `γ μ` with `γ ≥ 0` and a σ-finite measure `μ`, a set `K` with `μ(D(K)) < ∞`,
for instance a bounded set when `μ` is finite on compact sets of a proper space, lies in the cell
of the origin with probability `exp(-γ μ(D(K)))`. In a nontrivial
finite-dimensional real inner product space with Lebesgue measure, the flower of the closed ball
`B(0, r)`, `r ≥ 0`, is the punctured open ball of radius `2r`, and the inball probability is
`exp(-γ κ_d (2r)^d)` with `κ_d = π^{d/2} / Γ(d/2 + 1)` the volume of the unit ball.

## Main results

* `TauCeti.Probability.IsPoissonRandomMeasure.ae_isTessellation_voronoiTess`: for an additive
  Haar intensity, the Voronoi cells of the atoms almost surely form a tessellation.
* `TauCeti.Probability.IsPoissonRandomMeasure.ae_bijOn_voronoiCellNC`: almost surely, taking the
  Voronoi cell is a bijection from the atoms onto the cells of this tessellation.
* `TauCeti.Probability.IsPoissonRandomMeasure.measure_setOf_subset_voronoiCellSet`: `K` lies in
  the Voronoi cell of the origin with probability `exp(-Λ(D(K)))`.
* `TauCeti.poissonVoronoi_containment`: for the intensity `γ μ`, a set `K` with `μ(D(K)) < ∞`
  lies in the cell of the origin with probability `exp(-γ μ(D(K)))`.
* `TauCeti.poissonVoronoi_inball`: the inball probability `exp(-γ κ_d (2r)^d)`.

## References

* R. Schneider, W. Weil, *Stochastic and Integral Geometry*, Springer, 2008, Theorem 10.2.2,
  p. 472.
* D. Coupier (ed.), *Stochastic Geometry: Modern Research Frontiers*, Lecture Notes in
  Mathematics 2237, Springer, 2019, Chapter 1 (P. Calka, *Some classical problems in random
  geometry*), §1.3.4.3, pp. 18–19.
* W. S. Kendall, I. Molchanov (eds.), *New Perspectives in Stochastic Geometry*, Oxford
  University Press, 2010, Chapter 5 (P. Calka, *Tessellations*), §5.1.2.4, p. 149.
-/

public section

noncomputable section

open MeasureTheory Metric Set TauCeti.Probability Module
open scoped ENNReal NNReal

namespace TauCeti

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}

namespace Probability

section Tessellation

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {N : Ω → Measure E} {Λ : Measure E} [Λ.IsAddHaarMeasure]

/-- **The Poisson–Voronoi tessellation.** In a nontrivial finite-dimensional real inner product
space, for a Poisson random measure whose intensity is an additive Haar measure, for instance
`ENNReal.ofReal γ • volume` with `γ > 0` (`MeasureTheory.Measure.IsAddHaarMeasure.smul`), the
Voronoi cells of the atoms almost surely form a tessellation; it is face to face by
`TauCeti.isFaceToFace_voronoiTess`. -/
theorem IsPoissonRandomMeasure.ae_isTessellation_voronoiTess [Nontrivial E]
    (h : IsPoissonRandomMeasure P N Λ) :
    ∀ᵐ ω ∂P, IsTessellation (voronoiTess (N ω).positiveSingletons) := by
  filter_upwards [h.ae_isClosed_positiveSingletons, h.ae_isDiscrete_positiveSingletons,
    h.ae_convexHull_positiveSingletons_eq_univ] with ω hc hd hconv
  exact isTessellation_voronoiTess hd hc hconv

/-- **One cell per point.** In a finite-dimensional real inner product space, for a Poisson random
measure whose intensity is an additive Haar measure, almost surely every Voronoi cell of an atom is
compact, so that taking the Voronoi cell is a bijection from the atoms onto the cells of the
Poisson–Voronoi tessellation. -/
theorem IsPoissonRandomMeasure.ae_bijOn_voronoiCellNC (h : IsPoissonRandomMeasure P N Λ) :
    ∀ᵐ ω ∂P, BijOn (voronoiCellNC (N ω).positiveSingletons) (N ω).positiveSingletons
      (voronoiTess (N ω).positiveSingletons) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- In the zero space every set is compact.
    exact .of_forall fun ω ↦ bijOn_voronoiCellNC fun x _ ↦ (subsingleton_of_subsingleton).isCompact
  · -- Otherwise the atoms almost surely have the whole space as convex hull.
    filter_upwards [h.ae_convexHull_positiveSingletons_eq_univ] with ω hconv
    exact bijOn_voronoiCellNC fun x _ ↦ isCompact_voronoiCellSet (by simp [hconv])

end Tessellation

/-- **Containment in the cell of the origin.** On a standard Borel normed group, for a Poisson
random measure `N` with σ-finite intensity `Λ` and any set `K`, the probability that `K` lies in
the Voronoi cell of the origin with respect to the atoms of `N` together with the origin is
`exp(-Λ(D(K)))`, where `D(K)` is the Voronoi flower of `K`. -/
theorem IsPoissonRandomMeasure.measure_setOf_subset_voronoiCellSet [SeminormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [StandardBorelSpace E] {N : Ω → Measure E}
    {Λ : Measure E} [SigmaFinite Λ] (h : IsPoissonRandomMeasure P N Λ) (K : Set E) :
    P {ω | K ⊆ voronoiCellSet (insert 0 (N ω).positiveSingletons) 0} =
      ENNReal.expNeg (Λ (voronoiFlower K)) := by
  simp_rw [subset_voronoiCellSet_insert_zero_iff_disjoint]
  exact h.measure_setOf_disjoint_positiveSingletons (isOpen_voronoiFlower K).measurableSet

end Probability

/-- **Poisson–Voronoi containment.** Let `μ` be a σ-finite measure on a standard Borel normed
group and `N` a Poisson random measure with intensity `γ μ`, `γ ≥ 0`. A set `K` whose Voronoi flower
`D(K)` has finite `μ`-measure lies in the Voronoi cell of the origin with respect to the atoms of
`N` together with the origin with probability `exp(-γ μ(D(K)))`. In a proper space with `μ` finite
on compact sets, every bounded `K` qualifies, by `isBounded_voronoiFlower`. -/
theorem poissonVoronoi_containment [SeminormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [StandardBorelSpace E] {μ : Measure E} [SigmaFinite μ]
    {N : Ω → Measure E} {γ : ℝ} (hγ : 0 ≤ γ)
    (hN : IsPoissonRandomMeasure P N (ENNReal.ofReal γ • μ)) {K : Set E}
    (hK : μ (voronoiFlower K) ≠ ∞) :
    P {ω | K ⊆ voronoiCellSet (insert 0 (N ω).positiveSingletons) 0} =
      ENNReal.ofReal (Real.exp (-(γ * μ.real (voronoiFlower K)))) := by
  have : SigmaFinite (ENNReal.ofReal γ • μ) := SMul.sigmaFinite γ.toNNReal
  lift μ (voronoiFlower K) to ℝ≥0 using hK with m hm
  rw [hN.measure_setOf_subset_voronoiCellSet, smul_apply, ← hm, smul_eq_mul,
    ENNReal.ofReal_eq_coe_nnreal hγ, ← ENNReal.coe_mul, ENNReal.expNeg_coe, measureReal_def,
    ← hm, ENNReal.coe_toReal, NNReal.coe_mul, NNReal.coe_mk, ENNReal.ofNNReal_toNNReal]

/-- **Poisson–Voronoi inball.** In a nontrivial finite-dimensional real inner product space `E`
of dimension `d` with Lebesgue measure, let `N` be a Poisson random measure with intensity
`γ · volume`, `γ ≥ 0`. For `r ≥ 0` the closed ball `B(0, r)` lies in the Voronoi cell of the
origin with respect to the atoms of `N` together with the origin with probability
`exp(-γ κ_d (2r)^d)`, where `κ_d = √π^d / Γ(d/2 + 1)` is the volume of the unit ball. -/
theorem poissonVoronoi_inball [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {N : Ω → Measure E} {γ : ℝ} (hγ : 0 ≤ γ)
    (hN : IsPoissonRandomMeasure P N (ENNReal.ofReal γ • volume)) {r : ℝ} (hr : 0 ≤ r) :
    P {ω | closedBall 0 r ⊆ voronoiCellSet (insert 0 (N ω).positiveSingletons) 0} =
      ENNReal.ofReal (Real.exp (-(γ * ((2 * r) ^ finrank ℝ E *
        (√Real.pi ^ finrank ℝ E / Real.Gamma (finrank ℝ E / 2 + 1)))))) := by
  rw [poissonVoronoi_containment hγ hN
    (isBounded_voronoiFlower isBounded_closedBall).measure_lt_top.ne, measureReal_def,
    measure_voronoiFlower_closedBall (measure_singleton 0), InnerProductSpace.volume_ball,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)]

end TauCeti
