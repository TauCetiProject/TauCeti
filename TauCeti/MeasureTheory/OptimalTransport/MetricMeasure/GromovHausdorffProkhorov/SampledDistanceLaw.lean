/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Space
public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.SampledDistanceLaw
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Basic
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.GromovProkhorov

/-!
# Sampled distances on the Gromov–Hausdorff–Prokhorov space

Measured-isometric spaces give the same law to the distances between `k` independent points, so this
law is a function of the class `p : TauCeti.GHPSpace` of a compact metric probability space,
`TauCeti.GHPSpace.sampledDistanceLaw k p`. It is computed on any space in the class, and it changes
by at most `k` times the distance of the classes, in the Lévy–Prokhorov distance. In particular it
is continuous for weak convergence.

For a random space, one can first draw the class and then `k` independent points in it. If the class
is a continuous function of a random parameter whose laws converge weakly, the matrices of distances
obtained in this way converge in law: this is `Continuous.tendsto_integral_sampledDistanceLaw`,
stated with bounded continuous test functions.

The sampled laws of a class for all `k` do not determine it, since they ignore the points outside
the support of the measure.

## Main definitions

* `TauCeti.GHPSpace.sampledDistanceLaw k p`: the law of the matrix of distances between `k`
  independent points of a space in the class `p`.

## Main results

* `MeasureTheory.ProbabilityMeasure.sampledDistanceLaw_toGHPSpace`: its value on the class of a
  given space.
* `TauCeti.GHPSpace.levyProkhorovEDist_sampledDistanceLaw_le`: the Lipschitz bound.
* `TauCeti.GHPSpace.continuous_sampledDistanceLaw`: continuity.
* `Continuous.tendsto_integral_sampledDistanceLaw`: convergence in random spaces.

## References

* G. Miermont, *Tessellations of random maps of arbitrary genus*, Ann. Sci. Éc. Norm. Supér. 42
  (2009), 725--781; read in arXiv:0712.3688v2, §6.5, Lemma 13 and Proposition 10, pp. 43–44, for
  spaces marked by independent samples.
* A. Greven, P. Pfaffelhuber and A. Winter, *Convergence in distribution of random metric measure
  spaces (Λ-coalescent measure trees)*, Probab. Theory Related Fields 145 (2009), 285--322,
  Definition 2.7, for the distance matrix distribution.
* See also random-trees-lean v1.0.1, `BGW/MetricMeasure/SampledDistanceLaw.lean`, for the law on
  classes of compact spaces and its computation rule, and
  `BGW/MetricMeasure/SampledDistanceContinuity.lean`, for its continuity, proved there differently.
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology BoundedContinuousFunction

universe u

namespace TauCeti.GHPSpace

/-- The law of the matrix of distances between `k` independent points sampled from a compact metric
probability space in the class `p`. It does not depend on the space chosen in the class
(`MeasureTheory.ProbabilityMeasure.sampledDistanceLaw_toGHPSpace`). -/
def sampledDistanceLaw (k : ℕ) (p : GHPSpace) : ProbabilityMeasure (Fin k → Fin k → ℝ) :=
  p.measure.sampledDistanceLaw k

/-- The sampled distance law of a class is that of its chosen space. -/
theorem sampledDistanceLaw_def (k : ℕ) (p : GHPSpace) :
    p.sampledDistanceLaw k = p.measure.sampledDistanceLaw k :=
  (rfl)

/-- The sampled distance law of the class of `(X, μ)` is that of `(X, μ)`. -/
@[simp]
theorem _root_.MeasureTheory.ProbabilityMeasure.sampledDistanceLaw_toGHPSpace {X : Type u}
    [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    (μ : ProbabilityMeasure X) (k : ℕ) :
    (toGHPSpace X μ).sampledDistanceLaw k = μ.sampledDistanceLaw k :=
  (sampledDistanceLaw_def k _).trans <|
    μ.areMeasuredIsometric_measure_toGHPSpace.sampledDistanceLaw_eq k

/-- In the Lévy–Prokhorov distance, the law of the distances between `k` sampled points changes by
at most `k` times the Gromov–Hausdorff–Prokhorov distance of the classes. -/
theorem levyProkhorovEDist_sampledDistanceLaw_le (k : ℕ) (p q : GHPSpace) :
    levyProkhorovEDist (p.sampledDistanceLaw k : Measure (Fin k → Fin k → ℝ))
      (q.sampledDistanceLaw k) ≤ k * edist p q := by
  rw [sampledDistanceLaw_def, sampledDistanceLaw_def]
  refine (p.measure.levyProkhorovEDist_sampledDistanceLaw_le k q.measure).trans ?_
  gcongr
  exact p.gromovProkhorovEDist_measure_le_edist q

/-- The law of the distances between `k` sampled points is a continuous function of the class, for
weak convergence of laws. -/
@[fun_prop]
theorem continuous_sampledDistanceLaw (k : ℕ) : Continuous (sampledDistanceLaw k) := by
  simp only [continuous_iff_continuousAt, ContinuousAt, sampledDistanceLaw_def]
  refine fun p ↦ ProbabilityMeasure.tendsto_sampledDistanceLaw_of_tendsto_ghpEDist
    (fun q : GHPSpace ↦ q.measure) p.measure ?_ k
  simpa only [edist_def, id_eq] using tendsto_iff_edist_tendsto_0.1 (tendsto_id (x := 𝓝 p))

/-- **Convergence of sampled distances in random spaces.** Let the class `p s` depend continuously
on a parameter `s`, and let laws `P i` of the parameter converge weakly to `P₀`. Draw `s` at random
and then `k` independent points in a space of the class `p s`. The expectation of every bounded
continuous function of the matrix of their distances converges. If `S` is the class space itself,
with a σ-algebra for which open sets are measurable, and `p = id`, the parameter is a random
class. -/
theorem _root_.Continuous.tendsto_integral_sampledDistanceLaw {S ι E : Type*} [TopologicalSpace S]
    [MeasurableSpace S] [OpensMeasurableSpace S] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopologyEither S E] {p : S → GHPSpace} (hp : Continuous p)
    {l : Filter ι} {P : ι → ProbabilityMeasure S} {P₀ : ProbabilityMeasure S}
    (hP : Tendsto P l (𝓝 P₀)) (k : ℕ) (g : (Fin k → Fin k → ℝ) →ᵇ E) :
    Tendsto (fun i ↦ ∫ s, ∫ M, g M ∂((p s).sampledDistanceLaw k : Measure (Fin k → Fin k → ℝ))
        ∂(P i : Measure S)) l
      (𝓝 (∫ s, ∫ M, g M ∂((p s).sampledDistanceLaw k : Measure (Fin k → Fin k → ℝ))
        ∂(P₀ : Measure S))) :=
  ((((continuous_sampledDistanceLaw k).comp hp).continuous_integral_integral g).tendsto P₀).comp hP

end TauCeti.GHPSpace
