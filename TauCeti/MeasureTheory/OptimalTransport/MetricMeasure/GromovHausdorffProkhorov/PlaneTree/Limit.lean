/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.Combinatorics.Tree.Plane.SimplyGenerated.Basic
public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.PlaneTree
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.Slutsky

/-!
# Scaling limits of random plane trees from those of their contours

Let `T i` be random plane trees and let `a i ≥ 0` be edge lengths that tend to `0`. If the contour
functions multiplied by `a i` converge in distribution to a random continuous function `Z`, for the
uniform norm, then the trees with edges of length `a i`, their roots and the uniform probability
measures on their vertices converge in distribution to the real tree coded by `Z`, with its root and
its mass measure, in the rooted Gromov–Hausdorff–Prokhorov space.

This is how a limit theorem for contour functions of random plane trees gives a limit theorem for
the trees themselves. For Bienaymé–Galton–Watson trees conditioned to have `n` vertices, with a
critical offspring law of finite variance `σ² > 0` and span `1`, and edges of length `1 / √n`, the
contour functions converge to `2 / σ` times the Vervaat transform of a Brownian bridge, which is a
normalized Brownian excursion by Vervaat's theorem, and the limit of the trees is the Brownian
continuum random tree with distances divided by `σ` (Aldous). The convergence of the contour
functions is a hypothesis here; for these conditioned trees it is proved in
`TauCeti.Probability.GaltonWatson.JointLimit`, and Aldous's theorem is deduced from it in
`TauCeti.Probability.GaltonWatson.ContinuumRandomTree`.

The proof is that of Le Gall and Miermont: the class of the coded tree is a continuous function of
the coding function (`TauCeti.continuous_codedTreeClass`), and the plane tree with edges of length
`a` is at distance at most `2 a` from the tree coded by `a` times its contour function
(`TauCeti.dist_scaledTreeClass_codedTreeClass_le`).

## Main results

* `MeasureTheory.TendstoInDistribution.scaledTreeClass`: the passage to the limit for random plane
  trees on arbitrary probability spaces.
* `TauCeti.tendsto_integral_scaledTreeClass`: the passage to the limit for measures on plane trees,
  which need not be probability measures.

## References

* D. Aldous, *The continuum random tree III*, Ann. Probab. 21 (1993), 248–289, Theorem 23, p. 280.
* J.-F. Le Gall and G. Miermont, *Scaling limits of random trees and planar maps*, Clay
  Mathematics Proceedings 15 (2012), arXiv:1101.4856v2, Theorem 3.9 and its proof, p. 21, for
  uniform plane trees and the pointed Gromov–Hausdorff distance.
* I. Kortchemski, *random-trees-lean* v1.0.1, github.com/igor-kortchemski/random-trees-lean,
  module `BGW.ContinuumTrees.ContourLawConvergence`, theorem
  `FiniteTree.tendsto_rooted_laws_of_contour`: an earlier formalization of this passage to the
  limit.
-/

public section

open Filter MeasureTheory TauCeti unitInterval
open scoped BoundedContinuousFunction Topology

/-- If the edge lengths `a i` are eventually nonnegative and tend to `0`, the distance between the
class of the tree `T i` with edges of length `|a i|` and the class of the tree coded by `a i` times
its contour function tends to `0` in probability, under any measures. -/
private theorem tendstoInProbability_dist_scaledTreeClass_codedTreeClass {ι α : Type*}
    {Ω : ι → Type*} {_ : ∀ i, MeasurableSpace (Ω i)} {μ : ∀ i, Measure (Ω i)} {l : Filter ι}
    (T : ∀ i, Ω i → PlaneTree α) {a : ι → ℝ} (ha : ∀ᶠ i in l, 0 ≤ a i) (ha0 : Tendsto a l (𝓝 0)) :
    TendstoInProbability μ (fun i ω ↦ dist (TauCeti.scaledTreeClass (T i ω) (a i))
      (codedTreeClass (a i • (T i ω).contourFunction))) l 0 := by
  refine tendstoInProbability_iff_dist.2 fun ε hε ↦ tendsto_const_nhds.congr' ?_
  filter_upwards [ha, ha0.eventually_lt_const (half_pos hε)] with i hi hiε
  have hlt (ω : Ω i) : ¬ ε ≤ dist (TauCeti.scaledTreeClass (T i ω) (a i))
      (codedTreeClass (a i • (T i ω).contourFunction)) :=
    not_le.2 ((dist_scaledTreeClass_codedTreeClass_le (T i ω) hi).trans_lt (by linarith))
  simp [hlt]

/-- **Scaling limits of random plane trees from those of their contours.** Let `T i` be random plane
trees and `a i` edge lengths, eventually nonnegative, that tend to `0` along a filter. If the
contour functions multiplied by `a i` converge in distribution to `Z`, the classes of the trees with
edges of length `|a i|`, their roots and the uniform measures on their vertices converge in
distribution to the class of the tree coded by `Z`, in the rooted Gromov–Hausdorff–Prokhorov space.
These classes are assumed to be almost everywhere measurable (`hT`); the trees themselves need not
be. -/
theorem MeasureTheory.TendstoInDistribution.scaledTreeClass {ι α Ω' : Type*} {Ω : ι → Type*}
    {_ : ∀ i, MeasurableSpace (Ω i)} {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {_ : MeasurableSpace Ω'} {P : Measure Ω'} [IsProbabilityMeasure P] {l : Filter ι}
    {T : ∀ i, Ω i → PlaneTree α} {a : ι → ℝ} {Z : Ω' → C(I, ℝ)}
    (h : TendstoInDistribution (fun i ω ↦ a i • (T i ω).contourFunction) l Z μ P)
    (hT : ∀ i, AEMeasurable (fun ω ↦ TauCeti.scaledTreeClass (T i ω) (a i)) (μ i))
    (ha : ∀ᶠ i in l, 0 ≤ a i) (ha0 : Tendsto a l (𝓝 0)) :
    TendstoInDistribution (fun i ω ↦ TauCeti.scaledTreeClass (T i ω) (a i)) l
      (fun ω ↦ codedTreeClass (Z ω)) μ P :=
  (h.continuous_comp continuous_codedTreeClass).of_tendstoInProbability_dist hT
    (tendstoInProbability_dist_scaledTreeClass_codedTreeClass T ha ha0)

namespace TauCeti

/-- **Scaling limits of plane trees from those of their contours, for measures on plane trees.** Let
`ρ i` be measures on plane trees and `a i` edge lengths, eventually nonnegative, that tend to `0`
along a filter, and let `Z` be almost everywhere measurable for a finite nonzero measure `P`. If,
under `ρ i`, the contour function multiplied by `a i` converges in distribution to `Z`, the class of
the tree with edges of length `|a i|`, its root and the uniform measure on its vertices converges in
distribution to the class of the tree coded by `Z`, in the rooted Gromov–Hausdorff–Prokhorov
space.

Both convergences are stated for the integrals of bounded continuous functions, and the `ρ i` need
not be probability measures. For instance the law of a Bienaymé–Galton–Watson tree conditioned to
have `n` vertices is the zero measure when the tree has `n` vertices with probability `0`. The
hypothesis `h`, applied to the constant function `1`, implies that the real numbers
`(ρ i).real univ` tend to the total mass of `P`. -/
theorem tendsto_integral_scaledTreeClass {ι Ω : Type*} {_ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] [NeZero P] {l : Filter ι} {ρ : ι → Measure (PlaneTree Unit)} {a : ι → ℝ}
    {Z : Ω → C(I, ℝ)}
    (h : ∀ F : C(I, ℝ) →ᵇ ℝ, Tendsto (fun i ↦ ∫ t, F (a i • t.contourFunction) ∂ρ i) l
      (𝓝 (∫ ω, F (Z ω) ∂P)))
    (hZ : AEMeasurable Z P) (ha : ∀ᶠ i in l, 0 ≤ a i) (ha0 : Tendsto a l (𝓝 0))
    (F : RootedGHPSpace →ᵇ ℝ) :
    Tendsto (fun i ↦ ∫ t, F (scaledTreeClass t (a i)) ∂ρ i) l
      (𝓝 (∫ ω, F (codedTreeClass (Z ω)) ∂P)) :=
  tendsto_integral_of_tendstoInProbability_dist
    (X := fun i t ↦ codedTreeClass (a i • t.contourFunction))
    (fun _ ↦ measurable_from_top.aemeasurable) (fun _ ↦ measurable_from_top.aemeasurable)
    (measurable_codedTreeClass.comp_aemeasurable hZ)
    (fun G ↦ h (G.compContinuous ⟨codedTreeClass, continuous_codedTreeClass⟩))
    (tendstoInProbability_dist_scaledTreeClass_codedTreeClass (fun _ t ↦ t) ha ha0) F

end TauCeti
