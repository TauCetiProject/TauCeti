/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.PlaneTree.Limit
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Continuity
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Rooted.Continuity

/-!
# Examples: scaling limits of plane trees

* If the rescaled contour functions of random plane trees converge in distribution, the rescaled
  trees, without their roots and measures, converge in distribution in Mathlib's Gromov–Hausdorff
  space.
* The edge lengths have to tend to `0`: a plane tree with at least two vertices and edges of nonzero
  length never has the class of a coded tree.

Trees conditioned on their number of vertices are in
`TauCeti.Examples.Probability.GaltonWatson.ContinuumRandomTree`.
-/

public section

open Filter MeasureTheory TauCeti unitInterval
open scoped BoundedContinuousFunction Topology

namespace TauCeti.Examples.PlaneTreeLimit

/-- Let `ρ i` be measures on plane trees and `a i` edge lengths, eventually nonnegative, that tend
to `0`, and let `Z` be almost everywhere measurable for a finite nonzero measure `P`. If, under
`ρ i`, the contour function multiplied by `a i` converges in distribution to `Z`, then the trees
with edges of length `|a i|`, without their roots and measures, converge in distribution to the tree
coded by `Z` in the Gromov–Hausdorff space. -/
example {ι Ω : Type*} {_ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    [NeZero P] {l : Filter ι} {ρ : ι → Measure (PlaneTree Unit)} {a : ι → ℝ} {Z : Ω → C(I, ℝ)}
    (h : ∀ F : C(I, ℝ) →ᵇ ℝ, Tendsto (fun i ↦ ∫ t, F (a i • t.contourFunction) ∂ρ i) l
      (𝓝 (∫ ω, F (Z ω) ∂P)))
    (hZ : AEMeasurable Z P) (ha : ∀ᶠ i in l, 0 ≤ a i) (ha0 : Tendsto a l (𝓝 0))
    (F : GromovHausdorff.GHSpace →ᵇ ℝ) :
    Tendsto (fun i ↦ ∫ t, F (GromovHausdorff.toGHSpace (ScaledTree t (a i))) ∂ρ i) l
      (𝓝 (∫ ω, F (GromovHausdorff.toGHSpace (CodedTree (Z ω))) ∂P)) := by
  simpa using tendsto_integral_scaledTreeClass h hZ ha ha0 (F.compContinuous
    ⟨fun p ↦ p.forgetRoot.toGHSpace,
      GHPSpace.continuous_toGHSpace.comp RootedGHPSpace.continuous_forgetRoot⟩)

/-- The edge lengths have to tend to `0`: a plane tree with at least two vertices and edges of
nonzero length has finitely many points, while a coded tree is connected, so no continuous function
codes a tree with the same class. -/
example (t : PlaneTree Unit) (ht : 1 < t.size) {a : ℝ} (ha : a ≠ 0) (g : C(I, ℝ)) :
    scaledTreeClass t a ≠ codedTreeClass g := by
  intro h
  rw [scaledTreeClass_def, codedTreeClass_def] at h
  obtain ⟨e, -, -⟩ := toRootedGHPSpace_eq_toRootedGHPSpace_iff.1 h
  have := (isRealTree_codedTree g).pathConnectedSpace
  have : Finite (CodedTree g) := .of_equiv _ e.toEquiv
  have : Subsingleton (CodedTree g) := subsingleton_of_preconnected_totallyDisconnected
  have := (e.injective.comp (ScaledTree.injective_vertex t ha)).subsingleton
  have := Fintype.card_le_one_iff_subsingleton.2 this
  rw [card_treeVertex] at this
  omega

end TauCeti.Examples.PlaneTreeLimit
