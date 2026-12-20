/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.ProdThomPair
public import TauCeti.AlgebraicTopology.Singular.Excision
public import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
public import TauCeti.Topology.OpenPartialHomeomorph.Ball

/-!
# The product Thom pair in a normal chart

A chart flattening a support onto the zero-normal plane identifies its chart ball,
relative to the complement of the support, with the product Thom pair. The
identification uses radial compression into the ball and the inverse chart.

## References

* Adapted from [HodgeConjecture, FlattenedSupport](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/LocalHomology/FlattenedSupport.lean).
-/

public section

noncomputable section

open CategoryTheory Set Metric

universe u

namespace OpenPartialHomeomorph

variable {M E F : Type u} [TopologicalSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (e : OpenPartialHomeomorph M (E × F)) {b : M} {r : ℝ}
  (hr : 0 < r) (hball : ball (e b) r ⊆ e.target)

private def normalChartHomeomorph : E × F ≃ₜ e.chartBall b r :=
  let radial := univBall (e b) r
  (((Homeomorph.setCongr (univBall_source (e b) r)).trans (Homeomorph.Set.univ _)).symm.trans
    radial.toHomeomorphSourceTarget).trans
      ((Homeomorph.setCongr (univBall_target (e b) hr)).trans
        (e.homeomorphOfImageSubsetSource (e.chartBall_subset_source b r)
          (e.image_chartBall hball)).symm)

private lemma normalChartHomeomorph_apply (v : E × F) :
    (normalChartHomeomorph e hr hball v : M) = e.symm (univBall (e b) r v) := rfl

private lemma normalChartHomeomorph_coordinates (v : E × F) :
    e (normalChartHomeomorph e hr hball v : M) = univBall (e b) r v := by
  rw [normalChartHomeomorph_apply]
  apply e.right_inv
  apply hball
  rw [← univBall_target (e b) hr]
  exact (univBall (e b) r).map_source (by simp)

/-- If a chart sends the support to the zero-normal plane and its centre lies in that plane,
radial compression followed by the inverse chart identifies the product Thom pair with
the chart ball relative to the complement of the support. -/
def chartBallProdThomPairIso {S : Set M} (hzero : (e b).2 = 0)
    (hS : ∀ x ∈ e.source, x ∈ S ↔ (e x).2 = 0) :
    TauCeti.prodThomPair E F ≅ TopPair.interPair (X := TopCat.of M) (e.chartBall b r) Sᶜ :=
  TopPair.ofSubsetIso (normalChartHomeomorph e hr hball) fun v ↦ by
    have hsource := e.chartBall_subset_source b r (normalChartHomeomorph e hr hball v).property
    have hcoord := hS _ hsource
    rw [normalChartHomeomorph_coordinates, univBall_apply hr, vadd_eq_add] at hcoord
    have hscalar : r / Real.sqrt (1 + ‖v‖ ^ 2) ≠ 0 := by positivity
    simp only [mem_ofPred_eq, mem_preimage, mem_compl_iff, hcoord, Prod.snd_add, hzero,
      add_zero]
    -- Scalar multiplication on the product acts coordinatewise.
    change v.2 ≠ 0 ↔ (r / Real.sqrt (1 + ‖v‖ ^ 2)) • v.2 ≠ 0
    simp [hscalar]

/-- On the ambient space the Thom pair isomorphism is radial compression followed by the
inverse chart. -/
lemma chartBallProdThomPairIso_hom_fst_apply {S : Set M} (hzero : (e b).2 = 0)
    (hS : ∀ x ∈ e.source, x ∈ S ↔ (e x).2 = 0) (v : E × F) :
    (show e.chartBall b r from
      TopPair.Hom.fst (chartBallProdThomPairIso e hr hball hzero hS).hom v).val =
      e.symm (univBall (e b) r v) := by
  unfold chartBallProdThomPairIso
  rw [TopPair.ofSubsetIso_hom]
  -- The domain and codomain are bundled topological spaces; `erw` sees through these wrappers.
  erw [TopPair.ofSubsetMap_fst_apply]
  exact normalChartHomeomorph_apply e hr hball v

end OpenPartialHomeomorph
