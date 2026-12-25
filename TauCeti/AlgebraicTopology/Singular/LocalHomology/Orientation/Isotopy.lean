/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Degree
public import TauCeti.Topology.Homotopy.Isotopy.Basic
import TauCeti.Topology.Homotopy.Isotopy.Proper

/-!
# Ambient isotopy preserves homological orientations

An ambient isotopy is a proper homotopy from the identity to its final homeomorphism. Its final
map therefore has local degree one at every point for any given homological orientation in the
model dimension. The inverse image of a point is a singleton, so the degree calculation
identifies the image of the source local orientation with the target local orientation.

## Main results

* `TauCeti.AmbientIsotopy.localDegree_finalHomeomorph` gives local degree one at every point.
* `TauCeti.AmbientIsotopy.degree_finalHomeomorph` gives degree one on a nonempty manifold.
* `TauCeti.AmbientIsotopy.homologicalOrientation_comap_finalHomeomorph` shows that the final
  homeomorphism preserves the given homological orientation.

## References

* The degree calculation follows `AmbientIsotopyLocalOrientation.lean`, and the local orientation
  comparison follows `HomeomorphLocalOrientation.lean`.
  Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
  Released under Apache 2.0 license as described in the file LICENSE.
  [Ambient isotopy proof](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Auxiliary/Topology/AmbientIsotopyLocalOrientation.lean)
  [Local orientation comparison](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Auxiliary/Topology/HomeomorphLocalOrientation.lean)
  [License](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE)
-/

public section

open Module Set Topology

namespace TauCeti.AmbientIsotopy

variable {M E : Type} [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  {n : ℕ} (Φ : AmbientIsotopy M) (o : HomologicalOrientation M E n)

/-- The final homeomorphism of an ambient isotopy has local degree one at every point, using the
same homological orientation in the source and target. -/
theorem localDegree_finalHomeomorph (hE : finrank ℝ E = n) (y : M) :
    o.localDegree o hE Φ.finalHomeomorph.toContinuousMap y = 1 := by
  have hproper : IsProperMap (fun p ↦ Φ.toHomotopy p) := by
    simpa only [toHomotopy_apply] using Φ.isProperMap
  rw [ofClass_finalHomeomorph, ← o.localDegree_eq_of_homotopy o hE hE Φ.toHomotopy hproper,
    o.localDegree_id hE]

/-- The final homeomorphism of an ambient isotopy of a nonempty manifold has degree one, using
the same homological orientation in the source and target. -/
theorem degree_finalHomeomorph [Nonempty M] (hE : finrank ℝ E = n) :
    o.degree o hE Φ.finalHomeomorph.toContinuousMap = 1 := by
  rw [o.degree_eq_localDegree_some o hE _ ‹Nonempty M›, Φ.localDegree_finalHomeomorph o hE]

/-- Pulling back a homological orientation along the final homeomorphism of an ambient isotopy
recovers the original orientation. -/
theorem homologicalOrientation_comap_finalHomeomorph :
    o.comap Φ.finalHomeomorph.isOpenEmbedding = o := by
  refine HomologicalOrientation.ext fun x ↦ ?_
  by_cases hE : finrank ℝ E = n
  swap
  · apply Subtype.ext
    have := ModuleCat.subsingleton_of_isZero (isZero_singularHomology_complSingleton_of_ne
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (chartAt E x) (mem_chart_source E x) rfl (Ne.symm hE))
    exact Subsingleton.elim _ _
  let e := Φ.finalHomeomorph
  apply (e.isOpenEmbedding.localOrientationEquiv x n).injective
  rw [o.localOrientationEquiv_comap_apply]
  apply Subtype.ext
  have he : (⟨e, e.continuous⟩ : C(M, M)) = e.toContinuousMap :=
    ContinuousMap.coe_injective e.coe_toContinuousMap.symm
  rw [IsOpenEmbedding.coe_localOrientationEquiv, localHomologyIsoOfIsOpenEmbedding_hom,
    localHomologyMap_congr _ he]
  have hx : x ∈ e.toContinuousMap ⁻¹' {e x} := mem_singleton (e x)
  have hc : IsCompact (e.toContinuousMap ⁻¹' {e x}) := by
    simpa only [Homeomorph.coe_toContinuousMap] using
      e.isProperMap.isCompact_preimage (isCompact_singleton (x := e x))
  -- Restrict the fundamental class of the fibre to the local orientation at `x`.
  rw [← o.localHomologyRestriction_fundamentalClassOn hE hc hx,
    ← ModuleCat.comp_apply, localHomologyRestriction_comp_localHomologyMap]
  simpa only [one_zsmul] using ((o.localDegree_eq_iff o hE hE e.toContinuousMap hc).1
    (Φ.localDegree_finalHomeomorph o hE (e x))).symm

end TauCeti.AmbientIsotopy
