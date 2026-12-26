/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Degree
public import TauCeti.Topology.Homotopy.Isotopy.Basic
import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex
import TauCeti.Data.Set.Image
import TauCeti.Topology.Homotopy.Isotopy.Proper

/-!
# Ambient isotopy preserves homological orientations

Properness of ambient isotopy evaluation gives a proper homotopy from the identity to the
final map. By homotopy invariance, in the model dimension the final map has local degree one
at every point and degree one when the manifold is nonempty. The final homeomorphism has singleton
fibres, so the local degree at each point equals the local index at its unique preimage. The
local-index criterion for open embeddings then gives preservation of the orientation.

Outside the model dimension the local homology vanishes at every point, so the pullback statement
holds in every degree, including on disconnected or noncompact manifolds.

## Main results

* `TauCeti.AmbientIsotopy.localDegree_final` gives local degree one at every point in the model
  dimension.
* `TauCeti.AmbientIsotopy.degree_final` gives degree one on a nonempty manifold in the model
  dimension.
* `TauCeti.AmbientIsotopy.homologicalOrientation_comap_finalHomeomorph` shows that the final
  homeomorphism preserves the given homological orientation in every degree.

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

open Module Topology

namespace TauCeti.AmbientIsotopy

variable {M E : Type} [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  {n : ℕ} (Φ : AmbientIsotopy M) (o : HomologicalOrientation M E n)

/-- The final homeomorphism of an ambient isotopy has local degree one at every point, using the
same homological orientation in the source and target. -/
@[simp]
theorem localDegree_final (hE : finrank ℝ E = n) (y : M) :
    o.localDegree o hE Φ.final y = 1 := by
  have hproper : IsProperMap (fun p ↦ Φ.toHomotopy p) := by
    simpa only [toHomotopy_apply] using Φ.isProperMap
  rw [← o.localDegree_eq_of_homotopy o hE hE Φ.toHomotopy hproper, o.localDegree_id hE]

/-- The final homeomorphism of an ambient isotopy of a nonempty manifold has degree one, using
the same homological orientation in the source and target. -/
@[simp]
theorem degree_final [Nonempty M] (hE : finrank ℝ E = n) :
    o.degree o hE Φ.final = 1 := by
  rw [o.degree_eq_localDegree_some o hE _ ‹Nonempty M›, Φ.localDegree_final o hE]

/-- Pulling back a homological orientation along the final homeomorphism of an ambient isotopy
recovers the original orientation. -/
@[simp]
theorem homologicalOrientation_comap_finalHomeomorph :
    o.comap Φ.finalHomeomorph.isOpenEmbedding = o := by
  by_cases hE : finrank ℝ E = n
  · refine (o.comap_eq_iff_localIndex_eq_one o hE
      (j := Φ.finalHomeomorph.toContinuousMap) Φ.finalHomeomorph.isOpenEmbedding).2 ?_
    rw [ofClass_finalHomeomorph]
    intro x
    rw [← o.localDegree_eq_localIndex o hE hE Φ.final
      (Φ.isHomeomorph_final.isEmbedding.injective.preimage_singleton x), Φ.localDegree_final o hE]
  · refine HomologicalOrientation.ext fun x ↦ Subtype.ext ?_
    have := ModuleCat.subsingleton_of_isZero (isZero_singularHomology_complSingleton_of_ne
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (chartAt E x) (mem_chart_source E x) rfl (Ne.symm hE))
    exact Subsingleton.elim _ _

end TauCeti.AmbientIsotopy
