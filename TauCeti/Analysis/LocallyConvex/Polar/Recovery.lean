/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LocallyConvex.Bipolar
public import TauCeti.Analysis.LocallyConvex.Polar.Topology
import TauCeti.Analysis.LocallyConvex.Polynormable

/-!
# Recovery of locally convex topologies

Over the real or complex numbers a compatible pairing recovers a locally convex topology
by uniform convergence on the sets whose polars are neighbourhoods of zero
(`LinearMap.polarTopology_setOf_polar_mem_nhds_zero`). The key identity on closed absolutely
convex neighbourhoods is
`LinearMap.flip_polar_polar_eq_closedAbsConvexHull_insert_zero_of_polynormableSpace`.

For the canonical pairing these sets are exactly the equicontinuous subsets of the dual,
by `StrongDual.equicontinuous_iff_exists_range_subset_polar` and polar duality
(`StrongDual.equicontinuous_iff_polar_mem_nhds_zero`).

## References

* H. H. Schaefer, M. P. Wolff, *Topological Vector Spaces*, Ch. III §3 and Ch. IV §1.
* G. Köthe, *Topological Vector Spaces I*, §21.
-/

public section

open Filter Set Topology
open scoped ComplexOrder Pointwise

namespace LinearMap

variable {𝕜 E F : Type*}

variable [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [AddCommMonoid F] [Module 𝕜 F]
  [t : TopologicalSpace E] [PolynormableSpace 𝕜 E] (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜)

/-- For a compatible real or complex pairing, uniform convergence on a family containing
the polars of all closed absolutely convex zero neighbourhoods gives a finer filter at zero. -/
theorem nhds_zero_polarTopology_le_of_forall_polar_mem [B.IsCompatibleDual] {𝔖 : Set (Set F)}
    (h : ∀ U ∈ 𝓝 (0 : E), IsClosed U → AbsConvex 𝕜 U → B.polar U ∈ 𝔖) :
    @nhds E (B.polarTopology 𝔖) 0 ≤ 𝓝 0 := by
  let _ : AddCommGroup F := Module.addCommMonoidToAddCommGroup 𝕜
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  have := (PolynormableSpace.withSeminorms 𝕜 E).continuousSMul
  have := PolynormableSpace.toLocallyConvexSpace 𝕜 E
  refine (nhds_hasBasis_absConvex_closed 𝕜 E).ge_iff.mpr fun U ⟨hU, hc, ha⟩ ↦ ?_
  have hpol := flip_polar_smul_mem_nhds_zero_polarTopology (B := B) (h U hU hc ha) 1
  rw [one_smul, flip_polar_polar_eq_closedAbsConvexHull_insert_zero_of_polynormableSpace] at hpol
  exact mem_of_superset hpol
    (closedAbsConvexHull_min (insert_subset (mem_of_mem_nhds hU) subset_rfl) ha hc)

/-- A real or complex locally convex topology compatible with a pairing is recovered
by uniform convergence on the sets whose polars are neighbourhoods of zero. -/
theorem polarTopology_setOf_polar_mem_nhds_zero [B.IsCompatibleDual] :
    B.polarTopology {S | B.flip.polar S ∈ 𝓝 (0 : E)} = t := by
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  have := (PolynormableSpace.withSeminorms 𝕜 E).continuousSMul
  let 𝔈 := {S | B.flip.polar S ∈ 𝓝 (0 : E)}
  refine IsTopologicalAddGroup.ext (B.isTopologicalAddGroup_polarTopology 𝔈) inferInstance ?_
  refine le_antisymm ?_ (nhds_mono ((B.le_polarTopology_iff 𝔈).mpr fun _ hS ↦ hS))
  exact B.nhds_zero_polarTopology_le_of_forall_polar_mem fun U hU _ _ ↦
    mem_of_superset hU (B.subset_bipolar U)

/-- A real or complex locally convex space carries the topology of uniform convergence
on the equicontinuous subsets of its continuous dual. No separation assumption is needed. -/
theorem polarTopology_topDualPairing_flip_setOf_equicontinuous :
    (topDualPairing 𝕜 E).flip.polarTopology
      {S : Set (StrongDual 𝕜 E) | Equicontinuous (fun f : S ↦ (f.val : E → 𝕜))} = t := by
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  have := (PolynormableSpace.withSeminorms 𝕜 E).continuousSMul
  simpa only [StrongDual.equicontinuous_iff_polar_mem_nhds_zero, flip_flip] using
    polarTopology_setOf_polar_mem_nhds_zero (topDualPairing 𝕜 E).flip

end LinearMap
