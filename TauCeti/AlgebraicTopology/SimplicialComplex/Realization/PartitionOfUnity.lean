/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.PartitionOfUnity
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Restriction
import TauCeti.Topology.PartitionOfUnity.StdSimplex

/-!
# Maps to a polyhedron from partitions of unity

Let `ρ` be a partition of unity on a space `X`, indexed by the vertices of an abstract simplicial
complex `K`, such that at each point of `X` the vertices with positive weight form a face of `K`.
Then the weights are the barycentric coordinates of a map `X → |K|`,
`PartitionOfUnity.toRealization`. It is continuous for the weak topology of `|K|` because the
supports of `ρ` are locally finite: near each point the map takes values in the compact subspace
of `|K|` spanned by a finite set of vertices, where the topology is that of the coordinates. For the
nerve of a cover to which `ρ` is subordinate this is the canonical map from a space to the nerve.

## References

* J. Milnor, *On spaces having the homotopy type of a CW-complex*, Trans. Amer. Math. Soc. 90
  (1959), 272–280.
-/

public section

noncomputable section

open Set Topology AbstractSimplicialComplex

namespace PartitionOfUnity

variable {ι X : Type*} [TopologicalSpace X] {K : AbstractSimplicialComplex ι}

private theorem mem_space (ρ : PartitionOfUnity ι X) (hρ : ∀ x, ρ.finsupport x ∈ K) (x : X) :
    (ρ.toStdSimplex x).weights ∈ (standardGeometricComplex K).space :=
  TauCeti.mem_standardGeometricComplex_space_iff.2 ⟨(ρ.toStdSimplex x).nonneg,
    (ρ.toStdSimplex x).total, by simpa only [support_weights_toStdSimplex] using hρ x⟩

/-- The map `X → |K|` whose barycentric coordinates are the weights of a partition of unity `ρ`
indexed by the vertices of `K`, if at each point the vertices of positive weight form a face. -/
def toRealization (ρ : PartitionOfUnity ι X) (hρ : ∀ x, ρ.finsupport x ∈ K) :
    C(X, Realization K) where
  toFun x := ⟨_, ρ.mem_space hρ x⟩
  continuous_toFun := by
    refine continuous_iff_continuousAt.2 fun x₀ ↦ ?_
    -- Near `x₀` the map takes values in the set of points supported on a finite set `s`.
    let s := ρ.fintsupport x₀
    refine ContinuousOn.continuousAt (s := {x | ρ.finsupport x ⊆ s}) ?_
      (ρ.eventually_finsupport_subset x₀)
    refine continuousOn_iff_continuous_domRestrict.2 <|
      continuous_of_support_subset s.finite_toSet (fun x v hv ↦ x.property (by simpa using hv))
        fun v ↦ ((ρ v).continuous.comp continuous_subtypeVal).congr
          fun x ↦ (ρ.weights_toStdSimplex_apply x v).symm

/-- The barycentric coordinates of `ρ.toRealization hρ x` are the weights of `ρ` at `x`. -/
@[simp]
theorem coe_toRealization_apply (ρ : PartitionOfUnity ι X) (hρ : ∀ x, ρ.finsupport x ∈ K) (x : X)
    (v : ι) : (ρ.toRealization hρ x).val v = ρ v x :=
  ρ.weights_toStdSimplex_apply x v

/-- The point `ρ.toRealization hρ x` lies in the open simplex of the face `ρ.finsupport x`. -/
@[simp]
theorem support_toRealization (ρ : PartitionOfUnity ι X) (hρ : ∀ x, ρ.finsupport x ∈ K) (x : X) :
    (ρ.toRealization hρ x).val.support = ρ.finsupport x := by
  ext v
  simp

end PartitionOfUnity
