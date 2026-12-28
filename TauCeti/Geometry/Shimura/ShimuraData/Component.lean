/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Shimura.ShimuraData.PointTopology
public import TauCeti.Topology.Algebra.GroupAction.ConnectedComponents
import TauCeti.Topology.Algebra.PointTopology.RealComponents

/-!
# The connected components of the domain of a Shimura datum

Let `(G, X)` be a pure Shimura datum. The real points `G(ℝ)` have finitely many connected
components, and `X` is a homogeneous space of `G(ℝ)`. So `X` has finitely many connected components,
and they are the orbits of the identity component `G(ℝ)⁺`. In particular they are open and closed.

The groups `G(ℝ)` and `G(ℚ)` permute the components of `X`. The stabilizer of a component is
open in `G(ℝ)`, and its preimage in `G(ℚ)` is the stabilizer there. Since `π₀(X)` is finite, both
stabilizers have finite index, which instance search finds.

## Main results

* `TauCeti.Shimura.PureDatum.instFiniteConnectedComponentsPoint`: `X` has finitely many connected
  components.
* `TauCeti.Shimura.PureDatum.connectedComponent_eq_orbit`: the component of `x` is `G(ℝ)⁺ x`.
* `TauCeti.Shimura.PureDatum.isOpen_stabilizer_connectedComponents`: the stabilizer of a component
  is open in `G(ℝ)`.
* `TauCeti.Shimura.PureDatum.stabilizer_rationalPoints_connectedComponents`: the stabilizer of a
  component in `G(ℚ)` is the preimage of its stabilizer in `G(ℝ)`.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, Proposition 5.7
  and Corollary 5.8, p. 55.
-/

public section

open MulAction

open scoped TauCeti.PointTopology

namespace TauCeti.Shimura.PureDatum

noncomputable section

variable {D : PureDatum}

/-- The conjugacy class of a pure Shimura datum has finitely many connected components. -/
instance instFiniteConnectedComponentsPoint : Finite (ConnectedComponents D.Point) := by
  obtain ⟨x⟩ : Nonempty D.Point := inferInstance
  exact (isOpenQuotientMap_smul x).continuous.finite_connectedComponents_of_surjective
    (isOpenQuotientMap_smul x).surjective

/-- The connected component of `x` in the conjugacy class of a pure Shimura datum is the orbit of
`x` under the identity component of `G(ℝ)`. -/
theorem connectedComponent_eq_orbit (x : D.Point) :
    connectedComponent x = orbit (Subgroup.connectedComponentOfOne
      (WithConv (CommHopfAlgCat.baseChange (K := ℝ) D.G.obj.obj →ₐ[ℝ] ℝ))) x :=
  (isOpenQuotientMap_smul x).connectedComponent_eq_orbit

/-- The stabilizer in `G(ℝ)` of a connected component of the conjugacy class is open. -/
theorem isOpen_stabilizer_connectedComponents (c : ConnectedComponents D.Point) :
    IsOpen (stabilizer (WithConv (CommHopfAlgCat.baseChange (K := ℝ) D.G.obj.obj →ₐ[ℝ] ℝ)) c :
      Set (WithConv (CommHopfAlgCat.baseChange (K := ℝ) D.G.obj.obj →ₐ[ℝ] ℝ))) :=
  c.isOpen_stabilizer

/-- A rational point acts on the connected components of the conjugacy class through its image in
the real points. -/
theorem rational_smul_connectedComponents_def (q : D.RationalPoints)
    (c : ConnectedComponents D.Point) :
    q • c = AlgHom.pointsBaseChange (A := D.G.obj.obj) ℝ q • c := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [ConnectedComponents.smul_mk, ConnectedComponents.smul_mk, rational_smul_def]

/-- The stabilizer in `G(ℚ)` of a connected component of the conjugacy class is the preimage of its
stabilizer in `G(ℝ)`. -/
theorem stabilizer_rationalPoints_connectedComponents (c : ConnectedComponents D.Point) :
    stabilizer D.RationalPoints c =
      (stabilizer (WithConv (CommHopfAlgCat.baseChange (K := ℝ) D.G.obj.obj →ₐ[ℝ] ℝ)) c).comap
        (AlgHom.pointsBaseChange (A := D.G.obj.obj) ℝ) := by
  ext q
  rw [mem_stabilizer_iff, Subgroup.mem_comap, mem_stabilizer_iff,
    rational_smul_connectedComponents_def]

end

end TauCeti.Shimura.PureDatum
