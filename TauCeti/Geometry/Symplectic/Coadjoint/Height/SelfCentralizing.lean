/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Stabilizer
public import TauCeti.Geometry.Lie.Subgroup.Torus
import TauCeti.Geometry.Lie.Adjoint.InvariantForm
import TauCeti.Geometry.Lie.Subgroup.CartanChart
import TauCeti.Geometry.Manifold.Topology
import TauCeti.Geometry.Symplectic.Coadjoint.Height.Perfect
import TauCeti.Topology.Algebra.Group.Quotient.Covering

/-!
# The full flag manifold as the coadjoint orbit of a generator of the torus

Let `T` be a maximal torus of a compact connected Lie group `G`, with Lie algebra `𝔤`, and let `B`
be an `Ad`-invariant bilinear form on `𝔤` with trivial left radical, for instance an invariant
inner product. Choose `μ` in the Lie algebra of `T` whose closed one-parameter subgroup
`T_μ = closure {exp (t μ) | t ∈ ℝ}` is all of `T`, which holds for a dense set of `μ`
(`TauCeti.Lie.IsTorus.dense_setOf_closedOneParameterSubgroup_eq`), in every open Weyl chamber
(`TauCeti.Lie.IsTorus.exists_forall_pos_mul_and_closedOneParameterSubgroup_eq`). This file proves
that the coadjoint stabilizer of the covector `B μ` is `T`
(`IsMaximalTorus.stabilizer_coadjointRepresentation_eq_of_closedOneParameterSubgroup_eq`, in the
namespace `TauCeti.Lie`), so that the coadjoint orbit of `B μ` is the full flag manifold `G ⧸ T`.
In particular every maximal torus is a coadjoint stabilizer
(`TauCeti.Lie.IsMaximalTorus.exists_stabilizer_coadjointRepresentation_eq`), and the Euler
characteristic of `G ⧸ T`, which counts the critical points of a Morse height on that orbit, is
positive (`TauCeti.Lie.IsMaximalTorus.eulerChar_quotient_pos`). For an element of a
root-plane decomposition the stabilizer is `T` exactly when no root vanishes at it
(`TauCeti.IsRootPlaneDecomposition.stabilizer_coadjointRepresentation_apply_eq_iff`); a generator
needs no root-plane decomposition.

The argument compares `G ⧸ T` with a coadjoint orbit, whose simple connectivity comes from Bott's
Morse theory of heights, and it does not use the conjugacy of maximal tori. Let `C = Z_G(T)` be the
centralizer of `T`.

* **The orbit is `G ⧸ C`.** An element `g` fixes `B μ` exactly when `Ad_g μ = μ`, that is when
  `g` commutes with every `exp (t μ)`, hence with their closure `T_μ = T`. So the coadjoint
  stabilizer of `B μ` is `C`
  (`TauCeti.Lie.stabilizer_coadjointRepresentation_eq_centralizer_closedOneParameterSubgroup`).
* **`T` is open in `C`.** The Lie algebra of `C` is that of `T`
  (`TauCeti.Lie.IsMaximalTorus.lieSubalgebraOfSubgroup_centralizer`): an element of it generates
  with `T` a commutative subgroup whose closure is a torus containing `T`. A closed subgroup
  containing the Lie algebra of `C` is open in `C`
  (`TauCeti.Lie.isOpen_subgroupOf_of_lieSubalgebraOfSubgroup_le`).
* **The covering has one sheet.** Hence the projection `G ⧸ T → G ⧸ C` is a covering map, with
  fibre `C ⧸ T` (`Subgroup.isCoveringMap_quotientMapOfLE`). Its base is a coadjoint orbit of the
  compact connected group `G`, and so is simply connected: a Morse height on it has only even
  indices, so it is built without one-cells
  (`Module.Dual.simplyConnectedSpace_quotient_stabilizer_coadjointRepresentation`). Its total space
  `G ⧸ T` is path-connected. A covering of a simply connected space by a path-connected space is
  injective, so `C = T` (`Subgroup.eq_of_isOpen_subgroupOf_of_simplyConnectedSpace`).

This recovers the self-centralizing property of maximal tori, which Tau Ceti also proves from
the conjugacy of maximal tori (`TauCeti.Lie.IsMaximalTorus.centralizer_eq`, in
`TauCeti.Geometry.Lie.Subgroup.Torus.Centralizer`), a module not imported here. Connectedness of
`G` is needed: for `G = SO(2) × ℤ/2ℤ`, with maximal torus `T = SO(2) × {0}`, the adjoint action is
trivial, so every covector has coadjoint stabilizer `G ≠ T`. There the orbit is a point, which is
simply connected, but `G ⧸ T` has two points and is not path-connected.

## Main results

In the namespace `TauCeti.Lie`:

* `IsMaximalTorus.stabilizer_coadjointRepresentation_eq_of_closedOneParameterSubgroup_eq`: for a
  generator `μ` of the maximal torus `T`, the coadjoint stabilizer of `B μ` is `T`.
* `IsMaximalTorus.exists_stabilizer_coadjointRepresentation_eq`: every maximal torus
  is the coadjoint stabilizer of some covector, so `G ⧸ T` is a coadjoint orbit.
* `IsMaximalTorus.eulerChar_quotient_pos`: the Euler characteristic of `G ⧸ T` is positive.

## References

* R. Bott, *An application of the Morse theory to the topology of Lie-groups*, Bull. Soc. Math.
  France 84 (1956), 251–281.
* T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, Graduate Texts in
  Mathematics 98, Springer, 1985, Chapter IV, § 1 and § 2.
-/

public section

open scoped Manifold ContDiff

universe u

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti.Lie

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] [ConnectedSpace G]

/-- **The coadjoint orbit of a generator of a maximal torus is the full flag manifold.** Let `T` be
a maximal torus of a compact connected Lie group `G`, let `B` be an `Ad`-invariant bilinear form
with trivial left radical on the Lie algebra, and let `μ` generate `T`, in the sense that the
closure of `{exp (t μ) | t ∈ ℝ}` is `T`. Then the coadjoint stabilizer of `B μ` is `T`, so the
coadjoint orbit of `B μ` is `G ⧸ T`. -/
theorem IsMaximalTorus.stabilizer_coadjointRepresentation_eq_of_closedOneParameterSubgroup_eq
    [T2Space G] [IsTopologicalGroup G] {T : Subgroup G} (hT : IsMaximalTorus T)
    {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hB' : LinearMap.SeparatingLeft B) {μ : GroupLieAlgebra I G}
    (hμ : closedOneParameterSubgroup μ = T) :
    (coadjointRepresentation ℝ I G).stabilizer (B μ) = T := by
  let _ : PathConnectedSpace G := I.pathConnectedSpace G
  have : PathConnectedSpace (G ⧸ T) :=
    QuotientGroup.mk_surjective.pathConnectedSpace QuotientGroup.continuous_mk
  -- The coadjoint stabilizer of `B μ` is the centralizer `C` of `T_μ = T`.
  have hC : (coadjointRepresentation ℝ I G).stabilizer (B μ) =
      Subgroup.centralizer (T : Set G) := by
    rw [stabilizer_coadjointRepresentation_eq_centralizer_closedOneParameterSubgroup hB hB', hμ]
  have hCc : IsClosed ((coadjointRepresentation ℝ I G).stabilizer (B μ) : Set G) :=
    isClosed_stabilizer_coadjointRepresentation I (B μ)
  have hTC : T ≤ (coadjointRepresentation ℝ I G).stabilizer (B μ) :=
    hC ▸ Subgroup.le_centralizer_iff_isMulCommutative.mpr hT.isTorus.isMulCommutative
  -- `T` is open in `C`, since both have the Lie algebra of `T`.
  have hopen : IsOpen ((T.subgroupOf ((coadjointRepresentation ℝ I G).stabilizer (B μ))) :
      Set ((coadjointRepresentation ℝ I G).stabilizer (B μ))) :=
    isOpen_subgroupOf_of_lieSubalgebraOfSubgroup_le (I := I) hT.isTorus.isClosed hCc
      (hC ▸ (hT.lieSubalgebraOfSubgroup_centralizer (I := I)).le)
  -- The orbit `G ⧸ C` is simply connected, so the covering `G ⧸ T → G ⧸ C` has one sheet.
  have := Module.Dual.simplyConnectedSpace_quotient_stabilizer_coadjointRepresentation (B μ)
  exact (Subgroup.eq_of_isOpen_subgroupOf_of_simplyConnectedSpace hTC hCc hopen).symm

/-- **Every maximal torus is a coadjoint stabilizer.** For a maximal torus `T` of a compact
connected Lie group `G`, some covector `ν` has coadjoint stabilizer `T`, so the full flag manifold
`G ⧸ T` is the coadjoint orbit of `ν`. One can take `ν = B μ` for an `Ad`-invariant inner product
`B` and a generator `μ` of `T`. -/
theorem IsMaximalTorus.exists_stabilizer_coadjointRepresentation_eq {T : Subgroup G}
    (hT : IsMaximalTorus T) :
    ∃ ν : Module.Dual ℝ (GroupLieAlgebra I G),
      (coadjointRepresentation ℝ I G).stabilizer ν = T := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨B, hB, -, -, hB'⟩ :=
    exists_bilinForm_isInvariantForm_adjointRepresentation (I := I) (G := G)
  obtain ⟨μ, hμ⟩ := hT.isTorus.exists_closedOneParameterSubgroup_eq I
  exact ⟨B μ, hT.stabilizer_coadjointRepresentation_eq_of_closedOneParameterSubgroup_eq hB hB' hμ⟩

variable (I) in
include I in
/-- **The full flag manifold has positive Euler characteristic.** For a maximal torus `T` of a
compact connected Lie group `G`, the flag manifold `G ⧸ T` is a coadjoint orbit, and the Euler
characteristic of a coadjoint orbit counts the critical points of a Morse height. So
`0 < χ(G ⧸ T)`. -/
theorem IsMaximalTorus.eulerChar_quotient_pos {T : Subgroup G} (hT : IsMaximalTorus T)
    [FiniteCWType (G ⧸ T)] : 0 < eulerChar (G ⧸ T) := by
  obtain ⟨ν, rfl⟩ := hT.exists_stabilizer_coadjointRepresentation_eq (I := I)
  exact ν.eulerChar_quotient_stabilizer_coadjointRepresentation_pos

end TauCeti.Lie
