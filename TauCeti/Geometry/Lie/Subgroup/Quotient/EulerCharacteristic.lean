/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import TauCeti.Geometry.Lie.Subgroup.Quotient
public import TauCeti.Geometry.Lie.Subgroup.Torus
import TauCeti.AlgebraicTopology.Singular.LefschetzNumber.GroupAction
import TauCeti.Geometry.Manifold.EuclideanNeighborhoodRetract
import TauCeti.Geometry.Manifold.Topology

/-!
# Closed subgroups with homogeneous spaces of nonzero Euler characteristic

Let `K` be a closed subgroup of a compact connected Lie group `G`. The homogeneous space `G ⧸ K`
is a compact smooth manifold (`Subgroup.quotientChartedSpaceOfIsClosed`), hence a Euclidean
neighbourhood retract, and `G` acts on it by left translation. Since `G` is path-connected, every
translation is homotopic to the identity, so its Lefschetz number is the Euler characteristic
`χ(G ⧸ K)`. When `χ(G ⧸ K) ≠ 0`, the Lefschetz fixed point theorem gives every translation a fixed
coset `a K`, and `g a K = a K` says that `a⁻¹ g a ∈ K`. Hence:

* every element of `G` is conjugate into `K`
  (`Subgroup.exists_inv_mul_mul_mem_of_isClosed_of_eulerChar_ne_zero`);
* every torus `S` of `G` is conjugate into `K`
  (`Subgroup.exists_map_conj_le_of_isClosed_of_eulerChar_ne_zero`): conjugating a topological
  generator `s` of `S` into the closed subgroup `K` conjugates its closed cyclic subgroup `S`;
* in particular `K` contains a maximal torus of `G`
  (`Subgroup.exists_isMaximalTorus_le_of_isClosed_of_eulerChar_ne_zero`), so `K` has the rank of
  `G`. This is one direction of the theorem of Hopf and Samelson.

For a maximal torus `T` the flag manifold `G ⧸ T` has positive Euler characteristic
(`TauCeti.Lie.IsMaximalTorus.eulerChar_quotient_pos`, through Bott's Morse theory of the heights
on the coadjoint orbit `G ⧸ T`). With it, these statements are the topological route to the
conjugacy of maximal tori: every element of `G` lies in a conjugate of `T`, and every torus,
in particular every other maximal torus, is conjugate into `T`. The group-theoretic route, by the
maximization argument of Hunt and the surjectivity of the exponential map, is
`TauCeti.Lie.IsMaximalTorus.iUnion_map_conj_eq_univ` and
`TauCeti.Lie.IsMaximalTorus.exists_map_conj_le`.

## Main results

* `Subgroup.exists_inv_mul_mul_mem_of_isClosed_of_eulerChar_ne_zero`: if `χ(G ⧸ K) ≠ 0`, every
  element of `G` is conjugate into `K`.
* `Subgroup.exists_map_conj_le_of_isClosed_of_eulerChar_ne_zero`: every torus is conjugate into
  `K`.
* `Subgroup.exists_isMaximalTorus_le_of_isClosed_of_eulerChar_ne_zero`: `K` contains a maximal
  torus of `G`.

## References

* H. Hopf and H. Samelson, *Ein Satz über die Wirkungsräume geschlossener Liescher Gruppen*,
  Comment. Math. Helv. 13 (1941), 240–251.
* T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, Graduate Texts in
  Mathematics 98, Springer, 1985, Chapter IV, § 1.
-/

public section

open scoped Manifold ContDiff
open TauCeti TauCeti.Lie

universe u

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace Subgroup

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] [ConnectedSpace G] {K : Subgroup G}

include I in
/-- **Conjugacy into a closed subgroup of nonzero Euler characteristic.** Let `K` be a closed
subgroup of a compact connected Lie group `G`. If the homogeneous space `G ⧸ K` has nonzero Euler
characteristic, every element of `G` is conjugate into `K`: the translation by `g` has a fixed
point `a K` on `G ⧸ K`, by the Lefschetz fixed point theorem. -/
theorem exists_inv_mul_mul_mem_of_isClosed_of_eulerChar_ne_zero (hK : IsClosed (K : Set G))
    [FiniteCWType (G ⧸ K)] (hχ : eulerChar (G ⧸ K) ≠ 0) (g : G) : ∃ a : G, a⁻¹ * g * a ∈ K := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : PathConnectedSpace G := I.pathConnectedSpace G
  have := hK
  -- `G ⧸ K` is a compact manifold, hence a Euclidean neighbourhood retract.
  let _ := quotientChartedSpaceOfIsClosed I hK
  have := isManifold_quotientOfIsClosed (I := I) hK
  have : IsEuclideanNeighborhoodRetract (G ⧸ K) :=
    IsEuclideanNeighborhoodRetract.of_isManifold 𝓘(ℝ, QuotientModelSpace I K)
  exact K.exists_inv_mul_mul_mem_of_eulerChar_ne_zero hχ g

include I in
/-- **Tori are conjugate into a closed subgroup of nonzero Euler characteristic.** Let `K` be a
closed subgroup of a compact connected Lie group `G` with `χ(G ⧸ K) ≠ 0`. Every torus `S` of `G`
is conjugate into `K`: some conjugate of a topological generator of `S` lies in `K`, and then so
does the conjugate of its closed cyclic subgroup `S`. -/
theorem exists_map_conj_le_of_isClosed_of_eulerChar_ne_zero (hK : IsClosed (K : Set G))
    [FiniteCWType (G ⧸ K)] (hχ : eulerChar (G ⧸ K) ≠ 0) {S : Subgroup G} (hS : IsTorus S) :
    ∃ a : G, S.map (MulAut.conj a).toMonoidHom ≤ K := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : T2Space G := I.t2Space_of_lieGroup ∞
  obtain ⟨s, -, rfl⟩ := hS.exists_closedZpowers_eq I
  obtain ⟨a, ha⟩ := exists_inv_mul_mul_mem_of_isClosed_of_eulerChar_ne_zero I hK hχ s
  refine ⟨a⁻¹, ?_⟩
  rw [MonoidHom.map_closedZpowers _ (IsTopologicalGroup.continuous_conj a⁻¹) hS.isCompact,
    closedZpowers_le hK]
  simpa [MulAut.conj_apply] using ha

include I in
/-- **A closed subgroup of nonzero Euler characteristic has full rank.** Let `K` be a closed
subgroup of a compact connected Lie group `G` with `χ(G ⧸ K) ≠ 0`. Then `K` contains a maximal
torus of `G`: a conjugate of any maximal torus. -/
theorem exists_isMaximalTorus_le_of_isClosed_of_eulerChar_ne_zero (hK : IsClosed (K : Set G))
    [FiniteCWType (G ⧸ K)] (hχ : eulerChar (G ⧸ K) ≠ 0) :
    ∃ T : Subgroup G, IsMaximalTorus T ∧ T ≤ K := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨T, hT⟩ := exists_isMaximalTorus (I := I) (G := G)
  obtain ⟨a, ha⟩ := exists_map_conj_le_of_isClosed_of_eulerChar_ne_zero I hK hχ hT.isTorus
  exact ⟨_, hT.map_conj a, ha⟩

end Subgroup
