/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Tangent.Lattice
public import TauCeti.Geometry.Lie.Tangent.Differential
public import TauCeti.Geometry.Manifold.Algebra.Quotient
public import TauCeti.Geometry.Manifold.Algebra.TypeTags

import TauCeti.Geometry.Lie.ContinuousFunctor
import TauCeti.Geometry.Lie.Exponential.DiscreteQuotient
import TauCeti.Topology.Algebra.ContinuousMulEquiv

/-!
# A connected commutative Lie group as a quotient of its Lie algebra by a given lattice

Let `G` be a connected commutative real Lie group with Lie algebra `E`. If a subgroup `L` of `E`
consists of the vectors `v` with `exp v = 1`, then `G` is isomorphic to the Lie group `E / L`, by an
isomorphism which maps `exp v` to the class of `v`
(`TauCeti.exists_continuousMulEquiv_quotient_apply_mulInvariantExp`). Its differential is the
identity of `E` (`TauCeti.groupLieAlgebraMap_apply_eq_self_of_forall_apply_mulInvariantExp`).

For `L` the kernel of the exponential, the isomorphism is the inverse of
`TauCeti.mulInvariantExpQuotientKerContinuousAddEquiv`. Here `L` is only equal to this kernel, as
for the lattice `2π i(N)` of a torus whose integral lattice is given by a map `i : N →+ E`. So
statements proved for the torus `E / 2π i(N)` can be used for `G`.
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]

/-- **A connected commutative Lie group is the quotient of its Lie algebra by the vectors with
trivial exponential.** If `L` is the subgroup of the `v` with `exp v = 1`, there is an isomorphism
of topological groups `G ≃ E / L` which maps `exp v` to the class of `v`. -/
theorem exists_continuousMulEquiv_quotient_apply_mulInvariantExp [IsMulCommutative G]
    [PreconnectedSpace G] {L : AddSubgroup E}
    (hL : ∀ v : E, mulInvariantExp (I := I) (G := G) (v : GroupLieAlgebra I G) = 1 ↔ v ∈ L) :
    ∃ κ : G ≃ₜ* Multiplicative (E ⧸ L), ∀ v : E,
      κ (mulInvariantExp (I := I) (G := G) (v : GroupLieAlgebra I G)) =
        Multiplicative.ofAdd (v : E ⧸ L) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain rfl : L = (mulInvariantExpAddMonoidHom I G).ker :=
    AddSubgroup.ext fun v ↦ ((mem_ker_mulInvariantExpAddMonoidHom (I := I)).trans (hL v)).symm
  let e := mulInvariantExpQuotientKerContinuousAddEquiv (I := I) (G := G)
  exact ⟨(ContinuousMulEquiv.multiplicativeAdditive G).symm.trans e.symm.toMultiplicative,
    fun v ↦ by
      rw [ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.multiplicativeAdditive_symm_apply,
        ContinuousAddEquiv.toMultiplicative_apply, toAdd_ofAdd]
      exact congrArg Multiplicative.ofAdd
        (mulInvariantExpQuotientKerContinuousAddEquiv_symm_apply (I := I) (G := G) v)⟩

/-- A continuous homomorphism `κ : G → E / L` which maps `exp v` to the class of `v`, for every `v`
in the Lie algebra `E` of `G`, has the identity of `E` as its differential. -/
theorem groupLieAlgebraMap_apply_eq_self_of_forall_apply_mulInvariantExp {L : AddSubgroup E}
    [DiscreteTopology L] {κ : G →* Multiplicative (E ⧸ L)} (hκ : Continuous κ)
    (hexp : ∀ v : E, κ (mulInvariantExp (I := I) (G := G) (v : GroupLieAlgebra I G)) =
      Multiplicative.ofAdd (v : E ⧸ L)) (v : E) :
    (κ.groupLieAlgebraMap I 𝓘(ℝ, E) (v : GroupLieAlgebra I G) : E) = v := by
  -- `GroupLieAlgebra I G` and the Lie algebra of `E / L` are both `E` by definition.
  exact MonoidHom.groupLieAlgebraMap_apply_eq_of_forall_apply_mulInvariantExp_smul
    (I' := 𝓘(ℝ, E)) hκ fun t ↦ (hexp (t • v)).trans (L.mulInvariantExp_quotient (t • v)).symm

end TauCeti
