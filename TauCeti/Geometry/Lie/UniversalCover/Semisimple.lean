/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.Group
public import TauCeti.Geometry.Lie.UniversalCover.HomotopyGroup
public import TauCeti.Topology.Algebra.ContinuousMulEquiv

/-!
# The finite cover of a compact Lie group with a compact simply connected covering group

Let `G` be a compact connected Lie group, `U` its universal covering group, `𝔷` the centre of the
Lie algebra of `U` and `K` the subgroup of `U` integrating the derived algebra, so that
`(z, k) ↦ exp z * k` identifies `𝔷 × K` with `U`
(`TauCeti.Lie.lieExpCenterProdDerivedContinuousMulEquiv`) and `G` is finitely covered by
`T × K → G` with the torus `T = 𝔷 ⧸ Λ` (`TauCeti.UniversalCover.torusProdDerivedCover`).

This file treats the case where `G` has a compact simply connected covering group, such as
`SU(2) → SO(3)`: then the torus factor is trivial and the finite cover is that covering group.

* **No torus factor.** If `U` is compact, then so is its factor `𝔷`, and a compact real vector
  space is zero (`TauCeti.UniversalCover.subsingleton_centerFactor`). This is the converse of
  Weyl's theorem (`TauCeti.UniversalCover.compactSpace_of_center_eq_bot`).
* **`K` is the universal covering group.** When `𝔷 = 0` the splitting `𝔷 × K ≃ₜ* U` restricts to
  `K ≃ₜ* U` (`TauCeti.UniversalCover.derivedFactorContinuousMulEquiv`), under which the covering
  projection `U → G` is the map `k ↦ π(k)` of `TauCeti.UniversalCover.derivedFactorMap`. The torus
  `𝔷 ⧸ Λ` is then a point, and the cover `T × K → G` is `(t, k) ↦ π(k)`
  (`TauCeti.UniversalCover.torusProdDerivedCover_apply_of_subsingleton`).
* **The covering group is `K`.** Let `p : S → G` be a covering homomorphism from a compact, simply
  connected, locally path-connected topological group `S`. Then `S` is the universal covering
  group of `G` (`IsCoveringMap.continuousMulEquivUniversalCover`), so `U` is compact and `𝔷 = 0`
  (`TauCeti.UniversalCover.subsingleton_centerFactor_of_isCoveringMap`), and `K ≃ₜ* S` over `G`
  (`TauCeti.UniversalCover.derivedFactorContinuousMulEquivOfIsCoveringMap`). The finite cover
  `T × K → G` is `p` itself, read through `T × K ≃ₜ* S`
  (`TauCeti.UniversalCover.torusProdDerivedCoverContinuousMulEquivOfIsCoveringMap`), so its kernel
  has the cardinality of the kernel of `p`
  (`TauCeti.UniversalCover.natCard_ker_torusProdDerivedCover_of_isCoveringMap`).

## Main definitions

* `TauCeti.UniversalCover.derivedFactorContinuousMulEquiv`: `K ≃ₜ* U` when `𝔷 = 0`.
* `TauCeti.UniversalCover.derivedFactorContinuousMulEquivOfIsCoveringMap`: `K ≃ₜ* S` for a compact
  simply connected covering group `S → G`.
* `TauCeti.UniversalCover.torusProdDerivedCoverContinuousMulEquivOfIsCoveringMap`: `T × K ≃ₜ* S`,
  carrying `T × K → G` to `S → G`.

## Main results

* `TauCeti.UniversalCover.subsingleton_centerFactor`: `𝔷 = 0` when `U` is compact.
* `TauCeti.UniversalCover.subsingleton_centerFactor_of_isCoveringMap`: `𝔷 = 0` when `G` has a
  compact simply connected covering group.
* `TauCeti.UniversalCover.natCard_ker_torusProdDerivedCover_of_isCoveringMap`: `T × K → G` has as
  many sheets as a compact simply connected covering group `S → G`.

## References

* T. Bröcker, T. tom Dieck, *Representations of Compact Lie Groups*, Graduate Texts in
  Mathematics 98, Springer, 1985, Chapter V, Theorem 8.1.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §6.4 (Proposition 6.31).
-/

public section

open Function LieAlgebra
open scoped ContDiff Manifold

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

namespace TauCeti.UniversalCover

attribute [local instance] Lie.ImmersedLieSubgroupData.group
  Lie.ImmersedLieSubgroupData.topologicalSpace Lie.ImmersedLieSubgroupData.normedAddCommGroup
  Lie.ImmersedLieSubgroupData.normedSpace Lie.ImmersedLieSubgroupData.finiteDimensional
  Lie.ImmersedLieSubgroupData.modelTopology Lie.ImmersedLieSubgroupData.chartedSpace
  Lie.ImmersedLieSubgroupData.lieGroup Lie.ImmersedLieSubgroupData.connectedSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] [LocallyPathConnectedSpace G] [SemilocallySimplyConnectedSpace G]
  [T2Space G] [SecondCountableTopology G] [CompactSpace G]

/-- **A compact Lie group with compact universal covering group has no torus factor**: the centre
`𝔷` of the Lie algebra of its universal covering group `U` is zero. The splitting
`𝔷 × K ≃ₜ* U` makes `𝔷` compact, and a nonzero real vector space is not compact. This is the
converse of Weyl's theorem `TauCeti.UniversalCover.compactSpace_of_center_eq_bot`. -/
theorem subsingleton_centerFactor [CompactSpace (UniversalCover (1 : G))] :
    Subsingleton (centerFactor I G) := by
  let e := Lie.lieExpCenterProdDerivedContinuousMulEquiv (I := I)
    (isCompl_center_derivedSeries_one (G := G))
  have : CompactSpace (Multiplicative (centerFactor I G) × derivedFactor I G) :=
    e.symm.toHomeomorph.compactSpace
  have : CompactSpace (centerFactor I G) :=
    (Prod.fst_surjective (β := derivedFactor I G)).compactSpace
      (X := Multiplicative (centerFactor I G) × derivedFactor I G) continuous_fst
  by_contra h
  have := not_subsingleton_iff_nontrivial.1 h
  exact not_compactSpace_iff.2 inferInstance ‹_›

/-- **The factor `K` is the universal covering group when `𝔷 = 0`.** The splitting
`𝔷 × K ≃ₜ* U` of the universal covering group restricted to `{1} × K`. -/
noncomputable def derivedFactorContinuousMulEquiv [Subsingleton (centerFactor I G)] :
    derivedFactor I G ≃ₜ* UniversalCover (1 : G) :=
  letI : Unique (Multiplicative (centerFactor I G)) := uniqueOfSubsingleton 1
  (ContinuousMulEquiv.uniqueProd (Multiplicative (centerFactor I G)) (derivedFactor I G)).symm.trans
    (Lie.lieExpCenterProdDerivedContinuousMulEquiv (I := I) isCompl_center_derivedSeries_one)

/-- `K ≃ₜ* U` is the inclusion of the subgroup `K` integrating the derived algebra. -/
@[simp]
theorem derivedFactorContinuousMulEquiv_apply [Subsingleton (centerFactor I G)]
    (k : derivedFactor I G) :
    derivedFactorContinuousMulEquiv I G k =
      ((derivedSeries ℝ (LeftInvariantDerivation I (UniversalCover (1 : G))) 1 :
        LieSubalgebra ℝ (LeftInvariantDerivation I
          (UniversalCover (1 : G)))).integralLeafSubgroupData (I := I)).toHom k := by
  simp [derivedFactorContinuousMulEquiv, Lie.lieExpCenterProdDerivedContinuousMulEquiv_apply,
    Subsingleton.elim (default : Multiplicative (centerFactor I G)) 1]

/-- Under `K ≃ₜ* U`, the covering projection `U → G` is the map `k ↦ π(k)`. -/
theorem proj_derivedFactorContinuousMulEquiv [Subsingleton (centerFactor I G)]
    (k : derivedFactor I G) :
    (derivedFactorContinuousMulEquiv I G k).proj = derivedFactorMap I G k := by
  simp [derivedFactorMap_apply, centerProdDerivedProjHom_apply]

/-- When `𝔷 = 0` the finite cover `T × K → G` is `(t, k) ↦ π(k)`: the torus `T = 𝔷 ⧸ Λ` is a
point. -/
theorem torusProdDerivedCover_apply_of_subsingleton [Subsingleton (centerFactor I G)]
    (x : (Multiplicative (centerFactor I G) ⧸ deckLattice I G) × derivedFactor I G) :
    torusProdDerivedCover I G x = derivedFactorMap I G x.2 := by
  obtain ⟨t, k⟩ := x
  induction t using QuotientGroup.induction_on with
  | H z =>
    rw [torusProdDerivedCover_mk, derivedFactorMap_apply, Subsingleton.elim z 1]

variable {S : Type*} [Group S] [TopologicalSpace S] [IsTopologicalGroup S] [SimplyConnectedSpace S]
  [LocallyPathConnectedSpace S] [CompactSpace S] {p : S →ₜ* G}

/-- **A compact Lie group with a compact simply connected covering group has no torus factor.**
The covering group is the universal covering group, so the latter is compact. -/
theorem subsingleton_centerFactor_of_isCoveringMap (hp : IsCoveringMap p) :
    Subsingleton (centerFactor I G) :=
  have : CompactSpace (UniversalCover (1 : G)) :=
    hp.continuousMulEquivUniversalCover.surjective.compactSpace
      hp.continuousMulEquivUniversalCover.continuous
  subsingleton_centerFactor I G

/-- **The factor `K` is the compact simply connected covering group `S`.** For a covering
homomorphism `p : S → G` from a compact, simply connected, locally path-connected group, the
subgroup `K` integrating the derived algebra is isomorphic to `S` over `G`
(`TauCeti.UniversalCover.apply_derivedFactorContinuousMulEquivOfIsCoveringMap`). -/
noncomputable def derivedFactorContinuousMulEquivOfIsCoveringMap (hp : IsCoveringMap p) :
    derivedFactor I G ≃ₜ* S :=
  have := subsingleton_centerFactor_of_isCoveringMap I G hp
  (derivedFactorContinuousMulEquiv I G).trans hp.continuousMulEquivUniversalCover.symm

/-- Under `K ≃ₜ* S`, the covering homomorphism `p : S → G` is the map `k ↦ π(k)`. -/
@[simp]
theorem apply_derivedFactorContinuousMulEquivOfIsCoveringMap (hp : IsCoveringMap p)
    (k : derivedFactor I G) :
    p (derivedFactorContinuousMulEquivOfIsCoveringMap I G hp k) = derivedFactorMap I G k := by
  have := subsingleton_centerFactor_of_isCoveringMap I G hp
  rw [derivedFactorContinuousMulEquivOfIsCoveringMap, ContinuousMulEquiv.trans_apply,
    IsCoveringMap.continuousMulEquivUniversalCover_symm_apply_proj, coe_projHom,
    proj_derivedFactorContinuousMulEquiv]

/-- **The finite cover `T × K → G` is the compact simply connected covering group `S → G`.** For a
covering homomorphism `p : S → G` from a compact, simply connected, locally path-connected group,
the torus `T` is a point and `T × K` is isomorphic to `S` over `G`
(`TauCeti.UniversalCover.apply_torusProdDerivedCoverContinuousMulEquivOfIsCoveringMap`). -/
noncomputable def torusProdDerivedCoverContinuousMulEquivOfIsCoveringMap (hp : IsCoveringMap p) :
    (Multiplicative (centerFactor I G) ⧸ deckLattice I G) × derivedFactor I G ≃ₜ* S :=
  have := subsingleton_centerFactor_of_isCoveringMap I G hp
  have := (QuotientGroup.mk_surjective (s := deckLattice I G)).subsingleton
  letI : Unique (Multiplicative (centerFactor I G) ⧸ deckLattice I G) := uniqueOfSubsingleton 1
  (ContinuousMulEquiv.uniqueProd (Multiplicative (centerFactor I G) ⧸ deckLattice I G)
    (derivedFactor I G)).trans (derivedFactorContinuousMulEquivOfIsCoveringMap I G hp)

/-- `T × K ≃ₜ* S` forgets the point of the torus `T` and applies `K ≃ₜ* S`. -/
@[simp]
theorem torusProdDerivedCoverContinuousMulEquivOfIsCoveringMap_apply (hp : IsCoveringMap p)
    (x : (Multiplicative (centerFactor I G) ⧸ deckLattice I G) × derivedFactor I G) :
    torusProdDerivedCoverContinuousMulEquivOfIsCoveringMap I G hp x =
      derivedFactorContinuousMulEquivOfIsCoveringMap I G hp x.2 := by
  rw [torusProdDerivedCoverContinuousMulEquivOfIsCoveringMap, ContinuousMulEquiv.trans_apply,
    ContinuousMulEquiv.coe_uniqueProd]

/-- Under `T × K ≃ₜ* S`, the covering homomorphism `p : S → G` is the finite cover `T × K → G`. -/
theorem apply_torusProdDerivedCoverContinuousMulEquivOfIsCoveringMap (hp : IsCoveringMap p)
    (x : (Multiplicative (centerFactor I G) ⧸ deckLattice I G) × derivedFactor I G) :
    p (torusProdDerivedCoverContinuousMulEquivOfIsCoveringMap I G hp x) =
      torusProdDerivedCover I G x := by
  have := subsingleton_centerFactor_of_isCoveringMap I G hp
  rw [torusProdDerivedCover_apply_of_subsingleton,
    torusProdDerivedCoverContinuousMulEquivOfIsCoveringMap_apply,
    apply_derivedFactorContinuousMulEquivOfIsCoveringMap]

/-- **The finite cover `T × K → G` has as many sheets as `p : S → G`**: its kernel has the
cardinality of the kernel of the compact simply connected covering group `p`, which it is carried
to by `T × K ≃ₜ* S`. -/
theorem natCard_ker_torusProdDerivedCover_of_isCoveringMap (hp : IsCoveringMap p) :
    Nat.card (torusProdDerivedCover I G).ker = Nat.card (p : S →* G).ker := by
  let e := (torusProdDerivedCoverContinuousMulEquivOfIsCoveringMap I G hp).toMulEquiv
  have h : torusProdDerivedCover I G = (p : S →* G).comp e :=
    MonoidHom.ext fun x ↦
      (apply_torusProdDerivedCoverContinuousMulEquivOfIsCoveringMap I G hp x).symm
  rw [h, MonoidHom.ker_comp_mulEquiv, Subgroup.card_map_of_injective e.symm.injective]

end TauCeti.UniversalCover
