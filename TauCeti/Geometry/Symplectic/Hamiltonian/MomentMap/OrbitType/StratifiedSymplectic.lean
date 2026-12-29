/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.StratifiedSpace
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.OrbitType.Stratification
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.SingularPoisson.SmoothFunctions
import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Stabilizer
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.OrbitType.Poisson.SmoothFunctions
import TauCeti.Topology.Algebra.Group.Subgroup
import TauCeti.Topology.Algebra.ProperAction.Basic

/-!
# The singular reduced space is a stratified symplectic space

Let a σ-compact Lie group `G` act smoothly and properly on a σ-compact symplectic manifold
`(M, σ)` by symplectomorphisms, with a coadjoint-equivariant moment map `μ : M → 𝔤*`, both `G` and
`M` modelled without boundary, and let the coadjoint orbit `O` of a value `c ∈ 𝔤*` be locally
closed in `𝔤*`. This file proves that the singular reduced space `X = μ⁻¹(O) / G` is a stratified
symplectic space, in the weakened sense of `TauCeti.IsStratifiedSymplecticSpace`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isStratifiedSymplecticSpace_orbitType`), for

* the decomposition by orbit types (`MulAction.orbitRel.Quotient.orbitType`), the conjugacy class
  of the stabilizers;
* the smooth functions `C^∞(X)` of Arms, Cushman and Gotay, the functions induced by smooth
  `G`-invariant functions on `M`
  (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.reducedSmoothFunctions`);
* the Poisson bracket on `C^∞(X)` induced by that of `σ`
  (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.reducedPoissonBracket`).

Every stratum of `X` is thus a symplectic manifold, with the topology induced by `X`, and
restricting the smooth functions of `X` to it is a Poisson map. No smooth structure on the whole
of `X` is used. Not proved here is the remaining condition of Sjamaar–Lerman Definition 1.12,
which `TauCeti.IsStratifiedSymplecticSpace` leaves out: that the links of the cone charts are
themselves stratified spaces.

For a compact group and the value `0`, Sjamaar and Lerman prove that the pieces are symplectic
manifolds (Theorem 2.1), that the bracket of two smooth functions is smooth (Proposition 3.1) and
that the decomposition is a stratification (Theorem 6.11). For a proper action and a locally closed
coadjoint orbit, Bates and Lerman prove that the reduced space is a locally finite union of
symplectic manifolds whose inclusions are Poisson maps (Theorem 7), and that a neighborhood of each
point is isomorphic to a neighborhood of the image of the origin in the reduced space at `0` of the
symplectic slice (Theorem 15).

**Proof.** `X` is Hausdorff since `G` acts properly on `μ⁻¹(O)`. It is σ-compact, as a
continuous image of the closed level `μ⁻¹(c)` of the σ-compact manifold `M`, and locally compact,
as the orbit space of the locally closed subset `μ⁻¹(O)` of `M`
(`sigmaCompactSpace_orbitRelQuotient_orbitPreimageSubMulAction` and
`locallyCompactSpace_orbitRelQuotient_orbitPreimageSubMulAction`, in the namespace
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`), hence paracompact. The decomposition is
cone-charted (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isConeChartedDecomposition_orbitType`),
and the reduced bracket makes `C^∞(X)` a Poisson algebra of continuous functions
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.reducedSmoothFunctionsPoissonBracket`). The
stratum of an orbit is the image of a connected component of a symplectic manifold `P / W`, the
quotient of the orbit-type piece `P` of the level `μ⁻¹(c)` of points with stabilizer `K` by the
Weyl group `W = N_{G_c}(K) / K` (`stratum_orbitType_orbitTypeStratumMap`). The piece `P` is an
embedded submanifold of `M`, `N_{G_c}(K)` is a closed subgroup of `G`, hence a Lie group, and
`P / W` carries its reduced symplectic form; its stratum map into `X` is a topological embedding
along which the smooth functions of `X` restrict to smooth functions and the reduced bracket
restricts to the Poisson bracket of the reduced form. So the image of a connected component of
`P / W` is a symplectic stratum (`TauCeti.isSymplecticStratum_image_connectedComponent`).

## Main results

* `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isStratifiedSymplecticSpace_orbitType`: the
  singular reduced space at a locally closed coadjoint orbit is a stratified symplectic space, in
  the weakened sense of `TauCeti.IsStratifiedSymplecticSpace`.

## References

* R. Sjamaar and E. Lerman, *Stratified symplectic spaces and reduction*, Ann. of Math. (2) 134
  (1991), 375–422, Definition 1.12, Theorem 2.1, Proposition 3.1 and Theorem 6.11.
* L. Bates and E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J.
  Math. 181 (1997), 201–229, Theorem 7 and Theorem 15.
* J. M. Arms, R. H. Cushman and M. J. Gotay, *A universal reduction procedure for Hamiltonian
  group actions*, in *The geometry of Hamiltonian systems*, MSRI Publ. 22, Springer, 1991, 33–51.
-/

public section

noncomputable section

open MulAction Set Topology
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm.IsEquivariantMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

universe u

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {EM : Type u} {HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [SigmaCompactSpace M]
  [MulAction G M] [ContMDiffSMul I IM ∞ G M] [ProperSMul G M] [SigmaCompactSpace G]
  [TopologicalSpace (Module.Dual ℝ (GroupLieAlgebra I G))]
  [IsModuleTopology ℝ (Module.Dual ℝ (GroupLieAlgebra I G))]
  {σ : SmoothTwoForm IM M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {c : Module.Dual ℝ (GroupLieAlgebra I G)}

/-- **The singular reduced space is a stratified symplectic space** (Sjamaar–Lerman, Theorem 2.1,
Proposition 3.1 and Theorem 6.11; Bates–Lerman, Theorems 7 and 15), in a weakened form of
Sjamaar–Lerman Definition 1.12. Let a σ-compact Lie group `G` act smoothly and properly on a
σ-compact symplectic manifold `(M, σ)` by symplectomorphisms, with an equivariant moment map `μ`,
and let the coadjoint orbit `O` of `c` be locally closed in `𝔤*`. Then the singular reduced space
`μ⁻¹(O) / G`, with its decomposition by orbit types, its smooth functions, those induced by smooth
`G`-invariant functions on `M`, and the Poisson bracket they inherit from `σ`, is a stratified
symplectic space: it is Hausdorff and paracompact, the decomposition is cone-charted, the smooth
functions form a Poisson algebra of continuous functions, every stratum is a symplectic manifold,
and restriction to a stratum is a Poisson map. As in `TauCeti.IsStratifiedSymplecticSpace`, the
condition that the links of the cone charts are stratified spaces is not part of the conclusion. -/
theorem isStratifiedSymplecticSpace_orbitType (h : σ.IsEquivariantMomentMap μ)
    (hσ : σ.IsSymplectic)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hO : IsLocallyClosed (range ((Lie.coadjointRepresentation ℝ I G).orbitMap c))) :
    IsStratifiedSymplecticSpace.{_, _, u}
      (orbitRel.Quotient.orbitType (G := G) (X := h.orbitPreimageSubMulAction c))
      (h.reducedSmoothFunctions c) (h.reducedPoissonBracket c) :=
  -- `G` acts properly on `μ⁻¹(O)`, so the orbit space is Hausdorff.
  have := IsEmbedding.subtypeVal.properSMul (X := M) (Y := h.orbitPreimageSubMulAction c)
    fun g z ↦ SubMulAction.val_smul g z
  have := h.locallyCompactSpace_orbitRelQuotient_orbitPreimageSubMulAction hO
  have := h.sigmaCompactSpace_orbitRelQuotient_orbitPreimageSubMulAction (c := c)
  { t2Space := inferInstance
    paracompactSpace := paracompact_of_locallyCompact_sigmaCompact
    isConeChartedDecomposition := h.isConeChartedDecomposition_orbitType hσ hσG hO
    continuous_of_mem := h.continuous_of_mem_reducedSmoothFunctions
    exists_poissonBracket := ⟨h.reducedSmoothFunctionsPoissonBracket c hσ hσG,
      h.coe_reducedSmoothFunctionsPoissonBracket_apply hσ hσG⟩
    isSymplecticStratum q := by
      have : T2Space G := I.t2Space_of_lieGroup ∞
      have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
      -- The orbit `q` lies in the stratum of some orbit-type piece `P` of the level `μ⁻¹(c)`, and
      -- its stratum is the image of the connected component of `P / W` through it.
      obtain ⟨K, d, s, rfl⟩ := h.exists_mem_range_orbitTypeStratumMap q
      rw [h.stratum_orbitType_orbitTypeStratumMap hO s]
      -- `K` is the stabilizer of a point of `P`, so `N_{G_c}(K)` is a closed subgroup of `G`.
      have hK : IsClosed (K : Set G) := by
        induction s using Quotient.inductionOn with | h y =>
        exact (h.mem_orbitTypeLevelSubMulAction.1 y.property).1 ▸
          (ProperSMul.isCompact_stabilizer (y : M)).isClosed
      have hN : IsClosed ((Subgroup.normalizer (K : Set G) ⊓
          (Lie.coadjointRepresentation ℝ I G).stabilizer c : Subgroup G) : Set G) := by
        rw [Subgroup.coe_inf]
        exact (Subgroup.isClosed_normalizer hK).inter
          (Lie.isClosed_stabilizer_coadjointRepresentation I c)
      let D := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN
      let := D.chartedSpace
      have := D.lieGroup
      -- `P` is an embedded submanifold of `M`, and `P / W` a symplectic manifold.
      obtain ⟨n, _, _, hP, hrange⟩ :=
        h.exists_isSmoothEmbedding_coe_orbitTypeLevelSubMulAction_of_sigmaCompactSpace (K := K)
          (d := d) (c := c) hσ.isNondegenerate fun k _ ↦ hσG k
      let := h.orbitTypeStratumChartedSpace K d c D hP
      have := h.isManifold_orbitTypeStratum D hP
      obtain ⟨η, ⟨hη, hπ⟩, -⟩ :=
        h.existsUnique_isSymplectic_mpullback_quotientMk_orbitTypeStratum D hP hσ hσG hrange
      exact isSymplecticStratum_image_connectedComponent hη
        (h.isEmbedding_orbitTypeStratumMap_of_isLocallyClosed hO)
        (fun f hf ↦ h.contMDiff_comp_orbitTypeStratumMap D hP hf)
        (fun f hf g hg ↦ h.reducedPoissonBracket_comp_orbitTypeStratumMap D hP hσ.isNondegenerate
          hσG hrange hf hg η hη.isNondegenerate hπ) s }

end TauCeti.SmoothTwoForm.IsEquivariantMomentMap
