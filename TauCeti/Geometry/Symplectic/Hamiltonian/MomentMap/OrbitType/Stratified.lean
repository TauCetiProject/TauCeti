/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.OrbitType.Stratification
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.SingularPoisson.SmoothFunctions
public import TauCeti.Geometry.Symplectic.Stratified
import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Stabilizer
import TauCeti.Geometry.Lie.Subgroup.Embedded
import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.Naturality
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.OrbitType.Poisson.SmoothFunctions
import TauCeti.Geometry.Symplectic.Manifold.Opens
import TauCeti.Topology.Algebra.Group.Subgroup
import TauCeti.Topology.Algebra.ProperAction.Basic

/-!
# The singular reduced space is a stratified symplectic space

Let a σ-compact Lie group `G` act smoothly and properly on a σ-compact symplectic manifold
`(M, σ)` by symplectomorphisms, with coadjoint-equivariant momentum map `μ : M → 𝔤*`, and let `O`
be the coadjoint orbit of a value `c ∈ 𝔤*`, assumed locally closed in `𝔤*`. This file proves that
the singular reduced space `X = μ⁻¹(O) / G` is a stratified symplectic space in the sense of
Sjamaar and Lerman (`TauCeti.IsStratifiedSymplecticSpace`), for the orbit type
(`MulAction.orbitRel.Quotient.orbitType`), the algebra `C^∞(X)` of smooth functions
(`reducedSmoothFunctions`) and the reduced Poisson bracket (`reducedPoissonBracket`):
`isStratifiedSymplecticSpace_orbitType`. The model space of a stratum is Euclidean and the links of
its cone charts lie in the universe of the model space of `M`.

**Proof.** `X` is Hausdorff since `G` acts properly on `μ⁻¹(O)`, the orbit type is a cone-charted
decomposition of `X` (`isConeChartedDecomposition_orbitType`), and `C^∞(X)` is a Poisson algebra of
continuous functions (`continuous_of_mem_reducedSmoothFunctions` and the laws of
`reducedPoissonBracket`). The stratum of an orbit is the image of a connected component `U` of an
orbit-type stratum `P / W` under the stratum map `j` (`stratum_orbitType_orbitTypeStratumMap`). As
`P / W` is a manifold, `U` is open in it, and it inherits the reduced symplectic form of `P / W`
(`existsUnique_isSymplectic_mpullback_quotientMk_orbitTypeStratum`). The map `j` is an embedding
(`isEmbedding_orbitTypeStratumMap_of_isLocallyClosed`), and restriction along it is a map of
Poisson algebras into the smooth functions of `P / W` (`contMDiff_comp_orbitTypeStratumMap`,
`reducedPoissonBracket_comp_orbitTypeStratumMap`), hence also into those of `U`.

## Main results

All in the namespace `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`.

* `isStratifiedSymplecticSpace_orbitType`: the singular reduced space at a locally closed coadjoint
  orbit is a stratified symplectic space.
* `exists_isSymplectic_isEmbedding_range_eq_stratum_orbitType`: its strata are symplectic
  manifolds, and restricting to them is a map of Poisson algebras.

## References

* R. Sjamaar and E. Lerman, *Stratified symplectic spaces and reduction*, Ann. of Math. (2) 134
  (1991), 375–422, Definition 1.12 and Theorem 2.1.
* L. Bates and E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J.
  Math. 181 (1997), 201–229, Theorem 15.
-/

public section

noncomputable section

open Function MulAction Set Topology
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm.IsEquivariantMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

universe u w

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {EM : Type u} {HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {M : Type w} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [MulAction G M] [ContMDiffSMul I IM ∞ G M] [ProperSMul G M] [SigmaCompactSpace G]
  [TopologicalSpace (Module.Dual ℝ (GroupLieAlgebra I G))]
  [IsModuleTopology ℝ (Module.Dual ℝ (GroupLieAlgebra I G))]
  {σ : SmoothTwoForm IM M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {c : Module.Dual ℝ (GroupLieAlgebra I G)}

/-- **The strata of the singular reduced space are symplectic manifolds.** Let a σ-compact Lie
group `G` act smoothly and properly on a σ-compact symplectic manifold `(M, σ)` by
symplectomorphisms, with an equivariant momentum map `μ`, and let the coadjoint orbit `O` of `c` be
locally closed in `𝔤*`. Then every stratum of `X = μ⁻¹(O) / G` for the orbit type is the image of a
topological embedding `j : N → X` of a symplectic manifold `(N, η)`, along which the smooth
functions on `X` pull back to smooth functions and the reduced Poisson bracket pulls back to the
Poisson bracket of `η`. -/
theorem exists_isSymplectic_isEmbedding_range_eq_stratum_orbitType [SigmaCompactSpace M]
    (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsSymplectic)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hO : IsLocallyClosed (range ((Lie.coadjointRepresentation ℝ I G).orbitMap c)))
    (q : orbitRel.Quotient G (h.orbitPreimageSubMulAction c)) :
    ∃ (n : ℕ) (N : Type w) (_ : TopologicalSpace N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N)
      (_ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ N)
      (η : SmoothTwoForm 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) N)
      (j : N → orbitRel.Quotient G (h.orbitPreimageSubMulAction c)),
      η.IsSymplectic ∧ IsEmbedding j ∧
      range j = stratum (orbitRel.Quotient.orbitType (G := G)) q ∧
      (∀ F ∈ h.reducedSmoothFunctions c,
        ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) ∞ (F ∘ j)) ∧
      ∀ F₁ ∈ h.reducedSmoothFunctions c, ∀ F₂ ∈ h.reducedSmoothFunctions c,
        h.reducedPoissonBracket c F₁ F₂ ∘ j = η.poissonBracket (F₁ ∘ j) (F₂ ∘ j) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := IM) ∞
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  obtain ⟨K, d, s, rfl⟩ := h.exists_mem_range_orbitTypeStratumMap q
  -- The piece `P` is nonempty, so `K` is the stabilizer of one of its points, hence compact.
  obtain ⟨z, -⟩ := Quotient.exists_rep s
  have hKc : IsCompact (K : Set G) :=
    (h.mem_orbitTypeLevelSubMulAction.1 z.property).1 ▸ ProperSMul.isCompact_stabilizer _
  obtain ⟨n, _, _, hP, hrange⟩ :=
    h.exists_isSmoothEmbedding_coe_orbitTypeLevelSubMulAction_of_sigmaCompactSpace (K := K)
      (d := d) (c := c) hσ.isNondegenerate fun k _ ↦ hσG k
  -- `N_{G_c}(K)` is closed, hence a Lie group by the closed-subgroup theorem.
  have hcl : IsClosed ((Subgroup.normalizer (K : Set G) ⊓
      (Lie.coadjointRepresentation ℝ I G).stabilizer c : Subgroup G) : Set G) := by
    rw [Subgroup.coe_inf]
    exact (Subgroup.isClosed_normalizer hKc.isClosed).inter
      (Lie.isClosed_stabilizer_coadjointRepresentation (I := I) c)
  let D := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hcl
  let _ := D.chartedSpace
  have := D.lieGroup
  have := D.finiteDimensional
  let C := h.orbitTypeStratumChartedSpace K d c D hP
  have := h.isManifold_orbitTypeStratum D hP
  obtain ⟨η, ⟨hη, hπ⟩, -⟩ :=
    h.existsUnique_isSymplectic_mpullback_quotientMk_orbitTypeStratum D hP hσ hσG hrange
  -- The stratum is the image of the connected component `U` of `s`, an open submanifold.
  have := @ChartedSpace.locallyConnectedSpace _ _ _ _ C _
  let U : TopologicalSpace.Opens _ := ⟨connectedComponent s, isOpen_connectedComponent⟩
  refine ⟨_, U, inferInstance, inferInstance, inferInstance,
    SmoothForm.mpullback Subtype.val contMDiff_subtypeVal η,
    h.orbitTypeStratumMap K d c ∘ Subtype.val, hη.mpullback_subtype_val U,
    (h.isEmbedding_orbitTypeStratumMap_of_isLocallyClosed hO).comp IsEmbedding.subtypeVal, ?_,
    fun F hF ↦ (h.contMDiff_comp_orbitTypeStratumMap D hP hF).comp contMDiff_subtypeVal,
    fun F₁ hF₁ F₂ hF₂ ↦ ?_⟩
  · rw [range_comp, Subtype.range_coe, TopologicalSpace.Opens.coe_mk,
      h.stratum_orbitType_orbitTypeStratumMap hO]
  · rw [← comp_assoc, ← comp_assoc, ← comp_assoc,
      h.reducedPoissonBracket_comp_orbitTypeStratumMap D hP hσ.isNondegenerate hσG hrange hF₁ hF₂
        η hη.isNondegenerate hπ]
    funext x
    rw [comp_apply, SmoothTwoForm.poissonBracket_comp_subtype_val]

/-- **The singular reduced space is a stratified symplectic space.** Let a σ-compact Lie group `G`
act smoothly and properly on a σ-compact symplectic manifold `(M, σ)` by symplectomorphisms, with
an equivariant momentum map `μ`, and let the coadjoint orbit `O` of `c` be locally closed in `𝔤*`.
Then `X = μ⁻¹(O) / G` is a stratified symplectic space for the orbit type, the algebra `C^∞(X)` of
smooth functions and the reduced Poisson bracket: it is Hausdorff, the orbit type is a cone-charted
decomposition of `X`, `C^∞(X)` is a Poisson algebra of continuous functions, and every stratum is a
symplectic manifold, restriction to which is a map of Poisson algebras. -/
theorem isStratifiedSymplecticSpace_orbitType [SigmaCompactSpace M]
    (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsSymplectic)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hO : IsLocallyClosed (range ((Lie.coadjointRepresentation ℝ I G).orbitMap c))) :
    IsStratifiedSymplecticSpace.{_, _, u}
      (orbitRel.Quotient.orbitType (G := G) (X := h.orbitPreimageSubMulAction c))
      (h.reducedSmoothFunctions c) (h.reducedPoissonBracket c) where
  t2Space :=
    have := IsEmbedding.subtypeVal.properSMul_of_isEmbedding (X := M)
      (Y := h.orbitPreimageSubMulAction c) IsEmbedding.id (fun g z ↦ SubMulAction.val_smul g z)
      fun g _ _ _ ↦ ⟨g, rfl⟩
    inferInstance
  isConeChartedDecomposition := h.isConeChartedDecomposition_orbitType hσ hσG hO
  continuous_of_mem := h.continuous_of_mem_reducedSmoothFunctions
  bracket_mem _ _ := h.reducedPoissonBracket_mem hσ.isNondegenerate hσG _ _
  bracket_add_left hF₁ hF₂ _ := h.reducedPoissonBracket_add_left hσ.isNondegenerate hF₁ hF₂
  bracket_smul_left _ _ r := h.reducedPoissonBracket_smul_left hσ.isNondegenerate r
  neg_bracket _ _ := h.neg_reducedPoissonBracket
  bracket_mul_right _ hF₂ hF₃ := h.reducedPoissonBracket_mul_right hσ.isNondegenerate hF₂ hF₃
  bracket_jacobi _ _ _ := h.reducedPoissonBracket_jacobi hσ hσG
  exists_symplectic_stratum :=
    h.exists_isSymplectic_isEmbedding_range_eq_stratum_orbitType hσ hσG hO

end TauCeti.SmoothTwoForm.IsEquivariantMomentMap
