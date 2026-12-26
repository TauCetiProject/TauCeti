/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.OrbitRelQuotient.OrbitType
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.OrbitType.Decomposition
public import TauCeti.Topology.Stratification.Conical
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import TauCeti.Geometry.Manifold.GroupAction.Slice.OrbitType.LocallyFinite
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.OrbitType.Cone.Global

/-!
# The decomposition of the singular reduced space by orbit types

Let a σ-compact Lie group `G` act smoothly and properly on a symplectic manifold `M` by
symplectomorphisms, with a coadjoint-equivariant moment map `μ : M → 𝔤*`, and let `O` be the
coadjoint orbit of a value `c ∈ 𝔤*`, assumed locally closed in `𝔤*`. The singular reduced space
`μ⁻¹(O) / G` need not be a manifold. This file assembles its local models into the theorem that
the orbit types decompose it into strata which are symplectic manifolds, with cone charts over
compact links near every orbit, as in the reduction of Sjamaar–Lerman and Bates–Lerman. No smooth
structure on the whole quotient is used. That the links are themselves stratified, as for a
stratified space in the inductive sense, is not proved here.

* **The decomposition.** The orbit type (`MulAction.orbitRel.Quotient.orbitType`), the conjugacy
  class of the stabilizers, is a cone-charted decomposition of `μ⁻¹(O) / G`
  (`isConeChartedDecomposition_orbitType`): it takes finitely many values near every orbit, and
  every orbit has a neighbourhood homeomorphic to an open subset of `ℝⁿ × C(L)`, with `C(L)` the
  open cone over a compact space `L`, in which the orbits of the same type are those over the apex
  and the type of the others depends only on the point of `L`. The strata, which are the connected
  components of the sets of orbits of a given type, are therefore locally closed, locally finite,
  and satisfy the frontier condition: a stratum which meets the closure of another one is contained
  in it (`TauCeti.IsConeChartedDecomposition.isLocallyClosed_stratum`,
  `TauCeti.IsConeChartedDecomposition.locallyFinite_stratum`,
  `TauCeti.IsConeChartedDecomposition.stratum_subset_closure_stratum`).
* **The strata are symplectic.** The reduced space is the union of the embedded images of the
  symplectic manifolds `P / W`, for `P` the set of points of `μ⁻¹(c)` with stabilizer `K` and
  `d`-dimensional space of `K`-fixed tangent vectors, and `W = N_{G_c}(K) / K`
  (`exists_mem_range_orbitTypeStratumMap`). The strata of this decomposition are the
  images of the connected components of these manifolds
  (`stratum_orbitType_orbitTypeStratumMap`).

**Proof.** The charts are those of
`exists_openPartialHomeomorph_orbitRelQuotient_prod_openCone_of_isLocallyClosed` at the points of
`μ⁻¹(O)`, and the finiteness of the types is that of the orbit types of a proper action
(`ProperSMul.exists_mem_nhds_finite_image_orbitType`). For the second point, near an
orbit of the image of `P / W` the orbits of type `(K)` lie in this image
(`eventually_mem_range_orbitTypeStratumMap`). So a connected set of orbits of type `(K)` which meets
the image lies in it, and the component can be computed in `P / W`, as the stratum map is an
embedding.

## Main results

All in the namespace `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`.

* `isConeChartedDecomposition_orbitType`: the orbit type is a cone-charted decomposition of the
  singular reduced space.
* `stratum_orbitType_orbitTypeStratumMap`: its strata are the connected components of the symplectic
  manifolds `P / W`.
* `eventually_mem_range_orbitTypeStratumMap`: the image of `P / W` is open in the set of orbits of
  type `(K)`.

## References

* R. Sjamaar and E. Lerman, *Stratified symplectic spaces and reduction*, Ann. of Math. (2) 134
  (1991), 375–422, Theorem 2.1 and Section 5.
* L. Bates and E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J.
  Math. 181 (1997), 201–229, Theorem 7, Corollary 14 and Theorem 15.
-/

public section

noncomputable section

open Filter MulAction Set Topology
open scoped ContDiff Manifold Pointwise

namespace TauCeti.SmoothTwoForm.IsEquivariantMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

universe u

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {EM : Type u} {HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [MulAction G M] [ContMDiffSMul I IM ∞ G M] [ProperSMul G M] [SigmaCompactSpace G]
  [TopologicalSpace (Module.Dual ℝ (GroupLieAlgebra I G))]
  [IsModuleTopology ℝ (Module.Dual ℝ (GroupLieAlgebra I G))]
  {σ : SmoothTwoForm IM M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {c : Module.Dual ℝ (GroupLieAlgebra I G)}

/-- **The orbit types of the singular reduced space have cone charts.** Let a σ-compact Lie group
`G` act smoothly and properly on a symplectic manifold `(M, σ)` by symplectomorphisms, with an
equivariant moment map `μ`, and let the coadjoint orbit `O` of `c` be locally closed in `𝔤*`. Then
the orbit type is a cone-charted decomposition of `μ⁻¹(O) / G`: near every orbit there are finitely
many orbit types, and every orbit has a neighbourhood homeomorphic to an open subset of
`ℝⁿ × C(L)`, for a compact space `L` depending on the orbit, with the orbits of the same type over
the apex of the cone `C(L)`, and the type of the others constant along its rays. -/
theorem isConeChartedDecomposition_orbitType (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsSymplectic)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hO : IsLocallyClosed (range ((Lie.coadjointRepresentation ℝ I G).orbitMap c))) :
    IsConeChartedDecomposition.{_, _, u}
      (orbitRel.Quotient.orbitType (G := G) (X := h.orbitPreimageSubMulAction c)) where
  exists_finite_image := ProperSMul.exists_mem_nhds_finite_image_orbitType I IM
  exists_isConicalChartAt q := by
    induction q using Quotient.inductionOn with | h p =>
    obtain ⟨p, hp⟩ := p
    -- The coadjoint orbit of `μ(p)` is that of `c`.
    have hrange := Representation.range_orbitMap_eq_of_mem_range
      (mem_preimage.1 (h.coe_orbitPreimageSubMulAction ▸ SetLike.mem_coe.2 hp))
    have hZ : h.orbitPreimageSubMulAction (μ p) = h.orbitPreimageSubMulAction c :=
      SetLike.coe_injective (by simp only [coe_orbitPreimageSubMulAction, hrange])
    obtain ⟨L, _, hL, χ, hχp, S, hχ⟩ :=
      h.exists_openPartialHomeomorph_orbitRelQuotient_prod_openCone_of_isLocallyClosed
        hσ.isClosed hσ.isNondegenerate hσG p (hrange ▸ hO)
    generalize h.orbitPreimageSubMulAction (μ p) = Z at hZ χ hχp hχ
    subst hZ
    refine ⟨_, L, _, hL, _, IsConicalChartAt.transHomeomorph_prodCongr (χ := χ)
      ⟨(hχp hp).1, fun {y} hy ↦ ?_, fun {y z} hy hz l s t hs ht hyl hzl ↦ ?_⟩
        toEuclidean.toHomeomorph⟩
    · induction y using Quotient.inductionOn with | h y =>
      rw [(hχ y y.property hy).1, orbitRel.Quotient.orbitType_mk_subMul hp]
      exact (orbitRel.Quotient.orbitType_mk_subMul_eq_mk_iff y.property).symm
    · induction y using Quotient.inductionOn with | h y =>
      induction z using Quotient.inductionOn with | h z =>
      exact ((orbitRel.Quotient.orbitType_mk_subMul_eq_mk_iff y.property).2
        ((hχ y y.property hy).2 l s hs hyl)).trans
        ((orbitRel.Quotient.orbitType_mk_subMul_eq_mk_iff z.property).2
          ((hχ z z.property hz).2 l t ht hzl)).symm

omit [I.Boundaryless] [IM.Boundaryless] [ProperSMul G M] [SigmaCompactSpace G]
  [TopologicalSpace (Module.Dual ℝ (GroupLieAlgebra I G))]
  [IsModuleTopology ℝ (Module.Dual ℝ (GroupLieAlgebra I G))] in
/-- The orbits in the stratum of `(K, d)` have orbit type `(K)`. -/
@[simp]
theorem orbitType_orbitTypeStratumMap (h : σ.IsEquivariantMomentMap μ) {K : Subgroup G} {d : ℕ}
    (s) : orbitRel.Quotient.orbitType (h.orbitTypeStratumMap K d c s) =
      Quotient.mk (orbitRel (ConjAct G) (Subgroup G)) K := by
  induction s using Quotient.inductionOn with | h x =>
  have hx := (h.mem_orbitTypeLevelSubMulAction.1 x.property).1
  rw [orbitTypeStratumMap_mk]
  exact (orbitRel.Quotient.orbitType_mk_subMul_eq_mk_iff _).2 ⟨1, by rw [hx]; ext; simp⟩

/-- **The image of `P / W` is open in the set of orbits of type `(K)`.** Near an orbit in the image
of the stratum map of `(K, d)`, the orbits of type `(K)` lie in this image, provided the coadjoint
orbit of `c` is locally closed. -/
theorem eventually_mem_range_orbitTypeStratumMap [SigmaCompactSpace M]
    (h : σ.IsEquivariantMomentMap μ)
    (hO : IsLocallyClosed (range ((Lie.coadjointRepresentation ℝ I G).orbitMap c)))
    {K : Subgroup G} {d : ℕ} (s) :
    ∀ᶠ q in 𝓝 (h.orbitTypeStratumMap K d c s),
      orbitRel.Quotient.orbitType q = Quotient.mk (orbitRel (ConjAct G) (Subgroup G)) K →
        q ∈ range (h.orbitTypeStratumMap K d c) := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := IM) ∞
  induction s using Quotient.inductionOn with | h x =>
  rw [orbitTypeStratumMap_mk]
  have hx := h.eventually_mk_mem_range_orbitTypeStratumMap_of_isLocallyClosed hO x.property
  refine mem_of_superset (isOpenMap_quotient_mk'_mul.image_mem_nhds
    (continuous_subtypeVal.continuousAt.eventually hx)) ?_
  rintro _ ⟨y, hy, rfl⟩ hyK
  exact hy y.property ((orbitRel.Quotient.orbitType_mk_subMul_eq_mk_iff y.property).1 hyK)

/-- **The strata of a singular reduced space are the components of the symplectic strata.** Let a
σ-compact Lie group `G` act smoothly and properly on a σ-compact manifold `M` with an equivariant
moment map `μ`, and let the coadjoint orbit `O` of `c` be locally closed. The stratum of a point of
`μ⁻¹(O) / G` for the stratification by orbit types is the image of a connected component of a
stratum `P / W`, where `P` is the set of points of `μ⁻¹(c)` with stabilizer `K` and `d`-dimensional
space of `K`-fixed tangent vectors, and `W = N_{G_c}(K) / K`. The stratum map is an embedding
(`isEmbedding_orbitTypeStratumMap_of_isLocallyClosed`), and `P / W` is a symplectic manifold
(`existsUnique_isSymplectic_mpullback_quotientMk_orbitTypeStratum`). -/
theorem stratum_orbitType_orbitTypeStratumMap [SigmaCompactSpace M]
    (h : σ.IsEquivariantMomentMap μ)
    (hO : IsLocallyClosed (range ((Lie.coadjointRepresentation ℝ I G).orbitMap c)))
    {K : Subgroup G} {d : ℕ} (s) :
    stratum orbitRel.Quotient.orbitType (h.orbitTypeStratumMap K d c s) =
      h.orbitTypeStratumMap K d c '' connectedComponent s := by
  -- Being in a common stratum is an equivalence relation, with open classes on a set of orbits of a
  -- given type, so a connected set of such orbits lies in one stratum.
  have hsub : stratum orbitRel.Quotient.orbitType (h.orbitTypeStratumMap K d c s) ⊆
      range (h.orbitTypeStratumMap K d c) := by
    intro q hq
    have hloc (a) (ha : a ∈ stratum orbitRel.Quotient.orbitType (h.orbitTypeStratumMap K d c s)) :
        ∀ᶠ b in 𝓝[stratum orbitRel.Quotient.orbitType (h.orbitTypeStratumMap K d c s)] a,
          ∃ (K' : Subgroup G) (d' : ℕ), a ∈ range (h.orbitTypeStratumMap K' d' c) ∧
            b ∈ range (h.orbitTypeStratumMap K' d' c) := by
      obtain ⟨K', d', r, rfl⟩ := h.exists_mem_range_orbitTypeStratumMap a
      filter_upwards [mem_nhdsWithin_of_mem_nhds (h.eventually_mem_range_orbitTypeStratumMap hO r),
        self_mem_nhdsWithin] with b hb hbs
      exact ⟨K', d', mem_range_self r, hb ((apply_eq_of_mem_stratum hbs).trans
        ((apply_eq_of_mem_stratum ha).symm.trans (h.orbitType_orbitTypeStratumMap r)))⟩
    obtain ⟨K', d', hs, hqK'⟩ := (isConnected_stratum _ _).isPreconnected.induction₂ _ hloc
      (fun _ _ _ _ _ _ ⟨K₁, d₁, ha, hb⟩ ⟨K₂, d₂, hb', hc⟩ ↦
        ⟨K₁, d₁, ha, h.range_orbitTypeStratumMap_eq_of_mem hb hb' ▸ hc⟩)
      (fun _ _ _ _ ⟨K', d', ha, hb⟩ ↦ ⟨K', d', hb, ha⟩) (mem_stratum_self _ _) hq
    exact h.range_orbitTypeStratumMap_eq_of_mem (mem_range_self s) hs ▸ hqK'
  have huniv : h.orbitTypeStratumMap K d c ⁻¹' (orbitRel.Quotient.orbitType ⁻¹'
      {orbitRel.Quotient.orbitType (h.orbitTypeStratumMap K d c s)}) = univ :=
    eq_univ_of_forall fun s' ↦ (h.orbitType_orbitTypeStratumMap s').trans
      (h.orbitType_orbitTypeStratumMap s).symm
  rw [stratum_def] at hsub ⊢
  rw [← (h.isEmbedding_orbitTypeStratumMap_of_isLocallyClosed hO).isInducing
    |>.image_connectedComponentIn_preimage hsub, huniv, connectedComponentIn_univ]

end TauCeti.SmoothTwoForm.IsEquivariantMomentMap
