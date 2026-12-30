/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.Slice.Tube
import TauCeti.Geometry.Manifold.GroupAction.EquivariantSlice
import TauCeti.Geometry.Manifold.Submersion.Basic

/-!
# Tubes around orbits with a prescribed linear slice

Let a finite-dimensional real Lie group `G` act smoothly and properly on a manifold `M`, let `p` be
a point with stabilizer `K = G_p`, and let `Z` be a finite-dimensional representation of `K`. A
`K`-equivariant linear map `L : Z → T_p M`,

`L (k • z) = dk_p (L z)`,

which is injective with range a complement of the orbit tangent space `𝔤 · p`, is a linear model
of a slice at `p`. This file realizes it by an actual slice and the resulting tube.

**The slice.** For any compact Lie group `K` acting smoothly on `M` with fixed point `p`, and
smoothly and linearly on `Z`, an equivariant linear `L : Z → T_p M` is the differential at `0` of
a smooth `K`-equivariant map `ι : Z → M` with `ι 0 = p`
(`TauCeti.exists_equivariant_contMDiff_mfderiv_eq`, in
`TauCeti.Geometry.Manifold.GroupAction.EquivariantSlice`); the stabilizer of a point of a proper
action is such a group. It is `ι z = e⁻¹ (χ z • L z)`, where
`e` is a Bochner chart at `p`, in which `K` acts linearly by `k ↦ dk_p`
(`TauCeti.exists_equivariant_contMDiff_chart_of_compactSpace`), and `χ` is a smooth
`K`-invariant cutoff equal to `1` near `0` that keeps `χ z • L z` inside a ball in the target of
`e` (`TauCeti.exists_invariant_cutoff_smul_mem_ball`). Unlike `e⁻¹ ∘ L`, this
map is defined and `K`-equivariant on the whole of `Z`, so the action map `[g, z] ↦ g • ι z` is
defined on all of `G ×_K Z`.

**The tube.** By the slice theorem (`TauCeti.exists_isLinearSlice_of_finiteDimensional`), `ι`
restricts to a linear slice on a `K`-invariant open neighbourhood `V` of `0`, which is the fibre of
a tube (`TauCeti.IsLinearSlice.exists_partialDiffeomorph_liftRightTranslation`): a `G`-equivariant
diffeomorphism `Φ : G ×_K V ≅ G • ι(V)`, `Φ [g, z] = g • ι z`, with `Φ [1, 0] = p`. Its
differential at `[1, 0]`
is prescribed by `L`: for the projection `q : G × Z → G ×_K Z`,

`dΦ_{[1, 0]} (dq_{(1, 0)} (ξ, z)) = ξ_M(p) + L z`

(`TauCeti.BalancedProduct.exists_partialDiffeomorph_liftRightTranslation_mfderiv_eq`). This is the
general formula `dΦ_{[1, z₀]} (dq (ξ, v)) = ξ_M(ι z₀) + dι_{z₀} v` for the descended action map of
any smooth equivariant `ι`
(`TauCeti.BalancedProduct.mfderiv_liftRightTranslation_mfderiv_quotientMk_one`, in
`TauCeti.Geometry.Manifold.GroupAction.Slice.Theorem`).

So a linear identification of `T_p M` with the tangent space of a model `G ×_K Z` at `[1, 0]`,
which sends the orbit directions `ξ` to `ξ_M(p)` and the fibre directions by an equivariant `L`,
is the differential of a `G`-equivariant tube. For a Hamiltonian action, the linear normal form
at `p` is such an identification for the local model `G ×_K (𝔪* × V)`; this tube is the
comparison of that model with a neighbourhood of the orbit through `p`, matching the symplectic
tensor at `p`.

**Transporting a linear slice.** A linear map `A : T_p M → T_q N` which sends each orbit
direction `ξ_M(p)` to `ξ_N(q)` carries the orbit tangent space `𝔤 · p` onto `𝔤 · q`
(`TauCeti.orbitTangent_fundamental_eq_map`), and if `A` is injective, `p` and `q` have the same
isotropy algebra (`TauCeti.isotropy_fundamental_eq_of_apply_fundamental_eq`); both are in
`TauCeti.Geometry.Lie.FundamentalVectorField`. If `A` is an isomorphism, `A ∘ L` is a complement
of `𝔤 · q` whenever `L` is one of `𝔤 · p` (`TauCeti.isCompl_orbitTangent_range_comp`). If `A` also
intertwines the tangent representations of `K`, then so does `A ∘ L`
(`TauCeti.comp_smul_eq_mfderiv_smul_comp`). Thus `A ∘ L` is a linear slice at `q`, and the two
tubes can be compared on the common model `G ×_K Z`: at `[1, 0]` the differential of the second is
`A` composed with that of the first
(`TauCeti.BalancedProduct.exists_partialDiffeomorph_pair_mfderiv_eq_comp`).

## Main results

* `TauCeti.BalancedProduct.exists_partialDiffeomorph_liftRightTranslation_mfderiv_eq`: the tube
  `G ×_K V ≅ G • ι(V)` of a proper action with prescribed differential at `[1, 0]`.
* `ProperSMul.exists_partialDiffeomorph_liftRightTranslation`: the slice theorem at a point `x`
  of a proper action, with `K = G_x` and a linear slice `V` complementary to the orbit tangent
  space, on which `G_x` acts linearly.
* `TauCeti.isCompl_orbitTangent_range_comp`, `TauCeti.comp_smul_eq_mfderiv_smul_comp`: a linear
  slice composed with an isomorphism matching the orbit directions and the action of `K` is a
  linear slice.
* `TauCeti.BalancedProduct.exists_partialDiffeomorph_pair_mfderiv_eq_comp`: the tubes around two
  orbits with the same linear data, compared on the common model `G ×_K Z`.

## References

* L. Bates, E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J. Math.
  181 (1997), 201–229, §2.
* E. Meinrenken, *Group actions on manifolds*, lecture notes, University of Toronto, 2003,
  Theorem 1.25 and its proof.
-/

public section

open Function Set Manifold MulAction Module Metric
open scoped ContDiff Manifold Topology

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] {K : Subgroup G}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F K]
  [LieGroup 𝓘(ℝ, F) ∞ K]
  {EZ : Type*} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [FiniteDimensional ℝ EZ]
  [DistribMulAction K EZ] [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, EZ) ∞ K EZ]
  {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M]
  [ChartedSpace HM M] [IsManifold IM ∞ M] [MulAction G M] [ContMDiffSMul I IM ∞ G M]

namespace BalancedProduct

variable [I.Boundaryless] [IsClosed (K : Set G)] [ContMDiffSMul 𝓘(ℝ, F) I ∞ K G]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- **The tube of a proper action with a prescribed linear slice.** Let `G` act properly on `M`,
let `K` be the stabilizer of `p`, with a Lie group structure, and let `L : Z → T_p M` be an
injective linear map from a finite-dimensional representation `Z` of `K`, with range a complement
of the orbit tangent space `𝔤 · p`, intertwining the action of `K` on `Z` with its tangent
representation at `p`: `L (k • z) = dk_p (L z)`. Then there are

* a smooth `K`-equivariant slice `ι : Z → M` with `ι 0 = p` and differential `L` at `0`;
* a `K`-invariant open neighbourhood `V` of `0`;
* a partial diffeomorphism `Φ` of `G ×_K Z` into `M`, the descended action map
  `[g, z] ↦ g • ι z` on the source `G ×_K V`, with target the open `G`-invariant neighbourhood
  `G • ι(V)` of the orbit `G • p` and `G`-equivariant inverse,

such that the differential of `Φ` at `[1, 0]` is prescribed by `L`: for the projection
`q : G × Z → G ×_K Z`, `dΦ_{[1, 0]} (dq_{(1, 0)} (ξ, z)) = ξ_M(p) + L z`. -/
theorem exists_partialDiffeomorph_liftRightTranslation_mfderiv_eq [CompleteSpace EM]
    [IM.Boundaryless] [ProperSMul G M] {p : M} (hK : (K : Set G) = stabilizer G p)
    (L : EZ →L[ℝ] TangentSpace IM p) (hLinj : Injective L)
    (hLc : IsCompl ((InfinitesimalAction.fundamental I G IM M).orbitTangent p)
      (LinearMap.range L.toLinearMap))
    (hL : ∀ (k : K) (z : EZ), L (k • z) = mfderiv IM IM (fun y : M ↦ (k : G) • y) p (L z)) :
    letI := rightTranslationChartedSpace K EZ I 𝓘(ℝ, EZ) F
    ∃ (ι : EZ →ₑ[((↑) : K → G)] M) (V : Set EZ)
      (Φ : PartialDiffeomorph 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ)) IM
        (BalancedProduct K K.RightTranslation EZ) M ∞),
      ContMDiff 𝓘(ℝ, EZ) IM ∞ ι ∧ ι 0 = p ∧ mfderiv 𝓘(ℝ, EZ) IM ι 0 = L ∧
      IsOpen V ∧ (0 : EZ) ∈ V ∧ (∀ k : K, ∀ z ∈ V, k • z ∈ V) ∧
      ⇑Φ = liftRightTranslation ι ∧
      Φ.source = {y | ∃ g, ∃ z ∈ V, y = mk K (K.toRightTranslation g) z} ∧
      Φ.target = {x | ∃ g : G, ∃ z ∈ V, x = g • ι z} ∧
      (∀ g : G, ∀ x ∈ Φ.target, Φ.symm (g • x) = g • Φ.symm x) ∧
      ∀ (ξ : GroupLieAlgebra I G) (z : EZ),
        mfderiv 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ)) IM Φ
            (mk K (K.toRightTranslation 1) 0)
            (mfderiv (I.prod 𝓘(ℝ, EZ)) 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ))
              (Quotient.mk (MulAction.orbitRel K (K.RightTranslation × EZ)))
              (K.toRightTranslation 1, 0) (ξ, z)) =
          InfinitesimalAction.fundamental I G IM M ξ p + L z := by
  let _ := rightTranslationChartedSpace K EZ I 𝓘(ℝ, EZ) F
  have : T2Space G := ModelWithCorners.t2Space_of_lieGroup (I := I) ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : CompactSpace K := isCompact_iff_compactSpace.mp
    (hK ▸ ProperSMul.isCompact_stabilizer (G := G) p)
  -- `K` acts smoothly on `M` through the inclusion `K → G`, and fixes `p`.
  have : ContMDiffSMul 𝓘(ℝ, F) IM ∞ K M := MulAction.contMDiffSMul_compHom (f := K.subtype)
    (SetLike.contMDiff_subtypeVal_of_contMDiffSMul (I := I) K)
  have hp (k : K) : k • p = p := by
    have hk : (k : G) ∈ (stabilizer G p : Set G) := hK ▸ k.property
    exact MulAction.mem_stabilizer_iff.1 hk
  obtain ⟨ι, hι, rfl, hιL, hιK⟩ := exists_equivariant_contMDiff_mfderiv_eq 𝓘(ℝ, F) hp L hL
  let ι' : EZ →ₑ[((↑) : K → G)] M := ⟨ι, hιK⟩
  -- `⇑ι'` is `ι` by definition, so the slice data transfer to `ι'` unchanged.
  have hι'L : mfderiv 𝓘(ℝ, EZ) IM ι' 0 = L := hιL
  have := ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, F)) (I' := 𝓘(ℝ, EZ)) (G := K) (M := EZ) ∞
  -- `ι` restricts to a linear slice on `V`, which is the fibre of the tube `Φ`.
  obtain ⟨V, hV⟩ := exists_isLinearSlice_of_finiteDimensional (I := I) (σ := ι')
    (.of_forall fun z ↦ hι.contMDiffAt) (.of_forall fun z k ↦ hιK k z) hK
    (by rw [hι'L]; exact hLinj) (by rw [hι'L]; exact hLc)
  obtain ⟨Φ, hΦ, hsource, htarget, hsymm⟩ :=
    hV.exists_partialDiffeomorph_liftRightTranslation (F := F)
  refine ⟨ι', V, Φ, hι, rfl, hιL, hV.isOpen, hV.zero_mem, hV.smul_mem, hΦ, hsource, htarget,
    hsymm, fun ξ z ↦ ?_⟩
  rw [hΦ, mfderiv_liftRightTranslation_mfderiv_quotientMk_one (ι := ι') hι 0 ξ z, hι'L]
  -- `ι' 0` is `ι 0` by definition.
  rfl

end BalancedProduct

/-! ### The slice theorem at a point of a proper action -/

section Proper

variable [I.Boundaryless] [FiniteDimensional ℝ E] [IM.Boundaryless] [FiniteDimensional ℝ EM]
  [ProperSMul G M]

variable (I IM)

include I IM in
/-- **The tube around an orbit, with a linear slice.** Let `x` be a point of a proper smooth action
of a finite-dimensional real Lie group, whose stabilizer `K = G_x` is a Lie group modelled on a
finite-dimensional space `F` and acting smoothly on `G`, for instance with the structure of the
closed-subgroup theorem `TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed`. Then `K` acts smoothly
and linearly on a subspace `V` of the model space of `M` that is complementary to the orbit tangent
space at `x` and on which `K` acts by the restriction of its tangent representation at `x`. There
are a smooth `K`-equivariant map `ι : V → M` with `ι 0 = x` and differential at `0` the inclusion
of `V`, an open `K`-invariant neighbourhood `W` of `0` in `V`, and a `G`-equivariant partial
diffeomorphism from the manifold `G ×_K V` to `M` acting as `[g, v] ↦ g • ι v`, with source
`G ×_K W` and target `G • ι(W)`. This is the slice theorem with the linear slice `V`. -/
theorem _root_.ProperSMul.exists_partialDiffeomorph_liftRightTranslation (x : M)
    [FiniteDimensional ℝ F] [ChartedSpace F (stabilizer G x)]
    [LieGroup 𝓘(ℝ, F) ∞ (stabilizer G x)] [ContMDiffSMul 𝓘(ℝ, F) I ∞ (stabilizer G x) G] :
    haveI : T2Space G := I.t2Space_of_lieGroup ∞
    haveI : IsClosed (stabilizer G x : Set G) := (ProperSMul.isCompact_stabilizer x).isClosed
    ∃ (V : Submodule ℝ EM) (_ : DistribMulAction (stabilizer G x) V)
      (_ : ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ (stabilizer G x) V),
      IsCompl ((InfinitesimalAction.fundamental I G IM M).orbitTangent x)
        (LinearMap.range (V.subtypeL : V →L[ℝ] TangentSpace IM x).toLinearMap) ∧
      (∀ (k : stabilizer G x) (v : V),
        V.subtypeL (k • v) = mfderiv IM IM (fun y : M ↦ (k : G) • y) x (V.subtypeL v)) ∧
      letI := BalancedProduct.rightTranslationChartedSpace (stabilizer G x) V I 𝓘(ℝ, V) F
      ∃ (ι : V →ₑ[((↑) : stabilizer G x → G)] M) (W : Set V)
        (Φ : PartialDiffeomorph 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × V)) IM
          (BalancedProduct (stabilizer G x) (stabilizer G x).RightTranslation V) M ∞),
        ContMDiff 𝓘(ℝ, V) IM ∞ ι ∧ ι 0 = x ∧ mfderiv 𝓘(ℝ, V) IM ι 0 = V.subtypeL ∧
        IsOpen W ∧ (0 : V) ∈ W ∧ (∀ k : stabilizer G x, ∀ v ∈ W, k • v ∈ W) ∧
        ⇑Φ = BalancedProduct.liftRightTranslation ι ∧
        Φ.source = {y | ∃ g, ∃ v ∈ W,
          y = BalancedProduct.mk (stabilizer G x) ((stabilizer G x).toRightTranslation g) v} ∧
        Φ.target = {y | ∃ g : G, ∃ v ∈ W, y = g • ι v} ∧
        ∀ g : G, ∀ y ∈ Φ.target, Φ.symm (g • y) = g • Φ.symm y := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have hKc : IsCompact (stabilizer G x : Set G) := ProperSMul.isCompact_stabilizer x
  have : IsClosed (stabilizer G x : Set G) := hKc.isClosed
  -- A complement `V` of the orbit tangent space, on which `K` acts smoothly and linearly by the
  -- restricted tangent representation.
  obtain ⟨V, _, hVs, hVc, hVK⟩ :=
    exists_contMDiffSMul_isCompl_orbitTangent_of_isCompact_stabilizer (I' := IM) I hKc (F := F)
  -- The slice theorem for the linear slice `V ⊆ T_x M`.
  obtain ⟨ι, W, Φ, hι, hι0, hιL, hW, h0W, hWK, hΦ, hsource, htarget, hΦsymm, -⟩ :=
    BalancedProduct.exists_partialDiffeomorph_liftRightTranslation_mfderiv_eq (I := I)
      (K := stabilizer G x) (F := F) (p := x) rfl V.subtypeL Subtype.val_injective hVc hVK
  exact ⟨V, _, hVs, hVc, hVK, ι, W, Φ, hι, hι0, hιL, hW, h0W, hWK, hΦ, hsource, htarget, hΦsymm⟩

end Proper

/-! ### Transporting a linear slice along an isomorphism -/

section Transport

variable [CompleteSpace E] [CompleteSpace EM]
  {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [CompleteSpace EN]
  [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N]
  [ChartedSpace HN N] [IsManifold IN ∞ N] [MulAction G N] [ContMDiffSMul I IN ∞ G N]
  {p : M} {q : N}

omit [ChartedSpace F K] [LieGroup 𝓘(ℝ, F) ∞ K] [FiniteDimensional ℝ EZ] [DistribMulAction K EZ]
  [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, EZ) ∞ K EZ] in
/-- If the range of `L : Z → T_p M` is a complement of the orbit tangent space `𝔤 · p`, and the
linear isomorphism `A : T_p M ≃ T_q N` sends each orbit direction `ξ_M(p)` to `ξ_N(q)`, then the
range of `A ∘ L` is a complement of `𝔤 · q`. -/
theorem isCompl_orbitTangent_range_comp {A : TangentSpace IM p ≃L[ℝ] TangentSpace IN q}
    {L : EZ →L[ℝ] TangentSpace IM p}
    (hLc : IsCompl ((InfinitesimalAction.fundamental I G IM M).orbitTangent p)
      (LinearMap.range L.toLinearMap))
    (hAG : ∀ ξ : GroupLieAlgebra I G, A (InfinitesimalAction.fundamental I G IM M ξ p) =
      InfinitesimalAction.fundamental I G IN N ξ q) :
    IsCompl ((InfinitesimalAction.fundamental I G IN N).orbitTangent q)
      (LinearMap.range ((A : TangentSpace IM p →L[ℝ] TangentSpace IN q).comp L).toLinearMap) := by
  rw [orbitTangent_fundamental_eq_map (A := A.toContinuousLinearMap) hAG]
  exact LinearMap.range_comp L.toLinearMap A.toLinearEquiv.toLinearMap ▸
    Submodule.isCompl_map A.toLinearEquiv hLc

omit [TopologicalSpace G] [CompleteSpace E] [CompleteSpace EM] [CompleteSpace EN]
  [ChartedSpace F K] [LieGroup 𝓘(ℝ, F) ∞ K] [FiniteDimensional ℝ EZ]
  [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, EZ) ∞ K EZ] [IsManifold IM ∞ M] [IsManifold IN ∞ N] in
/-- If `L : Z → T_p M` intertwines the action of `K` on `Z` with its tangent representation at
`p`, and the linear map `A : T_p M → T_q N` intertwines the tangent representations of `K` at `p`
and `q`, then `A ∘ L` intertwines the action on `Z` with the tangent representation at `q`. -/
theorem comp_smul_eq_mfderiv_smul_comp {A : TangentSpace IM p →L[ℝ] TangentSpace IN q}
    {L : EZ →L[ℝ] TangentSpace IM p}
    (hL : ∀ (k : K) (z : EZ), L (k • z) = mfderiv IM IM (fun y : M ↦ (k : G) • y) p (L z))
    (hAK : ∀ (k : K) (v : TangentSpace IM p),
      A (mfderiv IM IM (fun y : M ↦ (k : G) • y) p v) =
        mfderiv IN IN (fun y : N ↦ (k : G) • y) q (A v)) (k : K) (z : EZ) :
    A.comp L (k • z) = mfderiv IN IN (fun y : N ↦ (k : G) • y) q (A.comp L z) :=
  (congrArg A (hL k z)).trans (hAK k (L z))

end Transport

/-! ### Two tubes with the same linear data -/

namespace BalancedProduct

variable [I.Boundaryless] [IsClosed (K : Set G)] [ContMDiffSMul 𝓘(ℝ, F) I ∞ K G]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ EM] [IM.Boundaryless]
  [ProperSMul G M]
  {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [IN.Boundaryless] {N : Type*}
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N] [MulAction G N]
  [ContMDiffSMul I IN ∞ G N] [ProperSMul G N]

/-- **Two tubes with the same linear data.** Let `p ∈ M` and `q ∈ N` be points of proper smooth
actions with the same stabilizer `K`, with a Lie group structure, let `L : Z → T_p M` be a linear
slice at `p`, and let `A : T_p M ≃ T_q N` be a linear isomorphism which sends `ξ_M(p)` to `ξ_N(q)`
and intertwines the tangent representations of `K`. Then the tubes with the linear slices `L` and
`A ∘ L` (`TauCeti.BalancedProduct.exists_partialDiffeomorph_liftRightTranslation_mfderiv_eq`) are
smooth `G`-equivariant partial diffeomorphisms `Φ₁` and `Φ₂` from `G ×_K Z` into `M` and `N`, with
invariant sources containing `y₀ = [1, 0]`, such that `Φ₁ y₀ = p`, `Φ₂ y₀ = q` and
`dΦ₂_{y₀} = A ∘ dΦ₁_{y₀}`. -/
theorem exists_partialDiffeomorph_pair_mfderiv_eq_comp {p : M} {q : N}
    (hKp : (K : Set G) = stabilizer G p) (hKq : (K : Set G) = stabilizer G q)
    (L : EZ →L[ℝ] TangentSpace IM p) (hLinj : Injective L)
    (hLc : IsCompl ((InfinitesimalAction.fundamental I G IM M).orbitTangent p)
      (LinearMap.range L.toLinearMap))
    (hL : ∀ (k : K) (z : EZ), L (k • z) = mfderiv IM IM (fun y : M ↦ (k : G) • y) p (L z))
    (A : TangentSpace IM p ≃L[ℝ] TangentSpace IN q)
    (hAK : ∀ (k : K) (v : TangentSpace IM p),
      A (mfderiv IM IM (fun y : M ↦ (k : G) • y) p v) =
        mfderiv IN IN (fun y : N ↦ (k : G) • y) q (A v))
    (hAG : ∀ ξ : GroupLieAlgebra I G, A (InfinitesimalAction.fundamental I G IM M ξ p) =
      InfinitesimalAction.fundamental I G IN N ξ q) :
    letI := rightTranslationChartedSpace K EZ I 𝓘(ℝ, EZ) F
    ∃ (Φ₁ : PartialDiffeomorph 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ)) IM
        (BalancedProduct K K.RightTranslation EZ) M ∞)
      (Φ₂ : PartialDiffeomorph 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ)) IN
        (BalancedProduct K K.RightTranslation EZ) N ∞),
      ContMDiff 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ)) IM ∞ Φ₁ ∧
      ContMDiff 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ)) IN ∞ Φ₂ ∧
      (∀ (g : G) (y : BalancedProduct K K.RightTranslation EZ), Φ₁ (g • y) = g • Φ₁ y) ∧
      (∀ (g : G) (y : BalancedProduct K K.RightTranslation EZ), Φ₂ (g • y) = g • Φ₂ y) ∧
      (∀ (g : G), ∀ y ∈ Φ₁.source, g • y ∈ Φ₁.source) ∧
      (∀ (g : G), ∀ y ∈ Φ₂.source, g • y ∈ Φ₂.source) ∧
      mk K (K.toRightTranslation 1) (0 : EZ) ∈ Φ₁.source ∧
      mk K (K.toRightTranslation 1) (0 : EZ) ∈ Φ₂.source ∧
      Φ₁ (mk K (K.toRightTranslation 1) 0) = p ∧ Φ₂ (mk K (K.toRightTranslation 1) 0) = q ∧
      ∀ a, mfderiv 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ)) IN Φ₂
          (mk K (K.toRightTranslation 1) 0) a =
        A (mfderiv 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ)) IM Φ₁
          (mk K (K.toRightTranslation 1) 0) a) := by
  let _ := rightTranslationChartedSpace K EZ I 𝓘(ℝ, EZ) F
  -- Tubes `G ×_K V ≅ G • ι(V)` around both orbits, with the linear slices `L` and `A ∘ L`.
  obtain ⟨ι₁, V₁, Φ₁, hι₁, hι₁0, -, -, h0V₁, -, hΦ₁, hs₁, -, -, hd₁⟩ :=
    exists_partialDiffeomorph_liftRightTranslation_mfderiv_eq (F := F) hKp L hLinj hLc hL
  obtain ⟨ι₂, V₂, Φ₂, hι₂, hι₂0, -, -, h0V₂, -, hΦ₂, hs₂, -, -, hd₂⟩ :=
    exists_partialDiffeomorph_liftRightTranslation_mfderiv_eq (F := F) hKq _
      (A.injective.comp hLinj) (isCompl_orbitTangent_range_comp hLc hAG)
      (comp_smul_eq_mfderiv_smul_comp (A := A.toContinuousLinearMap) hL hAK)
  have := isManifold_rightTranslation (K := K) (Z := EZ) (I := I) (IZ := 𝓘(ℝ, EZ)) (F := F)
  have : ContinuousSMul K EZ := ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, F)) (I' := 𝓘(ℝ, EZ)) ∞
  -- The sources `G ×_K Vᵢ` are invariant.
  have hsrc (V : Set EZ) (g : G) {y : BalancedProduct K K.RightTranslation EZ}
      (hy : ∃ h, ∃ z ∈ V, y = mk K (K.toRightTranslation h) z) :
      ∃ h, ∃ z ∈ V, g • y = mk K (K.toRightTranslation h) z := by
    obtain ⟨g', z, hz, rfl⟩ := hy
    exact ⟨g * g', z, hz, smul_mk_toRightTranslation g g' z⟩
  refine ⟨Φ₁, Φ₂, hΦ₁ ▸ contMDiff_liftRightTranslation hι₁,
    hΦ₂ ▸ contMDiff_liftRightTranslation hι₂, hΦ₁ ▸ liftRightTranslation_smul ι₁,
    hΦ₂ ▸ liftRightTranslation_smul ι₂, fun g y hy ↦ ?_, fun g y hy ↦ ?_,
    hs₁ ▸ ⟨1, 0, h0V₁, rfl⟩, hs₂ ▸ ⟨1, 0, h0V₂, rfl⟩,
    by rw [hΦ₁, liftRightTranslation_mk_one, hι₁0], by rw [hΦ₂, liftRightTranslation_mk_one, hι₂0],
    fun a ↦ ?_⟩
  · rw [hs₁] at hy ⊢
    exact hsrc V₁ g hy
  · rw [hs₂] at hy ⊢
    exact hsrc V₂ g hy
  -- On `dq (ξ, z)` the tubes have differentials `ξ_M(p) + L z` and `ξ_N(q) + A (L z)`.
  obtain ⟨⟨ξ, z⟩, rfl⟩ := (isSubmersion_quotientMk_rightTranslation (K := K) (Z := EZ) (I := I)
    (IZ := 𝓘(ℝ, EZ)) (F := F)).surjective_mfderiv (by simp) (K.toRightTranslation 1, 0) a
  have h : InfinitesimalAction.fundamental I G IN N ξ q + A (L z) =
      A (InfinitesimalAction.fundamental I G IM M ξ p + L z) := by rw [map_add, hAG ξ]
  exact (hd₂ ξ z).trans (h.trans (congrArg A (hd₁ ξ z).symm))

end BalancedProduct

end TauCeti
