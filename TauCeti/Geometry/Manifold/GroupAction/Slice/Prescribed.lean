/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.Slice.Tube
import TauCeti.Geometry.Manifold.GroupAction.EquivariantSlice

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
map is defined on the whole of `Z`, as the slice theorem requires.

**The tube.** The slice theorem
(`TauCeti.BalancedProduct.exists_partialDiffeomorph_liftRightTranslation`) applied to `ι` gives a
`G`-equivariant diffeomorphism `Φ : G ×_K V ≅ G • ι(V)`, `Φ [g, z] = g • ι z`, from a
`K`-invariant open neighbourhood `V` of `0`, with `Φ [1, 0] = p`. Its differential at `[1, 0]`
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

## Main results

* `TauCeti.BalancedProduct.exists_partialDiffeomorph_liftRightTranslation_mfderiv_eq`: the tube
  `G ×_K V ≅ G • ι(V)` of a proper action with prescribed differential at `[1, 0]`.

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
let `K` be the stabilizer of `p` with a Lie group structure of dimension `dim 𝔤_p`, as the
closed-subgroup structure has, and let `L : Z → T_p M` be an injective linear map from a
finite-dimensional representation `Z` of `K`, with range a complement of the orbit tangent space
`𝔤 · p`, intertwining the action of `K` on `Z` with its tangent representation at `p`:
`L (k • z) = dk_p (L z)`. Then there are

* a smooth `K`-equivariant slice `ι : Z → M` with `ι 0 = p` and differential `L` at `0`;
* a `K`-invariant open neighbourhood `V` of `0`;
* a partial diffeomorphism `Φ` of `G ×_K Z` into `M`, the descended action map
  `[g, z] ↦ g • ι z` on the source `G ×_K V`, with target the open `G`-invariant neighbourhood
  `G • ι(V)` of the orbit `G • p` and `G`-equivariant inverse,

such that the differential of `Φ` at `[1, 0]` is prescribed by `L`: for the projection
`q : G × Z → G ×_K Z`, `dΦ_{[1, 0]} (dq_{(1, 0)} (ξ, z)) = ξ_M(p) + L z`. -/
theorem exists_partialDiffeomorph_liftRightTranslation_mfderiv_eq [CompleteSpace EM]
    [IM.Boundaryless] [ProperSMul G M] {p : M} (hK : (K : Set G) = stabilizer G p)
    (hF : finrank ℝ F = finrank ℝ ((InfinitesimalAction.fundamental I G IM M).isotropy p))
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
  obtain ⟨V, Φ, hV, h0V, hVK, hΦ, hsource, htarget, hsymm⟩ :=
    exists_partialDiffeomorph_liftRightTranslation (ι := ι') hι (z₀ := 0) (fun k ↦ smul_zero k)
      hK (by rw [hι'L]; exact hLinj) (by rw [hι'L]; exact hLc) hF
  refine ⟨ι', V, Φ, hι, rfl, hιL, hV, h0V, hVK, hΦ, hsource, htarget, hsymm, fun ξ z ↦ ?_⟩
  rw [hΦ, mfderiv_liftRightTranslation_mfderiv_quotientMk_one (ι := ι') hι 0 ξ z, hι'L]
  -- `ι' 0` is `ι 0` by definition.
  rfl

end BalancedProduct

end TauCeti
