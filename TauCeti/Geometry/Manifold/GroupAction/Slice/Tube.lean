/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.Slice.Injective
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Logic.Equiv.PartialEquiv
import TauCeti.Topology.Algebra.ConstMulAction

/-!
# The slice theorem: tubular neighbourhoods of orbits of proper actions

Let a finite-dimensional real Lie group `G` act smoothly and properly on a manifold `M`, let `K`
be the stabilizer of a point `x`, with its closed-subgroup Lie group structure, and let
`ι : Z → M` be a smooth `K`-equivariant transverse slice at a `K`-fixed point `z₀` with
`ι z₀ = x`: the differential of `ι` at `z₀` is injective with range a complement of the orbit
tangent space `𝔤 · x`. This file proves the **slice theorem**: there is a `K`-invariant open
neighbourhood `V` of `z₀` such that the descended action map

`G ×_K V → M`, `[g, z] ↦ g • ι z`

is a diffeomorphism onto the open `G`-invariant neighbourhood `G • ι(V)` of the orbit `G • x`
(`TauCeti.BalancedProduct.exists_partialDiffeomorph_liftRightTranslation`). Its inverse is
`G`-equivariant. So a neighbourhood of every orbit of a proper action that admits such a
transverse slice is the tube `G ×_K V`, the total space of the bundle over the orbit `G ⧸ K` with
fibre the slice.

The two halves are already available: the descended map is a local diffeomorphism at `[1, z₀]`
(`TauCeti.BalancedProduct.isLocalDiffeomorphAt_liftRightTranslation_one`), and by properness it is
injective on `G ×_K V` for some neighbourhood `V` of `z₀`
(`TauCeti.BalancedProduct.exists_mem_nhds_injOn_liftRightTranslation_of_isCompl`). Being a local
diffeomorphism is an open condition, and the map intertwines the action of `G` on `G ×_K Z` with
that on `M`, so it is a local diffeomorphism at every `[g, z]` with `z` near `z₀`, by
`TauCeti.BalancedProduct.isLocalDiffeomorphAt_liftRightTranslation_of_isLocalDiffeomorphAt_one`.
Shrinking `V` to the points whose `K`-orbit stays in both neighbourhoods, which is open because the
stabilizer of a proper action is compact, makes `V` invariant. An injective local diffeomorphism on
the open set `G ×_K V` is a diffeomorphism onto its open image
(`IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn`), with `G`-equivariant inverse
(`TauCeti.BalancedProduct.exists_partialDiffeomorph_liftRightTranslation_of_injOn`, which holds for
any open `V` and any smooth equivariant `ι`).

## Main results

* `TauCeti.BalancedProduct.exists_isOpen_injOn_isLocalDiffeomorphOn_liftRightTranslation`: the
  descended action map is injective, and a local diffeomorphism, on `G ×_K V` for a `K`-invariant
  open neighbourhood `V` of `z₀`.
* `TauCeti.BalancedProduct.exists_partialDiffeomorph_liftRightTranslation_of_injOn`: an injective
  local diffeomorphism `G ×_K V → M` is a `G`-equivariant partial diffeomorphism onto `G • ι(V)`.
* `TauCeti.BalancedProduct.exists_partialDiffeomorph_liftRightTranslation`: the slice theorem
  `G ×_K V ≅ G • ι(V)` for a transverse slice at a point of a proper action.

## References

* E. Meinrenken, *Group actions on manifolds*, lecture notes, University of Toronto, 2003,
  Theorem 1.25 and its proof.
* J. J. Duistermaat and J. A. C. Kolk, *Lie Groups*, Universitext, Springer, 2000, Theorem 2.4.1.
-/

public section

open Function Set Manifold MulAction Module Topology
open scoped ContDiff Manifold

namespace TauCeti.BalancedProduct

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {G : Type*} [Group G] {K : Subgroup G} {Z : Type*} [MulAction K Z]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace G]
  [ChartedSpace H G] [LieGroup I ∞ G] [IsClosed (K : Set G)]
  {EZ HZ : Type*} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [FiniteDimensional ℝ EZ]
  [TopologicalSpace HZ] {IZ : ModelWithCorners ℝ EZ HZ} [IZ.Boundaryless] [TopologicalSpace Z]
  [ChartedSpace HZ Z] [IsManifold IZ ∞ Z] [T2Space Z]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ChartedSpace F K] [LieGroup 𝓘(ℝ, F) ∞ K] [ContMDiffSMul 𝓘(ℝ, F) I ∞ K G]
  [ContMDiffSMul 𝓘(ℝ, F) IZ ∞ K Z]
  {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M]
  [ChartedSpace HM M] [IsManifold IM ∞ M] [MulAction G M] [ContMDiffSMul I IM ∞ G M]
  {ι : Z →ₑ[((↑) : K → G)] M}

/-- **The slice map is an injective local diffeomorphism on a tube.** Let `G` act properly on `M`,
let `K` be the stabilizer of `ι z₀` for a smooth `K`-equivariant `ι : Z → M` at a `K`-fixed point
`z₀`, whose differential at `z₀` is injective with range a complement of the orbit tangent space
`𝔤 · ι z₀`, and let `dim K = dim 𝔤_{ι z₀}`. Then `[g, z] ↦ g • ι z` is injective, and a local
diffeomorphism, on the classes `[g, z]` with `z` in some `K`-invariant open neighbourhood `V` of
`z₀`. -/
theorem exists_isOpen_injOn_isLocalDiffeomorphOn_liftRightTranslation [CompleteSpace EM]
    [ProperSMul G M] (hι : ContMDiff IZ IM ∞ ι) {z₀ : Z} (hz₀ : ∀ k : K, k • z₀ = z₀)
    (hK : (K : Set G) = MulAction.stabilizer G (ι z₀)) (hinj : Injective (mfderiv IZ IM ι z₀))
    (hcompl : IsCompl ((InfinitesimalAction.fundamental I G IM M).orbitTangent (ι z₀))
      (LinearMap.range (mfderiv IZ IM ι z₀).toLinearMap))
    (hF : finrank ℝ F = finrank ℝ ((InfinitesimalAction.fundamental I G IM M).isotropy (ι z₀))) :
    letI := rightTranslationChartedSpace K Z I IZ F
    ∃ V : Set Z, IsOpen V ∧ z₀ ∈ V ∧ (∀ k : K, ∀ z ∈ V, k • z ∈ V) ∧
      InjOn (liftRightTranslation ι) {y | ∃ g, ∃ z ∈ V, y = mk K (K.toRightTranslation g) z} ∧
      IsLocalDiffeomorphOn 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ)) IM ∞
        (liftRightTranslation ι) {y | ∃ g, ∃ z ∈ V, y = mk K (K.toRightTranslation g) z} := by
  let _ := rightTranslationChartedSpace K Z I IZ F
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have := ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, F)) (I' := IZ) (G := K) (M := Z) ∞
  have : CompactSpace K := isCompact_iff_compactSpace.mp
    (hK ▸ ProperSMul.isCompact_stabilizer (G := G) (ι z₀))
  have hmk : Continuous fun z : Z ↦ mk K (K.toRightTranslation 1) z :=
    isOpenQuotientMap_mk_toRightTranslation.continuous.comp (continuous_const.prodMk continuous_id)
  -- The map is a local diffeomorphism at `[1, z]` for `z` in a neighbourhood `S` of `z₀`.
  set S := {z | IsLocalDiffeomorphAt 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ)) IM ∞
    (liftRightTranslation ι) (mk K (K.toRightTranslation 1) z)}
  have hS : S ∈ 𝓝 z₀ := hmk.continuousAt.preimage_mem_nhds
    (isLocalDiffeomorphAt_liftRightTranslation_one hι hinj hcompl hF).eventually
  -- By properness it is injective on `G ×_K V₁` for a neighbourhood `V₁` of `z₀`.
  obtain ⟨V₁, hV₁, hinj₁⟩ :=
    exists_mem_nhds_injOn_liftRightTranslation_of_isCompl hι hz₀ hK hinj hcompl hF
  -- `V` is the set of points whose `K`-orbit lies in the interior of both neighbourhoods; it is
  -- open because `K` is compact.
  set V := {z : Z | ∀ k : K, k • z ∈ interior (V₁ ∩ S)}
  have hVV₁ : ∀ z ∈ V, z ∈ V₁ ∧ z ∈ S := fun z hz ↦ interior_subset (one_smul K z ▸ hz 1)
  refine ⟨V, isOpen_setOf_forall_smul_mem isOpen_interior,
    fun k ↦ by simpa [hz₀ k] using mem_interior_iff_mem_nhds.2 (Filter.inter_mem hV₁ hS),
    fun k z hz k' ↦ by simpa [smul_smul] using hz (k' * k), hinj₁.mono ?_, ?_⟩
  · rintro _ ⟨g, z, hz, rfl⟩
    exact ⟨g, z, (hVV₁ z hz).1, rfl⟩
  · -- Along the orbit of `[1, z]` the map is a local diffeomorphism by equivariance.
    rintro ⟨_, g, z, hz, rfl⟩
    exact isLocalDiffeomorphAt_liftRightTranslation_of_isLocalDiffeomorphAt_one (hVV₁ z hz).2 g

omit [IsManifold IM ∞ M] [ContMDiffSMul I IM ∞ G M] in
/-- **An injective local diffeomorphism on a tube is an equivariant partial diffeomorphism.** Let
`V` be an open subset of `Z` such that `[g, z] ↦ g • ι z` is injective, and a local diffeomorphism,
on the classes `[g, z]` with `z ∈ V`. Then there is a partial diffeomorphism `Φ` of `G ×_K Z` into
`M` such that

* `Φ` is the descended action map `[g, z] ↦ g • ι z`;
* its source is the open subset `G ×_K V` of the classes `[g, z]` with `z ∈ V`;
* its target is the `G`-invariant set `G • ι(V)`;
* its inverse is `G`-equivariant. -/
theorem exists_partialDiffeomorph_liftRightTranslation_of_injOn
    [Nonempty (BalancedProduct K K.RightTranslation Z)] {V : Set Z} (hV : IsOpen V)
    (hinj : InjOn (liftRightTranslation ι)
      {y | ∃ g, ∃ z ∈ V, y = mk K (K.toRightTranslation g) z})
    (hloc : letI := rightTranslationChartedSpace K Z I IZ F
      IsLocalDiffeomorphOn 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ)) IM ∞
        (liftRightTranslation ι) {y | ∃ g, ∃ z ∈ V, y = mk K (K.toRightTranslation g) z}) :
    letI := rightTranslationChartedSpace K Z I IZ F
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ)) IM
        (BalancedProduct K K.RightTranslation Z) M ∞,
      ⇑Φ = liftRightTranslation ι ∧
      Φ.source = {y | ∃ g, ∃ z ∈ V, y = mk K (K.toRightTranslation g) z} ∧
      Φ.target = {x | ∃ g : G, ∃ z ∈ V, x = g • ι z} ∧
      ∀ g : G, ∀ x ∈ Φ.target, Φ.symm (g • x) = g • Φ.symm x := by
  let _ := rightTranslationChartedSpace K Z I IZ F
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have := ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, F)) (I' := IZ) (G := K) (M := Z) ∞
  set Φ := hloc.partialDiffeomorphOfInjOn (isOpen_setOf_exists_mk_toRightTranslation hV) hinj
  have hΦ : ⇑Φ = liftRightTranslation ι := hloc.coe_partialDiffeomorphOfInjOn _ hinj
  have hsource : Φ.source = {y | ∃ g, ∃ z ∈ V, y = mk K (K.toRightTranslation g) z} :=
    hloc.partialDiffeomorphOfInjOn_source _ hinj
  have htarget : Φ.target = {x | ∃ g : G, ∃ z ∈ V, x = g • ι z} := by
    rw [hloc.partialDiffeomorphOfInjOn_target _ hinj]
    ext x
    constructor
    · rintro ⟨_, ⟨g, z, hz, rfl⟩, rfl⟩
      exact ⟨g, z, hz, liftRightTranslation_mk ι g z⟩
    · rintro ⟨g, z, hz, rfl⟩
      exact ⟨_, ⟨g, z, hz, rfl⟩, liftRightTranslation_mk ι g z⟩
  refine ⟨Φ, hΦ, hsource, htarget, fun g x hx ↦
    (Φ.toPartialEquiv.symm_map_of_intertwines (f := (g • ·)) (A := (g • ·)) ?_ hx).2⟩
  -- The inverse is equivariant: `Φ` is, and `G ×_K V` is `G`-invariant.
  rw [hsource]
  rintro _ ⟨g', z, hz, rfl⟩
  refine ⟨⟨g * g', z, hz, smul_mk_toRightTranslation g g' z⟩, ?_⟩
  rw [hΦ, liftRightTranslation_smul]

/-- **The slice theorem.** Let `G` act properly on `M`, let `K` be the stabilizer of `ι z₀` for a
smooth `K`-equivariant `ι : Z → M` at a `K`-fixed point `z₀`, whose differential at `z₀` is
injective with range a complement of the orbit tangent space `𝔤 · ι z₀`, and let
`dim K = dim 𝔤_{ι z₀}`, as for the stabilizer with its closed-subgroup structure. Then there are a
`K`-invariant open neighbourhood `V` of `z₀` and a partial diffeomorphism `Φ` of `G ×_K Z` into
`M` such that

* `Φ` is the descended action map `[g, z] ↦ g • ι z`;
* its source is the open subset `G ×_K V` of the classes `[g, z]` with `z ∈ V`;
* its target is the open `G`-invariant neighbourhood `G • ι(V)` of the orbit `G • ι z₀`;
* its inverse is `G`-equivariant.

So `[g, z] ↦ g • ι z` is a `G`-equivariant diffeomorphism `G ×_K V ≅ G • ι(V)`. -/
theorem exists_partialDiffeomorph_liftRightTranslation [CompleteSpace EM] [ProperSMul G M]
    (hι : ContMDiff IZ IM ∞ ι) {z₀ : Z} (hz₀ : ∀ k : K, k • z₀ = z₀)
    (hK : (K : Set G) = MulAction.stabilizer G (ι z₀)) (hinj : Injective (mfderiv IZ IM ι z₀))
    (hcompl : IsCompl ((InfinitesimalAction.fundamental I G IM M).orbitTangent (ι z₀))
      (LinearMap.range (mfderiv IZ IM ι z₀).toLinearMap))
    (hF : finrank ℝ F = finrank ℝ ((InfinitesimalAction.fundamental I G IM M).isotropy (ι z₀))) :
    letI := rightTranslationChartedSpace K Z I IZ F
    ∃ (V : Set Z) (Φ : PartialDiffeomorph 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ)) IM
        (BalancedProduct K K.RightTranslation Z) M ∞),
      IsOpen V ∧ z₀ ∈ V ∧ (∀ k : K, ∀ z ∈ V, k • z ∈ V) ∧
      ⇑Φ = liftRightTranslation ι ∧
      Φ.source = {y | ∃ g, ∃ z ∈ V, y = mk K (K.toRightTranslation g) z} ∧
      Φ.target = {x | ∃ g : G, ∃ z ∈ V, x = g • ι z} ∧
      ∀ g : G, ∀ x ∈ Φ.target, Φ.symm (g • x) = g • Φ.symm x := by
  let _ := rightTranslationChartedSpace K Z I IZ F
  obtain ⟨V, hV, hz₀V, hVinv, hinjW, hloc⟩ :=
    exists_isOpen_injOn_isLocalDiffeomorphOn_liftRightTranslation hι hz₀ hK hinj hcompl hF
  have : Nonempty (BalancedProduct K K.RightTranslation Z) := ⟨mk K (K.toRightTranslation 1) z₀⟩
  obtain ⟨Φ, hΦ⟩ := exists_partialDiffeomorph_liftRightTranslation_of_injOn hV hinjW hloc
  exact ⟨V, Φ, hV, hz₀V, hVinv, hΦ⟩

end TauCeti.BalancedProduct
