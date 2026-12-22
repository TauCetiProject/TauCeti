/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.BalancedProduct
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Geometry.Lie.FundamentalVectorField
import Mathlib.Geometry.Manifold.Algebra.SMul
import TauCeti.Geometry.Manifold.GroupAction.TransverseSlice
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Diffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Logic.Equiv.PartialEquiv

/-!
# The action map of a balanced product is a local diffeomorphism

Let a finite-dimensional real Lie group `G` act smoothly on a manifold `M`, let `K` be a closed
subgroup of `G` acting smoothly on a manifold `Z`, and let `ι : Z → M` be a smooth `K`-equivariant
map. The action map `[g, z] ↦ g • ι z` descends from `G × Z` to the balanced product `G ×_K Z`
(`TauCeti.BalancedProduct.liftRightTranslation`). This file proves that the descended map is a
local diffeomorphism at `[g, z]` when the differential of `(g, z) ↦ g • ι z` is onto there and the
dimensions match. The projection `G × Z → G ×_K Z` is a submersion, so the differential of the
descended map at `[g, z]` is onto too; since `dim G + dim Z - dim K = dim M`, it is bijective, and
the inverse function theorem applies. At the identity coset `[1, z₀]` the differential of the
descended map, composed with that of the projection, is `(ξ, v) ↦ ξ_M(ι z₀) + dι v`.

The descended map is `G`-equivariant: left translation by `g` on the `G` factor intertwines
`(h, z) ↦ h • ι z` with the diffeomorphism `g • ·` of `M`. So surjectivity of the differential at
`(1, z)` propagates to `(g, z)` for every `g`
(`TauCeti.surjective_mfderiv_smul_slice_of_surjective_one`), and the descended map is a local
diffeomorphism along the whole orbit `G ×_K {z}`; if this holds for every `z ∈ Z`, it is a local
diffeomorphism on all of `G ×_K Z`.

## Main results

* `TauCeti.BalancedProduct.mfderiv_liftRightTranslation_comp_mfderiv_quotientMk`: the
  differential of the descended action map at `[g, z]`, composed with that of the projection, is
  the differential of `(g, z) ↦ g • ι z`.
* `TauCeti.BalancedProduct.mfderiv_liftRightTranslation_mfderiv_quotientMk_one`: the differential
  of the descended action map at `[1, z₀]` is `dq (ξ, v) ↦ ξ_M(ι z₀) + dι v`.
* `TauCeti.BalancedProduct.isLocalDiffeomorphAt_liftRightTranslation`: the descended action map
  is a local diffeomorphism at `[g, z]` when the differential of `(g, z) ↦ g • ι z` is onto there
  and `dim G + dim Z = dim M + dim K`.
* `TauCeti.BalancedProduct.isLocalDiffeomorphAt_liftRightTranslation_of_surjective_one` and
  `TauCeti.BalancedProduct.isLocalDiffeomorph_liftRightTranslation`: the descended action map is a
  local diffeomorphism along the orbit of `[1, z]`, and everywhere when this holds for every `z`.
* `TauCeti.BalancedProduct.isLocalDiffeomorphAt_liftRightTranslation_of_isLocalDiffeomorphAt_one`:
  the descended action map is a local diffeomorphism along the whole orbit of `[1, z]` once it is
  one at `[1, z]`.
* `TauCeti.BalancedProduct.exists_partialDiffeomorph_liftRightTranslation_of_injOn`: an injective
  local diffeomorphism `G ×_K V → M`, for an open `V ⊆ Z`, is a `G`-equivariant partial
  diffeomorphism onto `G • ι(V)`.

## References

* E. Meinrenken, *Group actions on manifolds*, lecture notes, University of Toronto, 2003,
  Theorem 1.25 and its proof.
-/

public section

noncomputable section

open Function Set Manifold MulAction Module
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

omit [IsManifold IM ∞ M] in
/-- **The differential of the descended action map through the projection.** For a smooth
`K`-equivariant `ι : Z → M` and the projection `q : G × Z → G ×_K Z`, the differential of
`[g, z] ↦ g • ι z` at `[g, z]` composed with `dq_{(g, z)}` is the differential of
`(g, z) ↦ g • ι z` at `(g, z)`. -/
theorem mfderiv_liftRightTranslation_comp_mfderiv_quotientMk (hι : ContMDiff IZ IM ∞ ι) (g : G)
    (z : Z) :
    letI := rightTranslationChartedSpace K Z I IZ F
    (mfderiv 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ)) IM (liftRightTranslation ι)
        (mk K (K.toRightTranslation g) z)).comp
      (mfderiv (I.prod IZ) 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ))
        (Quotient.mk (MulAction.orbitRel K (K.RightTranslation × Z)))
        (K.toRightTranslation g, z)) =
      mfderiv (I.prod IZ) IM (fun p : G × Z ↦ p.1 • ι p.2) (g, z) := by
  let _ := rightTranslationChartedSpace K Z I IZ F
  have := isManifold_rightTranslation (K := K) (Z := Z) (I := I) (IZ := IZ) (F := F)
  have hπ := isSubmersion_quotientMk_rightTranslation (K := K) (Z := Z) (I := I) (IZ := IZ)
    (F := F)
  have hΦ := contMDiff_liftRightTranslation (I := I) (F := F) hι
  set π := Quotient.mk (MulAction.orbitRel K (K.RightTranslation × Z))
  set p₀ : K.RightTranslation × Z := (K.toRightTranslation g, z)
  have hd := mfderiv_comp p₀ (hΦ.mdifferentiableAt (by simp))
    (hπ.contMDiff.mdifferentiableAt (by simp) : MDifferentiableAt _ _ π p₀)
  rw [liftRightTranslation_comp_quotientMk] at hd
  -- `K.RightTranslation` is a type synonym of `G` with the same charts, and
  -- `K.toRightTranslation` is `Equiv.refl G`, so the composite is `(g, z) ↦ g • ι z` on `G × Z`
  -- up to definitional unfolding.
  exact hd.symm

/-- **The action map of a balanced product is a local diffeomorphism where the action map of the
product is onto.** Let `ι : Z → M` be a smooth `K`-equivariant map, and let the dimensions satisfy
`dim G + dim Z = dim M + dim K`, so that `G ×_K Z` and `M` have the same dimension. If the
differential of `(g, z) ↦ g • ι z` at `(g, z)` is onto, then `[g, z] ↦ g • ι z` is a local
diffeomorphism at `[g, z]`. -/
theorem isLocalDiffeomorphAt_liftRightTranslation (hι : ContMDiff IZ IM ∞ ι) {g : G} {z : Z}
    (hsurj : Surjective (mfderiv (I.prod IZ) IM (fun p : G × Z ↦ p.1 • ι p.2) (g, z)))
    (hdim : finrank ℝ E + finrank ℝ EZ = finrank ℝ EM + finrank ℝ F) :
    letI := rightTranslationChartedSpace K Z I IZ F
    IsLocalDiffeomorphAt 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ)) IM ∞
      (liftRightTranslation ι) (mk K (K.toRightTranslation g) z) := by
  let _ := rightTranslationChartedSpace K Z I IZ F
  -- `M` is finite-dimensional, as the onto image of the tangent space `E × EZ` of `G × Z`.
  have : FiniteDimensional ℝ (TangentSpace (I.prod IZ) (g, z)) :=
    inferInstanceAs (FiniteDimensional ℝ (E × EZ))
  have : FiniteDimensional ℝ EM := Module.Finite.of_surjective _ hsurj
  have := isManifold_rightTranslation (K := K) (Z := Z) (I := I) (IZ := IZ) (F := F)
  have hΦ := contMDiff_liftRightTranslation (I := I) (F := F) hι
  -- The differential of `[g, z] ↦ g • ι z` is onto, as its composite with that of the
  -- projection is.
  have hs : Surjective (mfderiv 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ)) IM
      (liftRightTranslation ι) (mk K (K.toRightTranslation g) z)) := by
    rw [← mfderiv_liftRightTranslation_comp_mfderiv_quotientMk (F := F) hι] at hsurj
    exact Surjective.of_comp (g := mfderiv (I.prod IZ)
      𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ))
      (Quotient.mk (MulAction.orbitRel K (K.RightTranslation × Z))) (K.toRightTranslation g, z))
      hsurj
  have hdim' : finrank ℝ (ProperSMul.QuotientModelSpace F (E × EZ)) = finrank ℝ EM := by
    rw [ProperSMul.finrank_quotientModelSpace, finrank_prod]
    omega
  -- Between spaces of the same finite dimension, it is also injective.
  have hinj : Injective (mfderiv 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ)) IM
      (liftRightTranslation ι) (mk K (K.toRightTranslation g) z)) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim').2 hs
  exact isLocalDiffeomorphAt_of_injective_mfderiv hΦ.contMDiffOn isOpen_univ (mem_univ _)
    BoundarylessManifold.isInteriorPoint (by simp) hinj hdim'

/-- **The differential of the descended action map at the identity coset.** For a smooth
`K`-equivariant `ι : Z → M`, the map `[g, z] ↦ g • ι z` on `G ×_K Z` has differential at
`[1, z₀]`

`dq_{(1, z₀)} (ξ, v) ↦ ξ_M(ι z₀) + dι_{z₀} v`,

where `q : G × Z → G ×_K Z` is the projection. -/
theorem mfderiv_liftRightTranslation_mfderiv_quotientMk_one [CompleteSpace EM]
    (hι : ContMDiff IZ IM ∞ ι) (z₀ : Z) (ξ : GroupLieAlgebra I G) (v : TangentSpace IZ z₀) :
    letI := rightTranslationChartedSpace K Z I IZ F
    mfderiv 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ)) IM (liftRightTranslation ι)
        (mk K (K.toRightTranslation 1) z₀)
        (mfderiv (I.prod IZ) 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ))
          (Quotient.mk (MulAction.orbitRel K (K.RightTranslation × Z)))
          (K.toRightTranslation 1, z₀) (ξ, v)) =
      InfinitesimalAction.fundamental I G IM M ξ (ι z₀) + mfderiv IZ IM ι z₀ v := by
  let _ := rightTranslationChartedSpace K Z I IZ F
  have h := mfderiv_liftRightTranslation_comp_mfderiv_quotientMk (I := I) (F := F) hι 1 z₀
  rw [InfinitesimalAction.fundamental_apply]
  exact (DFunLike.congr_fun h (ξ, v)).trans
    (mfderiv_smul_slice_apply (hι.mdifferentiableAt (by simp)) ξ v)

/-- **The descended action map is a local diffeomorphism along the orbit of `[1, z]`.** If the
differential of `(h, z) ↦ h • ι z` at `(1, z)` is onto and `dim G + dim Z = dim M + dim K`, then
`[g, z] ↦ g • ι z` is a local diffeomorphism at `[g, z]` for every `g ∈ G`. -/
theorem isLocalDiffeomorphAt_liftRightTranslation_of_surjective_one (hι : ContMDiff IZ IM ∞ ι)
    {z : Z} (hsurj : Surjective (mfderiv (I.prod IZ) IM (fun p : G × Z ↦ p.1 • ι p.2) (1, z)))
    (hdim : finrank ℝ E + finrank ℝ EZ = finrank ℝ EM + finrank ℝ F) (g : G) :
    letI := rightTranslationChartedSpace K Z I IZ F
    IsLocalDiffeomorphAt 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ)) IM ∞
      (liftRightTranslation ι) (mk K (K.toRightTranslation g) z) :=
  isLocalDiffeomorphAt_liftRightTranslation hι
    (surjective_mfderiv_smul_slice_of_surjective_one (hι.mdifferentiableAt (by simp)) hsurj g)
    hdim

omit [IsManifold IM ∞ M] in
/-- **The descended action map is a local diffeomorphism along an orbit** once it is one at a
point of it: if `[g, z] ↦ g • ι z` is a local diffeomorphism at `[1, z]`, it is one at `[g, z]`
for every `g ∈ G`, since it intertwines the diffeomorphisms `g • ·` of `G ×_K Z` and of `M`. -/
theorem isLocalDiffeomorphAt_liftRightTranslation_of_isLocalDiffeomorphAt_one {z : Z}
    (h : letI := rightTranslationChartedSpace K Z I IZ F
      IsLocalDiffeomorphAt 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ)) IM ∞
        (liftRightTranslation ι) (mk K (K.toRightTranslation 1) z)) (g : G) :
    letI := rightTranslationChartedSpace K Z I IZ F
    IsLocalDiffeomorphAt 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ)) IM ∞
      (liftRightTranslation ι) (mk K (K.toRightTranslation g) z) := by
  let _ := rightTranslationChartedSpace K Z I IZ F
  have := contMDiffSMul_rightTranslation (K := K) (Z := Z) (I := I) (IZ := IZ) (F := F)
  -- The map intertwines `g • ·` on `G ×_K Z` with `g • ·` on `M`, and `g • [1, z] = [g, z]`.
  have hcomp : liftRightTranslation ι ∘
      Diffeomorph.smul I 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ)) ∞ g =
      Diffeomorph.smul I IM ∞ g ∘ liftRightTranslation ι :=
    funext fun y ↦ by simp [Diffeomorph.smul_apply, liftRightTranslation_smul]
  simpa [Diffeomorph.smul_apply] using h.of_comp_diffeomorph_eq _ _ le_rfl hcomp

/-- **The action map of a balanced product is a local diffeomorphism everywhere** when the
differential of `(h, z) ↦ h • ι z` is onto at `(1, z)` for every `z ∈ Z` and
`dim G + dim Z = dim M + dim K`: every point of `G ×_K Z` is a class `[g, z]`. -/
theorem isLocalDiffeomorph_liftRightTranslation (hι : ContMDiff IZ IM ∞ ι)
    (hsurj : ∀ z : Z,
      Surjective (mfderiv (I.prod IZ) IM (fun p : G × Z ↦ p.1 • ι p.2) (1, z)))
    (hdim : finrank ℝ E + finrank ℝ EZ = finrank ℝ EM + finrank ℝ F) :
    letI := rightTranslationChartedSpace K Z I IZ F
    IsLocalDiffeomorph 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ)) IM ∞
      (liftRightTranslation ι) := by
  let _ := rightTranslationChartedSpace K Z I IZ F
  intro q
  induction q using induction_on_toRightTranslation with
  | h g z => exact isLocalDiffeomorphAt_liftRightTranslation_of_surjective_one hι (hsurj z) hdim g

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

end TauCeti.BalancedProduct
