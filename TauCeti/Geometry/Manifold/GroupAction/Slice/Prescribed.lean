/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.Slice.Tube
import TauCeti.Geometry.Manifold.GroupAction.CompactLinearization
import TauCeti.Geometry.Manifold.GroupAction.InvariantCutoff
import TauCeti.Geometry.Manifold.GroupAction.TransverseSlice
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv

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
(`TauCeti.exists_equivariant_contMDiff_mfderiv_eq`); the stabilizer of a point of a proper action
is such a group. It is `ι z = e⁻¹ (χ z • L z)`, where
`e` is a Bochner chart at `p`, in which `K` acts linearly by `k ↦ dk_p`
(`TauCeti.exists_equivariant_contMDiff_chart_of_compactSpace`), and `χ` is a smooth
`K`-invariant cutoff equal to `1` near `0` that keeps `χ z • L z` inside a ball in the target of
`e` (`IsCompact.exists_contMDiff_one_nhds_tsupport_subset_of_smul_mem`). Unlike `e⁻¹ ∘ L`, this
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
(`TauCeti.BalancedProduct.mfderiv_liftRightTranslation_mfderiv_quotientMk_one`).

So a linear identification of `T_p M` with the tangent space of a model `G ×_K Z` at `[1, 0]`,
which sends the orbit directions `ξ` to `ξ_M(p)` and the fibre directions by an equivariant `L`,
is the differential of a `G`-equivariant tube. For a Hamiltonian action, the linear normal form
at `p` is such an identification for the local model `G ×_K (𝔪* × V)`; this tube is the
comparison of that model with a neighbourhood of the orbit through `p`, matching the symplectic
tensor at `p`.

## Main results

* `TauCeti.exists_equivariant_contMDiff_mfderiv_eq`: a smooth equivariant slice with prescribed
  differential `L` at a fixed point of a compact Lie group action.
* `TauCeti.BalancedProduct.mfderiv_liftRightTranslation_mfderiv_quotientMk_one`: the
  differential of the descended action map at `[1, z₀]`.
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

section Slice

variable {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [CompleteSpace EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK} [IK.Boundaryless] {K : Type*} [Group K] [TopologicalSpace K]
  [ChartedSpace HK K] [LieGroup IK ∞ K] [CompactSpace K] [MulAction K M]
  [ContMDiffSMul IK IM ∞ K M]
  {EZ : Type*} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [FiniteDimensional ℝ EZ]
  [DistribMulAction K EZ] [ContMDiffSMul IK 𝓘(ℝ, EZ) ∞ K EZ]

omit [IK.Boundaryless] in
variable (IK) in
include IK in
/-- A smooth `K`-invariant cutoff `χ` on `Z`, equal to `1` near `0`, which keeps `χ z • A z` in the
ball of radius `r` for a continuous linear map `A` out of `Z`. -/
private theorem exists_invariant_cutoff_smul_mem_ball {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] (A : EZ →L[ℝ] W) {r : ℝ} (hr : 0 < r) :
    ∃ χ : EZ → ℝ, ContMDiff 𝓘(ℝ, EZ) 𝓘(ℝ) ∞ χ ∧ (∀ᶠ z in 𝓝 0, χ z = 1) ∧
      (∀ (k : K) (z : EZ), χ (k • z) = χ z) ∧ ∀ z, χ z • A z ∈ ball (0 : W) r := by
  have : IsTopologicalGroup K := topologicalGroup_of_lieGroup IK ∞
  have : T2Space K := ModelWithCorners.t2Space_of_lieGroup (I := IK) ∞
  -- An invariant cutoff, equal to `1` near `0`, supported where `A z` lies in `ball 0 r`.
  obtain ⟨χ, hχ, hχ1, -, hχW, hχ01, hχK⟩ :=
    (isCompact_singleton (x := (0 : EZ))).exists_contMDiff_one_nhds_tsupport_subset_of_smul_mem
      𝓘(ℝ, EZ) IK (G := K) (W := A ⁻¹' ball 0 r)
      (A.continuous.isOpen_preimage _ isOpen_ball) (by simpa using hr) (by simp)
  refine ⟨χ, hχ, by rwa [← nhdsSet_singleton], hχK, fun z ↦ ?_⟩
  by_cases hz : χ z = 0
  · simp [hz, hr]
  have hz' : ‖A z‖ < r := mem_ball_zero_iff.1 (hχW (subset_tsupport _ hz))
  rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ01 z).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hχ01 z).2).trans_lt hz'

variable (IK) in
include IK in
/-- **A smooth equivariant slice with prescribed differential.** Let a compact Lie group `K` act
smoothly on `M` fixing `p`, and smoothly and linearly on a finite-dimensional space `Z`. Let
`L : Z → T_p M` be a linear map intertwining the action on `Z` with the tangent representation at
`p`: `L (k • z) = dk_p (L z)`. Then there is a smooth `K`-equivariant map `ι : Z → M` with
`ι 0 = p` and differential `L` at `0`. -/
theorem exists_equivariant_contMDiff_mfderiv_eq {p : M} (hp : ∀ k : K, k • p = p)
    (L : EZ →L[ℝ] TangentSpace IM p)
    (hL : ∀ (k : K) (z : EZ), L (k • z) = mfderiv IM IM (fun y : M ↦ k • y) p (L z)) :
    ∃ ι : EZ → M, ContMDiff 𝓘(ℝ, EZ) IM ∞ ι ∧ ι 0 = p ∧ mfderiv 𝓘(ℝ, EZ) IM ι 0 = L ∧
      ∀ (k : K) (z : EZ), ι (k • z) = k • ι z := by
  have : IsTopologicalGroup K := topologicalGroup_of_lieGroup IK ∞
  -- A Bochner chart `e` at `p`, in which `K` acts by `k ↦ dk_p`.
  obtain ⟨σ, e, -, hpe, hep, -, hes, hequiv, hσ, hderiv⟩ :=
    exists_equivariant_contMDiff_chart_of_compactSpace (I := IM) (n := ⊤) IK le_top hp
  have h0 : (0 : EM) ∈ e.target := hep ▸ e.map_source hpe
  have hsymm0 : e.symm 0 = p := by rw [← hep, e.left_inv hpe]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 e.open_target 0 h0
  -- `L` read as a map into the model space `EM` of `T_p M`, which carries the norm.
  set L' : EZ →L[ℝ] EM := L
  -- An invariant cutoff `χ`, equal to `1` near `0`, keeping `u z = χ z • L z` in `ball 0 r`.
  obtain ⟨χ, hχ, hχ1, hχK, hu⟩ := exists_invariant_cutoff_smul_mem_ball IK (K := K) L' hr
  set u : EZ → EM := fun z ↦ χ z • L' z with hu_def
  have hu_smooth : ContMDiff 𝓘(ℝ, EZ) 𝓘(ℝ, EM) ∞ u :=
    contMDiff_iff_contDiff.2 ((contMDiff_iff_contDiff.1 hχ).smul L'.contDiff)
  have hu0 : u 0 = 0 := by simp [hu_def]
  -- `u` agrees with `L` near `0`.
  have huL : u =ᶠ[𝓝 0] L' := by
    filter_upwards [hχ1] with z hz
    simp [hu_def, hz]
  -- The inverse chart has differential the identity at `0`.
  have hsd : MDifferentiableAt 𝓘(ℝ, EM) IM e.symm 0 :=
    (hes.contMDiffAt (e.open_target.mem_nhds h0)).mdifferentiableAt (by simp)
  have hed : MDifferentiableAt IM 𝓘(ℝ, EM) e (e.symm 0) := hsymm0 ▸ hderiv.mdifferentiableAt
  have hid (w : EM) : mfderiv 𝓘(ℝ, EM) IM e.symm 0 w = w := by
    have h₁ (v : EM) : mfderiv IM 𝓘(ℝ, EM) e (e.symm 0) v = v := by
      rw [hsymm0, hderiv.mfderiv]
      rfl
    exact (h₁ _).symm.trans (e.mfderiv_apply_mfderiv_symm_apply h0 hed hsd w)
  refine ⟨fun z ↦ e.symm (u z), hes.comp_contMDiff hu_smooth fun z ↦ hball (hu z),
    by simp [hu0, hsymm0], ?_, fun k z ↦ ?_⟩
  · -- The differential at `0` is `de⁻¹_0 ∘ L = L`.
    have hud : MDifferentiableAt 𝓘(ℝ, EZ) 𝓘(ℝ, EM) u 0 :=
      hu_smooth.mdifferentiableAt (by simp)
    have hdu : mfderiv 𝓘(ℝ, EZ) 𝓘(ℝ, EM) u 0 = L' :=
      ((hasMFDerivAt_iff_hasFDerivAt.2 L'.hasFDerivAt).congr_of_eventuallyEq huL).mfderiv
    ext z
    have h := mfderiv_comp_apply (I' := 𝓘(ℝ, EM)) (x := (0 : EZ)) (g := e.symm) (f := u)
      (hu0 ▸ hsd) hud z
    refine h.trans ?_
    rw [hdu, hu0]
    exact hid _
  · -- `K` acts on `e`-coordinates by `k ↦ dk_p`, which is linear.
    obtain ⟨h₁, h₂⟩ := hequiv k (e.symm (u z)) (e.map_target (hball (hu z)))
    rw [e.right_inv (hball (hu z)), hσ] at h₂
    have huk : u (k • z) = mfderiv IM IM (fun y : M ↦ k • y) p (u z) := by
      simp only [hu_def, hχK]
      exact (congrArg (χ z • ·) (hL k z)).trans (map_smul _ _ _).symm
    simp only [huk]
    exact (congrArg e.symm h₂).symm.trans (e.left_inv h₁)

end Slice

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
  {EZ' HZ : Type*} [NormedAddCommGroup EZ'] [NormedSpace ℝ EZ'] [FiniteDimensional ℝ EZ']
  [TopologicalSpace HZ] {IZ : ModelWithCorners ℝ EZ' HZ} [IZ.Boundaryless] {Z : Type*}
  [MulAction K Z] [TopologicalSpace Z] [ChartedSpace HZ Z] [IsManifold IZ ∞ Z] [T2Space Z]
  [ContMDiffSMul 𝓘(ℝ, F) IZ ∞ K Z]

/-- **The differential of the descended action map at the identity coset.** For a smooth
`K`-equivariant `ι : Z → M`, the map `[g, z] ↦ g • ι z` on `G ×_K Z` has differential at
`[1, z₀]`

`dq_{(1, z₀)} (ξ, v) ↦ ξ_M(ι z₀) + dι_{z₀} v`,

where `q : G × Z → G ×_K Z` is the projection. -/
theorem mfderiv_liftRightTranslation_mfderiv_quotientMk_one [CompleteSpace EM]
    {ι : Z →ₑ[((↑) : K → G)] M} (hι : ContMDiff IZ IM ∞ ι) (z₀ : Z) (ξ : GroupLieAlgebra I G)
    (v : TangentSpace IZ z₀) :
    letI := rightTranslationChartedSpace K Z I IZ F
    mfderiv 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ')) IM (liftRightTranslation ι)
        (mk K (K.toRightTranslation 1) z₀)
        (mfderiv (I.prod IZ) 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ'))
          (Quotient.mk (MulAction.orbitRel K (K.RightTranslation × Z)))
          (K.toRightTranslation 1, z₀) (ξ, v)) =
      InfinitesimalAction.fundamental I G IM M ξ (ι z₀) + mfderiv IZ IM ι z₀ v := by
  let _ := rightTranslationChartedSpace K Z I IZ F
  have := isManifold_rightTranslation (K := K) (Z := Z) (I := I) (IZ := IZ) (F := F)
  have hπ := isSubmersion_quotientMk_rightTranslation (K := K) (Z := Z) (I := I) (IZ := IZ)
    (F := F)
  have hΦ := contMDiff_liftRightTranslation (I := I) (F := F) hι
  set π := Quotient.mk (MulAction.orbitRel K (K.RightTranslation × Z))
  set p₀ : K.RightTranslation × Z := (K.toRightTranslation 1, z₀)
  have hd := mfderiv_comp_apply p₀ (hΦ.mdifferentiableAt (by simp))
    (hπ.contMDiff.mdifferentiableAt (by simp) : MDifferentiableAt _ _ π p₀) (ξ, v)
  rw [liftRightTranslation_comp_quotientMk] at hd
  rw [← hd, InfinitesimalAction.fundamental_apply]
  -- `K.RightTranslation` is a type synonym of `G` with the same charts, and
  -- `K.toRightTranslation` is `Equiv.refl G`, so the composite is `(g, z) ↦ g • ι z` on `G × Z`
  -- up to definitional unfolding.
  exact mfderiv_smul_slice_apply (hι.mdifferentiableAt (by simp)) ξ v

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
