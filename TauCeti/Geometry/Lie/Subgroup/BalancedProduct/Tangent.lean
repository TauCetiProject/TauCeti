/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.BalancedProduct
public import TauCeti.Geometry.Lie.Adjoint.Basic
import TauCeti.Geometry.Manifold.Submersion.Basic

/-!
# The tangent space of `G ×_K Z` over a point fixed by `K`

Let `K` be a closed subgroup of a finite-dimensional real Lie group `G`, acting smoothly on a
manifold `Z`, and let `z₀ ∈ Z` be fixed by `K`. This file describes the tangent space of the
balanced product `G ×_K Z = (G × Z) / K`, `k • (g, z) = (g k⁻¹, k • z)`
(`TauCeti.BalancedProduct.rightTranslationChartedSpace`), at the base point `[1, z₀]`, together
with the action of `K` on it. In the Marle–Guillemin–Sternberg local model `G ×_K (𝔪* × V)` of a
Hamiltonian action near an orbit, `z₀` is the origin, and this is the tangent representation of
the stabilizer at the base point of the zero orbit, which a comparison with an actual orbit must
match.

* **The kernel of the projection.** At `(1, z₀)` the orbit direction of `κ ∈ 𝔨` is `(-ι κ, 0)`
  (`TauCeti.BalancedProduct.fundamental_rightTranslation_one`), so the differential `dq` of the
  projection `q : G × Z → G ×_K Z` kills `(ξ, u)` exactly when `u = 0` and `ξ ∈ 𝔨`
  (`TauCeti.BalancedProduct.mfderiv_quotientMk_rightTranslation_one_eq_zero_iff`).
* **Coordinates.** Since `q` is a submersion, for every injective linear map `φ : W → 𝔤` whose
  image is a complement of `𝔨`, `(w, u) ↦ dq(φ w, u)` is a linear isomorphism
  `W × T_{z₀} Z ≃ T_{[1, z₀]} (G ×_K Z)` (`TauCeti.BalancedProduct.tangentEquivOfIsCompl`).
* **The isotropy action.** Each `k ∈ K` fixes `[1, z₀]`, and `q` intertwines the conjugation
  `(g, z) ↦ (k g k⁻¹, k • z)` of `G × Z` with the action of `k` on `G ×_K Z`
  (`TauCeti.BalancedProduct.smul_quotientMk_rightTranslation`). So the differential of
  `k` at `[1, z₀]` sends `dq(ξ, u)` to `dq(Ad_k ξ, dk_{z₀} u)`
  (`TauCeti.BalancedProduct.mfderiv_smul_mfderiv_quotientMk_rightTranslation_one`), and in the
  coordinates of `φ` it acts by any lift of `Ad_k` along `φ` and by `dk_{z₀}`
  (`TauCeti.BalancedProduct.mfderiv_smul_tangentEquivOfIsCompl`).

## References

* L. Bates, E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J. Math.
  181 (1997), 201–229, §2 (the local model `G ×_H (𝔪* × V)` and its tangent space at `[1, 0, 0]`).
-/

public section

noncomputable section

open Function Manifold TauCeti
open scoped ContDiff Manifold

namespace TauCeti.BalancedProduct

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {G : Type*} [Group G] {K : Subgroup G} {Z : Type*} [MulAction K Z]

/-- **The action of `K` on `G ×_K Z` lifts to conjugation.** For `k ∈ K`, translating the class of
`(g, z)` by `k` gives the class of `(k g k⁻¹, k • z)`. -/
theorem smul_quotientMk_rightTranslation (k : K) (x : K.RightTranslation × Z) :
    (k : G) • Quotient.mk (MulAction.orbitRel K (K.RightTranslation × Z)) x =
      Quotient.mk (MulAction.orbitRel K (K.RightTranslation × Z))
        (K.toRightTranslation ((k : G) * K.toRightTranslation.symm x.1 * (k : G)⁻¹), k • x.2) := by
  obtain ⟨g, z⟩ := x
  obtain ⟨g, rfl⟩ := K.toRightTranslation.surjective g
  -- Both sides are classes of pairs, and `mk` is `Quotient.mk` by definition; `change` exposes
  -- the representatives, which `rw` cannot do through the quotient map.
  change (k : G) • mk K (K.toRightTranslation g) z =
    mk K (K.toRightTranslation ((k : G) * K.toRightTranslation.symm
      (K.toRightTranslation g) * (k : G)⁻¹)) (k • z)
  rw [smul_mk_toRightTranslation, mk_smul_right,
    Subgroup.RightTranslation.smul_toRightTranslation, Equiv.symm_apply_apply]
  simp [mul_assoc]

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace G]
  [ChartedSpace H G] [LieGroup I ∞ G] [IsClosed (K : Set G)]
  {EZ HZ : Type*} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [FiniteDimensional ℝ EZ]
  [TopologicalSpace HZ] {IZ : ModelWithCorners ℝ EZ HZ} [IZ.Boundaryless] [TopologicalSpace Z]
  [ChartedSpace HZ Z] [IsManifold IZ ∞ Z] [T2Space Z]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ChartedSpace F K] [LieGroup 𝓘(ℝ, F) ∞ K] [ContMDiffSMul 𝓘(ℝ, F) I ∞ K G]
  [ContMDiffSMul 𝓘(ℝ, F) IZ ∞ K Z]

omit [I.Boundaryless] [IsClosed (K : Set G)] [IZ.Boundaryless] [T2Space Z] in
/-- The orbit direction of `κ ∈ 𝔨` at `(1, z)`, for the action `k • (g, z) = (g k⁻¹, k • z)` of
`K` on `G × Z`, is `(-ι κ, κ_Z(z))`. -/
theorem fundamental_rightTranslation_one (κ : GroupLieAlgebra 𝓘(ℝ, F) K) (z : Z) :
    (InfinitesimalAction.fundamental 𝓘(ℝ, F) K (I.prod IZ) (K.RightTranslation × Z) κ
      (K.toRightTranslation 1, z) : GroupLieAlgebra I G × TangentSpace IZ z) =
      (-K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I κ, fundamentalVectorField IZ κ z) := by
  rw [InfinitesimalAction.fundamental_apply,
    Subgroup.RightTranslation.fundamentalVectorField_prod_apply, Equiv.symm_apply_apply,
    mulInvariantVectorField_one]

/-- At `(1, z₀)` for a point `z₀` fixed by `K`, the differential of the projection
`G × Z → G ×_K Z` vanishes on `(ξ, u)` exactly when `u = 0` and `ξ` lies in `𝔨`. -/
theorem mfderiv_quotientMk_rightTranslation_one_eq_zero_iff {z₀ : Z} (hz₀ : ∀ k : K, k • z₀ = z₀)
    (v : TangentSpace (I.prod IZ) (K.toRightTranslation 1, z₀)) :
    letI := rightTranslationChartedSpace K Z I IZ F
    mfderiv (I.prod IZ) 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ))
        (Quotient.mk (MulAction.orbitRel K (K.RightTranslation × Z)))
        (K.toRightTranslation 1, z₀) v = 0 ↔
      v.2 = 0 ∧
        ∃ κ : GroupLieAlgebra 𝓘(ℝ, F) K, K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I κ = v.1 := by
  let _ := rightTranslationChartedSpace K Z I IZ F
  have h := ker_mfderiv_quotientMk_rightTranslation (I := I) (IZ := IZ) (F := F)
    (K.toRightTranslation 1, z₀)
  have hmem := SetLike.ext_iff.1 h v
  rw [LinearMap.mem_ker, InfinitesimalAction.mem_orbitTangent_iff] at hmem
  refine hmem.trans ⟨fun ⟨κ, hκ⟩ ↦ ?_, fun ⟨hv, κ, hκ⟩ ↦ ⟨-κ, ?_⟩⟩
  · rw [fundamental_rightTranslation_one, fundamentalVectorField_eq_zero_of_forall_smul_eq hz₀]
      at hκ
    exact ⟨(congrArg Prod.snd hκ).symm, -κ, by rw [map_neg]; exact congrArg Prod.fst hκ⟩
  · rw [fundamental_rightTranslation_one, fundamentalVectorField_eq_zero_of_forall_smul_eq hz₀,
      map_neg, neg_neg, hκ]
    exact Prod.ext rfl hv.symm

variable (F) in
/-- **The tangent space of `G ×_K Z` at `[1, z₀]`**, for a point `z₀` fixed by `K`. Let
`φ : W → 𝔤` be an injective linear map whose image is a complement of `𝔨`. Then
`(w, u) ↦ dq(φ w, u)`, for the differential `dq` of the projection `G × Z → G ×_K Z` at `(1, z₀)`,
is a linear isomorphism `W × T_{z₀} Z ≃ T_{[1, z₀]} (G ×_K Z)`. -/
def tangentEquivOfIsCompl {z₀ : Z} (hz₀ : ∀ k : K, k • z₀ = z₀) {W : Type*} [AddCommGroup W]
    [Module ℝ W] {φ : W →ₗ[ℝ] GroupLieAlgebra I G} (hφ : Injective φ)
    (hC : IsCompl (LinearMap.range (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap)
      (LinearMap.range φ)) :
    letI := rightTranslationChartedSpace K Z I IZ F
    (W × TangentSpace IZ z₀) ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ))
      (Quotient.mk (MulAction.orbitRel K (K.RightTranslation × Z)) (K.toRightTranslation 1, z₀)) :=
  letI := rightTranslationChartedSpace K Z I IZ F
  LinearEquiv.ofBijective
    ((mfderiv (I.prod IZ) 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ))
      (Quotient.mk (MulAction.orbitRel K (K.RightTranslation × Z)))
      (K.toRightTranslation 1, z₀)).toLinearMap ∘ₗ
        (φ.prodMap LinearMap.id : (W × TangentSpace IZ z₀) →ₗ[ℝ]
          TangentSpace (I.prod IZ) (K.toRightTranslation 1, z₀))) <| by
    have hπ := isSubmersion_quotientMk_rightTranslation (K := K) (Z := Z) (I := I) (IZ := IZ)
      (F := F)
    refine ⟨(injective_iff_map_eq_zero _).2 fun v hv ↦ ?_, fun y ↦ ?_⟩
    · -- A vector killed by the differential lies in `𝔨 × 0`; its first component also lies in
      -- the image of `φ`, so it vanishes.
      obtain ⟨h2, κ, hκ⟩ := (mfderiv_quotientMk_rightTranslation_one_eq_zero_iff (I := I)
        (IZ := IZ) (F := F) hz₀
        ((φ v.1, v.2) : TangentSpace (I.prod IZ) (K.toRightTranslation 1, z₀))).1 hv
      have h1 : φ v.1 = 0 :=
        (Submodule.disjoint_def.1 hC.disjoint) _ ⟨κ, hκ⟩ ⟨v.1, rfl⟩
      exact Prod.ext (hφ (h1.trans φ.map_zero.symm)) h2
    · obtain ⟨u, rfl⟩ := hπ.surjective_mfderiv (by simp) (K.toRightTranslation 1, z₀) y
      -- Split the `𝔤`-component of `u` as `ι κ + φ w`; the `𝔨`-part is killed.
      let ξ : GroupLieAlgebra I G := u.1
      obtain ⟨a, ⟨κ, rfl⟩, c, ⟨w, rfl⟩, hac⟩ := Submodule.mem_sup.1
        (hC.sup_eq_top.symm ▸ trivial : ξ ∈
          LinearMap.range (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap ⊔
            LinearMap.range φ)
      refine ⟨(w, u.2), ?_⟩
      have h0 := (mfderiv_quotientMk_rightTranslation_one_eq_zero_iff (I := I) (IZ := IZ) (F := F)
        hz₀ ((ξ - φ w, 0) : TangentSpace (I.prod IZ) (K.toRightTranslation 1, z₀))).2
          ⟨rfl, κ, by rw [← hac]; exact (add_sub_cancel_right _ _).symm⟩
      let w' : TangentSpace (I.prod IZ) (K.toRightTranslation 1, z₀) := (φ w, u.2)
      have hsub : ((ξ - φ w, 0) : TangentSpace (I.prod IZ) (K.toRightTranslation 1, z₀)) =
          u - w' :=
        Prod.ext rfl (sub_self u.2).symm
      rw [hsub, map_sub, sub_eq_zero] at h0
      exact h0.symm

@[simp]
theorem tangentEquivOfIsCompl_apply {z₀ : Z} (hz₀ : ∀ k : K, k • z₀ = z₀) {W : Type*}
    [AddCommGroup W] [Module ℝ W] {φ : W →ₗ[ℝ] GroupLieAlgebra I G} (hφ : Injective φ)
    (hC : IsCompl (LinearMap.range (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap)
      (LinearMap.range φ)) (v : W × TangentSpace IZ z₀) :
    letI := rightTranslationChartedSpace K Z I IZ F
    tangentEquivOfIsCompl F hz₀ hφ hC v =
      mfderiv (I.prod IZ) 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ))
        (Quotient.mk (MulAction.orbitRel K (K.RightTranslation × Z)))
        (K.toRightTranslation 1, z₀)
        ((φ v.1, v.2) : TangentSpace (I.prod IZ) (K.toRightTranslation 1, z₀)) :=
  (rfl)

/-- **The isotropy action on the tangent space at `[1, z₀]`.** For a point `z₀` fixed by `K`, an
element `k ∈ K` fixes `[1, z₀]`, and its differential there sends the image `dq(ξ, u)` of a tangent
vector of `G × Z` at `(1, z₀)` to `dq(Ad_k ξ, dk_{z₀} u)`: the projection intertwines the
conjugation `(g, z) ↦ (k g k⁻¹, k • z)` of `G × Z` with the action of `k` on `G ×_K Z`. -/
theorem mfderiv_smul_mfderiv_quotientMk_rightTranslation_one {z₀ : Z}
    (hz₀ : ∀ k : K, k • z₀ = z₀) (k : K)
    (v : TangentSpace (I.prod IZ) (K.toRightTranslation 1, z₀)) :
    letI := rightTranslationChartedSpace K Z I IZ F
    mfderiv 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ))
        𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ))
        (fun y : BalancedProduct K K.RightTranslation Z ↦ (k : G) • y)
        (Quotient.mk (MulAction.orbitRel K (K.RightTranslation × Z)) (K.toRightTranslation 1, z₀))
        (mfderiv (I.prod IZ) 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ))
          (Quotient.mk (MulAction.orbitRel K (K.RightTranslation × Z)))
          (K.toRightTranslation 1, z₀) v) =
      mfderiv (I.prod IZ) 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ))
        (Quotient.mk (MulAction.orbitRel K (K.RightTranslation × Z)))
        (K.toRightTranslation 1, z₀)
        ((Lie.adjointContinuousLinearMap (I := I) (k : G) v.1,
          mfderiv IZ IZ (fun z : Z ↦ k • z) z₀ v.2) :
          TangentSpace (I.prod IZ) (K.toRightTranslation 1, z₀)) := by
  let _ := rightTranslationChartedSpace K Z I IZ F
  have := isManifold_rightTranslation (K := K) (Z := Z) (I := I) (IZ := IZ) (F := F)
  have hq := isSubmersion_quotientMk_rightTranslation (K := K) (Z := Z) (I := I) (IZ := IZ)
    (F := F)
  have := contMDiffSMul_rightTranslation (K := K) (Z := Z) (I := I) (IZ := IZ) (F := F)
  -- Conjugation by `k` on `G`, read on the type synonym `K.RightTranslation`.
  set c : K.RightTranslation → K.RightTranslation :=
    fun g ↦ K.toRightTranslation ((k : G) * K.toRightTranslation.symm g * (k : G)⁻¹) with hc
  have hcd : MDifferentiableAt I I c (K.toRightTranslation 1) :=
    ((Subgroup.RightTranslation.contMDiff_toRightTranslation (K := K) (I := I) ∞).comp
      (((contMDiff_const.mul contMDiff_id).mul contMDiff_const).comp
        (Subgroup.RightTranslation.contMDiff_toRightTranslation_symm (K := K) (I := I) ∞))
      |>.mdifferentiableAt (by simp))
  have hkd : MDifferentiableAt IZ IZ (fun z : Z ↦ k • z) z₀ :=
    (ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, F)) (n := ∞) k).mdifferentiableAt (by simp)
  have hcomp : (fun y : BalancedProduct K K.RightTranslation Z ↦ (k : G) • y) ∘
      Quotient.mk (MulAction.orbitRel K (K.RightTranslation × Z)) =
        Quotient.mk (MulAction.orbitRel K (K.RightTranslation × Z)) ∘
          Prod.map c (fun z : Z ↦ k • z) :=
    funext (smul_quotientMk_rightTranslation k)
  have hfix : Prod.map c (fun z : Z ↦ k • z) (K.toRightTranslation 1, z₀) =
      (K.toRightTranslation 1, z₀) := by
    simp [hc, hz₀]
  have h1 := mfderiv_comp_apply_of_eq (K.toRightTranslation 1, z₀)
    ((ContMDiffSMul.contMDiff_const_smul (I := I) (n := ∞) (k : G)).mdifferentiableAt
      (by simp) : MDifferentiableAt _ _ (fun y : BalancedProduct K K.RightTranslation Z ↦
        (k : G) • y) _)
    (hq.contMDiff.mdifferentiableAt (by simp)) rfl v
  have h2 := mfderiv_comp_apply_of_eq (K.toRightTranslation 1, z₀)
    (hq.contMDiff.mdifferentiableAt (by simp)) (hcd.prodMap hkd) hfix v
  rw [← h1, hcomp, h2, mfderiv_prodMap hcd hkd]
  congr 1
  refine Prod.ext ?_ rfl
  -- The first component is the differential at `1` of conjugation by `k`, read through the
  -- identity `K.toRightTranslation`; `change` passes to `G`, which `rw` cannot do across the
  -- type synonym.
  change mfderiv I I (fun g : G ↦ (k : G) * g * (k : G)⁻¹) 1 v.1 =
    Lie.adjointContinuousLinearMap (I := I) (k : G) v.1
  have hconj : (fun g : G ↦ (k : G) * g * (k : G)⁻¹) =
      Lie.conjDiffeomorph (I := I) (n := 1) (k : G) :=
    funext fun g ↦ (Lie.conjDiffeomorph_apply (k : G) g).symm
  rw [hconj]
  exact (Lie.adjointContinuousLinearMap_apply (k : G) v.1).symm

/-- **The isotropy action in the coordinates of `TauCeti.BalancedProduct.tangentEquivOfIsCompl`.**
If a linear map `A` of `W` lifts `Ad_k` along `φ`, then the differential of `k ∈ K` at `[1, z₀]`
acts on `W × T_{z₀} Z` by `A` and by the differential of `k` at `z₀`. -/
theorem mfderiv_smul_tangentEquivOfIsCompl {z₀ : Z} (hz₀ : ∀ k : K, k • z₀ = z₀) {W : Type*}
    [AddCommGroup W] [Module ℝ W] {φ : W →ₗ[ℝ] GroupLieAlgebra I G} (hφ : Injective φ)
    (hC : IsCompl (LinearMap.range (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap)
      (LinearMap.range φ)) (k : K) {A : W →ₗ[ℝ] W}
    (hA : ∀ w, φ (A w) = Lie.adjointContinuousLinearMap (I := I) (k : G) (φ w))
    (v : W × TangentSpace IZ z₀) :
    letI := rightTranslationChartedSpace K Z I IZ F
    mfderiv 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ))
        𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ))
        (fun y : BalancedProduct K K.RightTranslation Z ↦ (k : G) • y)
        (Quotient.mk (MulAction.orbitRel K (K.RightTranslation × Z)) (K.toRightTranslation 1, z₀))
        (tangentEquivOfIsCompl F (IZ := IZ) hz₀ hφ hC v) =
      tangentEquivOfIsCompl F (IZ := IZ) hz₀ hφ hC
        (A v.1, mfderiv IZ IZ (fun z : Z ↦ k • z) z₀ v.2) := by
  rw [tangentEquivOfIsCompl_apply, tangentEquivOfIsCompl_apply]
  refine (mfderiv_smul_mfderiv_quotientMk_rightTranslation_one (I := I) (IZ := IZ) (F := F) hz₀ k
    ((φ v.1, v.2) : TangentSpace (I.prod IZ) (K.toRightTranslation 1, z₀))).trans ?_
  rw [hA]

end TauCeti.BalancedProduct
