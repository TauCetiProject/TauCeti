/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.BalancedProduct
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Induced.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.MomentMap
public import TauCeti.Geometry.Symplectic.Manifold.Descent
public import TauCeti.Geometry.Symplectic.Manifold.SymplecticMap
import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Basic
import TauCeti.Geometry.Lie.FundamentalVectorField.Coadjoint
import TauCeti.Geometry.Manifold.GroupAction.BalancedProduct
import TauCeti.Geometry.Manifold.MFDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions

/-!
# Symplectic induction: the induced form on `G ×_K N`

Let `G` be a finite-dimensional real Lie group with Lie algebra `𝔤`, let `K` be a closed subgroup
with Lie algebra `𝔨` and inclusion `ι : 𝔨 → 𝔤`, and let `K` act smoothly on a manifold `N` carrying
a two-form `σ`. Let `f : N → 𝔤*` be a smooth map which is `K`-equivariant,
`f (k • n) = Ad*_k (f n)`, and whose restriction `n ↦ f n ∘ ι` to `𝔨` is a moment map of the action
of `K` on `(N, σ)`, and let `σ` be `K`-invariant. On `G × N`,
`TauCeti.CotangentBundle.inducedForm` is the two-form `Ω = -d⟨f, θ⟩ + pr₂^* σ`, where `θ` is the
left Maurer–Cartan form. This file shows that `Ω` descends to the balanced product

`G ×_K N = (G × N) / K`, `k • (g, n) = (g k⁻¹, k • n)`,

(`TauCeti.BalancedProduct.rightTranslationChartedSpace`), and that the left action of `G` on it
has the group-level moment map `[g, n] ↦ Ad*_g (f n)`.

The form `Ω` is basic for the projection `(g, n) ↦ [g, n]`
(`TauCeti.CotangentBundle.isBasic_inducedForm`). It is invariant under each `k ∈ K`, by
`TauCeti.CotangentBundle.mpullback_prodMap_mul_right_inducedForm`, since `f` is equivariant and `σ`
is invariant. It vanishes on the orbit directions of `K`, which make up the kernel of the
differential of the projection
(`TauCeti.BalancedProduct.ker_mfderiv_quotientMk_rightTranslation`). The orbit direction of
`ξ ∈ 𝔨` at `(g, n)` is `(-(ι ξ)^L(g), ξ_N(n))`, where `ξ^L` is the left-invariant vector field and
`ξ_N` the fundamental vector field. The contraction of `-d⟨f, θ⟩` with it is `-d⟨f, ι ξ⟩`, because
the derivative of the equivariance of `f` is `df (ξ_N) = -f ∘ ad_(ι ξ)`
(`TauCeti.mvfderiv_apply_fundamentalVectorField`), and the contraction of `pr₂^* σ` is
`+d⟨f, ι ξ⟩` by the moment map equation, so they cancel
(`TauCeti.CotangentBundle.eval₂_inducedForm_eq_zero`).

The descended form `TauCeti.CotangentBundle.balancedProductInducedForm` is the unique smooth
two-form on `G ×_K N` pulling back to `Ω`
(`TauCeti.CotangentBundle.eq_balancedProductInducedForm_iff`). It is closed when `σ` is
(`TauCeti.CotangentBundle.isClosed_balancedProductInducedForm`) and invariant under the action
`k • [g, n] = [k g, n]` of `G`
(`TauCeti.CotangentBundle.mpullback_smul_balancedProductInducedForm`). The map
`TauCeti.CotangentBundle.balancedProductInducedMomentMap`, `[g, n] ↦ Ad*_g (f n)`, is well defined
by the equivariance of `f`, and it is a group-level moment map of the action
`k • [g, n] = [k g, n]` of `G` on `(G ×_K N, Ω)`
(`TauCeti.CotangentBundle.isEquivariantMomentMap_balancedProductInducedForm`): it descends from
the moment map `(g, n) ↦ Ad*_g (f n)` of `Ω` on `G × N`
(`TauCeti.CotangentBundle.isMomentMap_inducedForm`).

No nondegeneracy or closedness of `σ` is needed for the descent and the moment map, and `K` need
not be compact or act freely on `N`. Let `K` be the stabilizer of a point `p` of a Hamiltonian
`G`-manifold with moment value `ν`, let `𝔪` be a `K`-invariant complement of `𝔨` in the Lie
algebra of the coadjoint stabilizer of `ν`, and let `V` be the symplectic slice at `p`, a
symplectic representation of `K` with quadratic moment map `μ_V`. With `N = 𝔪* × V` and
`f (η, v) = ν + η + μ_V v`, this is the Marle–Guillemin–Sternberg local model `G ×_K (𝔪* × V)` of
the action near the orbit of `p`, with moment map `[g, η, v] ↦ Ad*_g (ν + η + μ_V v)`.

## Main definitions

* `TauCeti.CotangentBundle.balancedProductInducedForm`: the descent of `-d⟨f, θ⟩ + pr₂^* σ` to
  `G ×_K N`.
* `TauCeti.CotangentBundle.balancedProductInducedMomentMap`: the map `[g, n] ↦ Ad*_g (f n)`.

## Main results

* `TauCeti.CotangentBundle.isBasic_inducedForm`: the induced form is basic for `G × N → G ×_K N`.
* `TauCeti.CotangentBundle.mpullback_quotientMk_balancedProductInducedForm`,
  `TauCeti.CotangentBundle.eq_balancedProductInducedForm_iff`: the descended form is the unique
  smooth form pulling back to the induced form.
* `TauCeti.CotangentBundle.eval₂_balancedProductInducedForm_mfderiv_one`: its value at `[1, n]`.
* `TauCeti.CotangentBundle.eval₂_balancedProductInducedForm_mfderiv_quotientMk`: its value on
  images of tangent vectors of `G × N` is that of the induced form.
* `TauCeti.CotangentBundle.mpullback_mk_one_balancedProductInducedForm`: it pulls back to `σ`
  along the inclusion `n ↦ [1, n]` of the fibre.
* `TauCeti.CotangentBundle.isClosed_balancedProductInducedForm`: it is closed when `σ` is.
* `TauCeti.CotangentBundle.mpullback_smul_balancedProductInducedForm`: it is `G`-invariant.
* `TauCeti.CotangentBundle.isEquivariantMomentMap_balancedProductInducedForm`: the momentum map
  `[g, n] ↦ Ad*_g (f n)` of the action of `G`, which is `f` on the fibre
  (`TauCeti.CotangentBundle.balancedProductInducedMomentMap_mk_one`); at a class `[g, n]` with
  `Ad*_g ν = ν` it takes the value `ν` exactly when `f n = ν`
  (`TauCeti.CotangentBundle.balancedProductInducedMomentMap_mk_eq_iff_apply_eq`).
* `TauCeti.CotangentBundle.mpullback_mapRight_balancedProductInducedForm`,
  `TauCeti.CotangentBundle.balancedProductInducedMomentMap_mapRight`: a smooth `K`-equivariant map
  `φ : N → N'` with `f' ∘ φ = f` and `φ^* σ' = σ` induces `[g, n] ↦ [g, φ n]`, which pulls the
  induced form of `G ×_K N'` back to that of `G ×_K N` and intertwines the momentum maps; for a
  diffeomorphism `φ` it is a symplectomorphism, by
  `mpullback_congrRightDiffeomorphRightTranslation_balancedProductInducedForm` in the namespace
  `TauCeti.CotangentBundle`.
* `TauCeti.CotangentBundle.isSymplecticMap_congrRightDiffeomorphRightTranslation`: so that
  diffeomorphism is a symplectic map between the induced forms, and
  (`isSymplecticMapOn_balancedProductInducedForm_trans_congrRightDiffeomorphRightTranslation`)
  a symplectic chart onto `G ×_K N` with its induced form, followed by it, is a symplectic chart
  onto `G ×_K N'` with its induced form.
* `TauCeti.CotangentBundle.balancedProductInducedMomentMap_mk_of_isMulCommutative`,
  `TauCeti.CotangentBundle.balancedProductInducedMomentMap_smul_of_isMulCommutative`,
  `TauCeti.CotangentBundle.range_balancedProductInducedMomentMap_of_isMulCommutative`: for a
  commutative group `G` the momentum map is `[g, n] ↦ f n`, it is `G`-invariant, and its image is
  that of `f`.

## References

* C.-M. Marle, *Modèle d'action hamiltonienne d'un groupe de Lie sur une variété symplectique*,
  Rend. Sem. Mat. Univ. Politec. Torino 43 (1985), 227–251.
* V. Guillemin, S. Sternberg, *A normal form for the moment map*, in *Differential Geometric
  Methods in Mathematical Physics*, Mathematical Physics Studies 6, Reidel, 1984, 161–175.
* L. Bates, E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J. Math.
  181 (1997), 201–229, §2 (the local model `G ×_H (𝔪* × V)` and its moment map).
* D. Kazhdan, B. Kostant, S. Sternberg, *Hamiltonian group actions and dynamical systems of
  Calogero type*, Comm. Pure Appl. Math. 31 (1978), 481–507 (symplectic induction).
-/

public section

noncomputable section

open Function Manifold TauCeti.Manifold
open scoped ContDiff Manifold

namespace TauCeti.CotangentBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {K : Subgroup G}
  {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]

variable [LieGroup I ∞ G] [IsManifold IN ∞ N] {σ : SmoothTwoForm IN N} {f : N → E →L[ℝ] ℝ}

/-- The induced form `-d⟨f, θ⟩ + pr₂^* σ`, read on `K.RightTranslation × N`, the space on which `K`
acts by `k • (g, n) = (g k⁻¹, k • n)`. -/
private abbrev inducedFormRT (σ : SmoothTwoForm IN N)
    (hf : ContMDiff IN 𝓘(ℝ, E →L[ℝ] ℝ) ∞ f) :
    SmoothTwoForm (I.prod IN) (K.RightTranslation × N) :=
  SmoothForm.mpullback _ (Subgroup.RightTranslation.contMDiff_prodMap_toRightTranslation_symm ∞)
    (inducedForm I G σ hf)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ EN]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ChartedSpace F K] [LieGroup 𝓘(ℝ, F) ∞ K] [ContMDiffSMul 𝓘(ℝ, F) I ∞ K G]
  [MulAction K N] [ContMDiffSMul 𝓘(ℝ, F) IN ∞ K N]

/-- **The orbit directions of `K` are null for the induced form.** The fundamental vector field of
`ξ ∈ 𝔨` for the action `k • (g, n) = (g k⁻¹, k • n)` is `((-ι ξ)^L(g), ξ_N(n))`, and the induced
form vanishes on it: the contraction of `-d⟨f, θ⟩` is `-d⟨f, ι ξ⟩`, by the derivative of the
equivariance of `f`, and that of `pr₂^* σ` is `d⟨f, ι ξ⟩`, by the moment map equation. -/
private theorem eval₂_inducedFormRT_fundamental (hf : ContMDiff IN 𝓘(ℝ, E →L[ℝ] ℝ) ∞ f)
    (hfK : ∀ (k : K) (n : N), f (k • n) = f n ∘L Lie.adjointContinuousLinearMap (I := I) (k : G)⁻¹)
    (hμ : σ.IsMomentMap (InfinitesimalAction.fundamental 𝓘(ℝ, F) K IN N)
      fun n ↦ (f n : E →ₗ[ℝ] ℝ) ∘ₗ (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap)
    (ξ : GroupLieAlgebra 𝓘(ℝ, F) K) (x : K.RightTranslation × N)
    (w : TangentSpace (I.prod IN) x) :
    (inducedFormRT (G := G) (K := K) σ hf).eval₂ x
      (InfinitesimalAction.fundamental 𝓘(ℝ, F) K (I.prod IN) (K.RightTranslation × N) ξ x) w =
      0 := by
  set ι := K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I
  have hfn : MDifferentiableAt IN 𝓘(ℝ, E →L[ℝ] ℝ) f x.2 := (hf x.2).mdifferentiableAt (by simp)
  have hι : MDifferentiableAt 𝓘(ℝ, F) I K.subtype 1 :=
    (SetLike.contMDiff_subtypeVal_of_contMDiffSMul (I' := 𝓘(ℝ, F)) (n := ∞) K).mdifferentiableAt
      (by simp)
  have hfv (ζ : GroupLieAlgebra I G) : mvfderiv IN f x.2 (fundamentalVectorField IN ξ x.2) ζ =
      f x.2 (⁅-ι ξ, ζ⁆ : GroupLieAlgebra I G) := by
    rw [mvfderiv_apply_fundamentalVectorField hfn K.subtype hι (hfK · x.2), neg_lie, ← lie_skew]
  have hσv (u : TangentSpace IN x.2) :
      σ.eval₂ x.2 (fundamentalVectorField IN ξ x.2) u = -mvfderiv IN f x.2 u (-ι ξ) := by
    rw [← InfinitesimalAction.fundamental_apply, hμ.eval₂_apply]
    -- The component `y ↦ (f y ∘ ι) ξ` of the moment map is `y ↦ f y (ι ξ)` by definition.
    refine (mvfderiv_clm_apply_const hfn (ι ξ) u).trans ?_
    -- `-ι ξ` is negated in `GroupLieAlgebra I G`, while `mvfderiv IN f x.2 u` is linear on the
    -- model space `E`; the two negations agree only up to unfolding, hence `erw`.
    erw [map_neg, neg_neg]
  rw [SmoothForm.eval₂_mpullback,
    Subgroup.RightTranslation.mfderiv_prodMap_toRightTranslation_symm_apply,
    Subgroup.RightTranslation.mfderiv_prodMap_toRightTranslation_symm_apply,
    InfinitesimalAction.fundamental_apply,
    Subgroup.RightTranslation.fundamentalVectorField_prod_apply]
  exact eval₂_inducedForm_eq_zero (I := I) (G := G) (IN := IN) (σ := σ) hf
    (p := (K.toRightTranslation.symm x.1, x.2))
    (v := (mulInvariantVectorField (-ι ξ) (K.toRightTranslation.symm x.1),
      fundamentalVectorField IN ξ x.2)) (ξ := -ι ξ) rfl hfv hσv w

omit [TopologicalSpace N] [FiniteDimensional ℝ E] in
/-- The pairing of `f (k • n)` is the coadjoint translate `Ad*_k (f n)`, when `f` is
`K`-equivariant. -/
private theorem coe_apply_smul
    (hfK : ∀ (k : K) (n : N), f (k • n) = f n ∘L Lie.adjointContinuousLinearMap (I := I) (k : G)⁻¹)
    (k : K) (n : N) :
    (f (k • n) : E →ₗ[ℝ] ℝ) = Lie.coadjointRepresentation ℝ I G k (f n : E →ₗ[ℝ] ℝ) :=
  LinearMap.ext fun ζ ↦ by
    rw [hfK]
    -- `(f n ∘ Ad_{k⁻¹}) ζ = f n (Ad_{k⁻¹} ζ)` holds by definition of the composition.
    exact (Lie.coadjointRepresentation_apply (I := I) (k : G) (f n : E →ₗ[ℝ] ℝ) ζ).symm

variable [I.Boundaryless] [IsClosed (K : Set G)] [IN.Boundaryless] [T2Space N]

/-- **The induced form is basic** for the projection `(g, n) ↦ [g, n]` onto `G ×_K N`, read on
`K.RightTranslation × N`. Let `f : N → 𝔤*` be `K`-equivariant, let the restriction
`n ↦ f n ∘ ι` of `f` to `𝔨` be a moment map of the action of `K` on `(N, σ)`, and let `σ` be
`K`-invariant. Then `-d⟨f, θ⟩ + pr₂^* σ` is invariant under `k • (g, n) = (g k⁻¹, k • n)` and
vanishes on the orbit directions of `K`. -/
theorem isBasic_inducedForm (hf : ContMDiff IN 𝓘(ℝ, E →L[ℝ] ℝ) ∞ f)
    (hfK : ∀ (k : K) (n : N), f (k • n) = f n ∘L Lie.adjointContinuousLinearMap (I := I) (k : G)⁻¹)
    (hσK : ∀ k : K, SmoothForm.mpullback (fun n : N ↦ k • n)
      (ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, F)) k) σ = σ)
    (hμ : σ.IsMomentMap (InfinitesimalAction.fundamental 𝓘(ℝ, F) K IN N)
      fun n ↦ (f n : E →ₗ[ℝ] ℝ) ∘ₗ (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap) :
    letI := BalancedProduct.rightTranslationChartedSpace K N I IN F
    RoughForm.IsBasic (V := ℝ) 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EN))
      (Quotient.mk (MulAction.orbitRel K (K.RightTranslation × N)))
      (SmoothForm.mpullback (Prod.map K.toRightTranslation.symm id)
        ((Subgroup.RightTranslation.contMDiff_toRightTranslation_symm ∞).prodMap contMDiff_id)
        (inducedForm I G σ hf)).val := by
  let _ := BalancedProduct.rightTranslationChartedSpace K N I IN F
  have hπ := BalancedProduct.isSubmersion_quotientMk_rightTranslation (K := K) (Z := N) (I := I)
    (IZ := IN) (F := F)
  refine SmoothTwoForm.isBasic_of_mpullback_eq_of_ker_mfderiv_le
    (τ := fun (k : K) (x : K.RightTranslation × N) ↦ k • x) (hπ.contMDiff.mdifferentiable (by simp))
    (fun k ↦ (ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, F)) (I' := I.prod IN) (n := ∞)
      k).mdifferentiable (by simp))
    (fun k ↦ funext fun x ↦ Quotient.sound ⟨k, rfl⟩) (fun x y hxy ↦ ?_) (fun x v hv ↦ ?_)
    (fun k ↦ ?_)
  · -- Two points with the same class differ by an element of `K`.
    obtain ⟨k, hk⟩ := Quotient.exact hxy
    exact .inr ⟨k⁻¹, by rw [← hk, inv_smul_smul]⟩
  · -- A vertical vector is an orbit direction, which is null.
    rw [BalancedProduct.ker_mfderiv_quotientMk_rightTranslation,
      InfinitesimalAction.mem_orbitTangent_iff] at hv
    obtain ⟨ξ, rfl⟩ := hv
    refine LinearMap.mem_ker.2 (LinearMap.ext fun w ↦ ?_)
    rw [SmoothForm.bilinFormAt_apply, LinearMap.zero_apply]
    exact eval₂_inducedFormRT_fundamental hf hfK hμ ξ x w
  · -- On representatives, `k` acts by right translation by `k⁻¹` and by `k` on `N`.
    have hφ := ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, F)) (I' := IN) (n := ∞) (M := N) k
    have hcomp : Prod.map K.toRightTranslation.symm id ∘ (fun x : K.RightTranslation × N ↦ k • x) =
        Prod.map (· * (k : G)⁻¹) (fun n : N ↦ k • n) ∘ Prod.map K.toRightTranslation.symm id :=
      funext fun x ↦ Prod.ext (by simp) rfl
    have h := congrArg Subtype.val (SmoothForm.mpullback_mpullback_of_comp_eq
      (ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, F)) (I' := I.prod IN) k)
      (Subgroup.RightTranslation.contMDiff_prodMap_toRightTranslation_symm ∞)
      (Subgroup.RightTranslation.contMDiff_prodMap_toRightTranslation_symm ∞)
      (contMDiff_mul_right.prodMap hφ) hcomp (inducedForm I G σ hf))
    rwa [mpullback_prodMap_mul_right_inducedForm hf hf (k : G)⁻¹ hφ (hfK k)
      (hσK k), SmoothForm.coe_mpullback] at h

variable (I G) in
/-- **The induced form on `G ×_K N`**: the descent of `-d⟨f, θ⟩ + pr₂^* σ` along the projection
`(g, n) ↦ [g, n]`, for `f : N → 𝔤*` `K`-equivariant with restriction to `𝔨` a moment map of the
action of `K` on `(N, σ)`, and `σ` `K`-invariant. It is the unique smooth two-form pulling back
to the induced form (`TauCeti.CotangentBundle.eq_balancedProductInducedForm_iff`). -/
def balancedProductInducedForm (σ : SmoothTwoForm IN N) (hf : ContMDiff IN 𝓘(ℝ, E →L[ℝ] ℝ) ∞ f)
    (hfK : ∀ (k : K) (n : N), f (k • n) = f n ∘L Lie.adjointContinuousLinearMap (I := I) (k : G)⁻¹)
    (hσK : ∀ k : K, SmoothForm.mpullback (fun n : N ↦ k • n)
      (ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, F)) k) σ = σ)
    (hμ : σ.IsMomentMap (InfinitesimalAction.fundamental 𝓘(ℝ, F) K IN N)
      fun n ↦ (f n : E →ₗ[ℝ] ℝ) ∘ₗ (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap) :
    letI := BalancedProduct.rightTranslationChartedSpace K N I IN F
    haveI := BalancedProduct.isManifold_rightTranslation (K := K) (Z := N) (I := I) (IZ := IN)
      (F := F)
    SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EN))
      (BalancedProduct K K.RightTranslation N) :=
  letI := BalancedProduct.rightTranslationChartedSpace K N I IN F
  haveI := BalancedProduct.isManifold_rightTranslation (K := K) (Z := N) (I := I) (IZ := IN)
    (F := F)
  SmoothForm.descendedForm (BalancedProduct.isSubmersion_quotientMk_rightTranslation (K := K)
    (Z := N) (I := I) (IZ := IN) (F := F)) Quotient.mk_surjective _
    (isBasic_inducedForm hf hfK hσK hμ)

variable {hf : ContMDiff IN 𝓘(ℝ, E →L[ℝ] ℝ) ∞ f}
  {hfK : ∀ (k : K) (n : N), f (k • n) = f n ∘L Lie.adjointContinuousLinearMap (I := I) (k : G)⁻¹}
  {hσK : ∀ k : K, SmoothForm.mpullback (fun n : N ↦ k • n)
    (ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, F)) k) σ = σ}
  {hμ : σ.IsMomentMap (InfinitesimalAction.fundamental 𝓘(ℝ, F) K IN N)
    fun n ↦ (f n : E →ₗ[ℝ] ℝ) ∘ₗ (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap}

/-- **The induced form on `G ×_K N` pulls back to the induced form** along the projection
`(g, n) ↦ [g, n]`, read on `K.RightTranslation × N`. -/
theorem mpullback_quotientMk_balancedProductInducedForm :
    letI := BalancedProduct.rightTranslationChartedSpace K N I IN F
    haveI := BalancedProduct.isManifold_rightTranslation (K := K) (Z := N) (I := I) (IZ := IN)
      (F := F)
    SmoothForm.mpullback _ (BalancedProduct.isSubmersion_quotientMk_rightTranslation (K := K)
        (Z := N) (I := I) (IZ := IN) (F := F)).contMDiff
        (balancedProductInducedForm I G σ hf hfK hσK hμ) =
      SmoothForm.mpullback (Prod.map K.toRightTranslation.symm id)
        ((Subgroup.RightTranslation.contMDiff_toRightTranslation_symm ∞).prodMap contMDiff_id)
        (inducedForm I G σ hf) := by
  let _ := BalancedProduct.rightTranslationChartedSpace K N I IN F
  have := BalancedProduct.isManifold_rightTranslation (K := K) (Z := N) (I := I) (IZ := IN)
    (F := F)
  exact SmoothForm.mpullback_descendedForm

/-- **Uniqueness of the induced form on `G ×_K N`**: it is the only smooth two-form whose pullback
along `(g, n) ↦ [g, n]` is the induced form. -/
theorem eq_balancedProductInducedForm_iff :
    letI := BalancedProduct.rightTranslationChartedSpace K N I IN F
    haveI := BalancedProduct.isManifold_rightTranslation (K := K) (Z := N) (I := I) (IZ := IN)
      (F := F)
    ∀ β : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EN))
      (BalancedProduct K K.RightTranslation N),
      β = balancedProductInducedForm I G σ hf hfK hσK hμ ↔
        SmoothForm.mpullback _ (BalancedProduct.isSubmersion_quotientMk_rightTranslation (K := K)
          (Z := N) (I := I) (IZ := IN) (F := F)).contMDiff β =
        SmoothForm.mpullback (Prod.map K.toRightTranslation.symm id)
          ((Subgroup.RightTranslation.contMDiff_toRightTranslation_symm ∞).prodMap contMDiff_id)
          (inducedForm I G σ hf) := by
  let _ := BalancedProduct.rightTranslationChartedSpace K N I IN F
  have := BalancedProduct.isManifold_rightTranslation (K := K) (Z := N) (I := I) (IZ := IN)
    (F := F)
  exact fun β ↦ SmoothForm.eq_descendedForm_iff

/-- **The induced form on `G ×_K N` at `[1, n]`.** On images of tangent vectors `(v, u)` and
`(w, u')` at `(1, n)`, it is `df_n u' v - df_n u w + f n ⁅v, w⁆ + σ(u, u')`. -/
theorem eval₂_balancedProductInducedForm_mfderiv_one (n : N)
    (v w : TangentSpace (I.prod IN) (K.toRightTranslation 1, n)) :
    letI := BalancedProduct.rightTranslationChartedSpace K N I IN F
    haveI := BalancedProduct.isManifold_rightTranslation (K := K) (Z := N) (I := I) (IZ := IN)
      (F := F)
    (balancedProductInducedForm I G σ hf hfK hσK hμ).eval₂
        (Quotient.mk (MulAction.orbitRel K (K.RightTranslation × N)) (K.toRightTranslation 1, n))
        (mfderiv (I.prod IN) 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EN))
          (Quotient.mk (MulAction.orbitRel K (K.RightTranslation × N))) _ v)
        (mfderiv (I.prod IN) 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EN))
          (Quotient.mk (MulAction.orbitRel K (K.RightTranslation × N))) _ w) =
      mvfderiv IN f n w.2 v.1 - mvfderiv IN f n v.2 w.1 +
        Module.Dual.kirillovForm (L := GroupLieAlgebra I G) (f n : E →ₗ[ℝ] ℝ) v.1 w.1 +
        σ.eval₂ n v.2 w.2 := by
  let _ := BalancedProduct.rightTranslationChartedSpace K N I IN F
  have := BalancedProduct.isManifold_rightTranslation (K := K) (Z := N) (I := I) (IZ := IN)
    (F := F)
  rw [← SmoothForm.eval₂_mpullback _ (BalancedProduct.isSubmersion_quotientMk_rightTranslation
      (K := K) (Z := N) (I := I) (IZ := IN) (F := F)).contMDiff,
    mpullback_quotientMk_balancedProductInducedForm, SmoothForm.eval₂_mpullback,
    Subgroup.RightTranslation.mfderiv_prodMap_toRightTranslation_symm_apply,
    Subgroup.RightTranslation.mfderiv_prodMap_toRightTranslation_symm_apply]
  -- The tangent spaces of `K.RightTranslation × N` and of `G × N` at `(1, n)` are both the model
  -- space `E × EN`; the formula is elaborated on `G × N` before being applied to `v` and `w`.
  have h := eval₂_inducedForm_one (I := I) (G := G) (σ := σ) hf n
  exact h v w

/-- **The fibre of `G ×_K N` carries `σ`.** Along the inclusion `n ↦ [1, n]` of the fibre, the
induced form on `G ×_K N` pulls back to `σ`. -/
theorem mpullback_mk_one_balancedProductInducedForm :
    letI := BalancedProduct.rightTranslationChartedSpace K N I IN F
    haveI := BalancedProduct.isManifold_rightTranslation (K := K) (Z := N) (I := I) (IZ := IN)
      (F := F)
    SmoothForm.mpullback (fun n : N ↦ BalancedProduct.mk K (K.toRightTranslation 1) n)
        (BalancedProduct.contMDiff_mk_rightTranslation (I := I) (IZ := IN) (F := F) 1)
        (balancedProductInducedForm I G σ hf hfK hσK hμ) = σ := by
  let _ := BalancedProduct.rightTranslationChartedSpace K N I IN F
  have := BalancedProduct.isManifold_rightTranslation (K := K) (Z := N) (I := I) (IZ := IN)
    (F := F)
  have hq := (BalancedProduct.isSubmersion_quotientMk_rightTranslation (K := K) (Z := N) (I := I)
    (IZ := IN) (F := F)).contMDiff
  -- A tangent vector of the fibre has no component along `G`, so of the induced form
  -- `df_n u' v - df_n u w + f n ⁅v, w⁆ + σ(u, u')` at `[1, n]` only `σ(u, u')` remains.
  refine SmoothBundleForm.ext_eval₂ fun n u w ↦ ?_
  -- The differential of `n ↦ [1, n]` sends `u` to the image of `(0, u)` under the projection.
  have hd (u : TangentSpace IN n) :
      mfderiv IN 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EN))
          (fun n : N ↦ BalancedProduct.mk K (K.toRightTranslation 1) n) n u =
        mfderiv (I.prod IN) 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EN))
          (Quotient.mk (MulAction.orbitRel K (K.RightTranslation × N)))
          (K.toRightTranslation 1, n) (0, u) := by
    have hi : MDifferentiableAt IN (I.prod IN) (fun n : N ↦ (K.toRightTranslation 1, n)) n :=
      mdifferentiableAt_const.prodMk mdifferentiableAt_id
    refine (mfderiv_comp_apply (g := Quotient.mk (MulAction.orbitRel K (K.RightTranslation × N)))
      n ((hq _).mdifferentiableAt (by simp)) hi u).trans ?_
    rw [mfderiv_prod_right]
    exact congrArg _ (ContinuousLinearMap.inr_apply u)
  rw [SmoothForm.eval₂_mpullback, hd, hd]
  refine (eval₂_balancedProductInducedForm_mfderiv_one (hf := hf) (hfK := hfK) (hσK := hσK)
    (hμ := hμ) n (0, u) (0, w)).trans ?_
  simp only [map_zero, sub_zero, zero_add]
  -- The Kirillov–Kostant–Souriau term vanishes on the zero vectors of the Lie algebra.
  convert zero_add (σ.eval₂ n u w) using 2
  exact LinearMap.map_zero₂ _ _

/-- **The induced form on `G ×_K N` is closed** when `σ` is. -/
theorem isClosed_balancedProductInducedForm (hσ : σ.IsClosed) :
    letI := BalancedProduct.rightTranslationChartedSpace K N I IN F
    haveI := BalancedProduct.isManifold_rightTranslation (K := K) (Z := N) (I := I) (IZ := IN)
      (F := F)
    (balancedProductInducedForm I G σ hf hfK hσK hμ).IsClosed := by
  let _ := BalancedProduct.rightTranslationChartedSpace K N I IN F
  have := BalancedProduct.isManifold_rightTranslation (K := K) (Z := N) (I := I) (IZ := IN)
    (F := F)
  exact SmoothForm.isClosed_descendedForm_iff.2 ((isClosed_inducedForm hf hσ).mpullback _ _)

/-- **The induced form on `G ×_K N` in terms of representatives.** On the images of tangent
vectors `v` and `w` of `G × N` under the differential of the projection, the induced form on
`G ×_K N` takes the value of the induced form on `G × N`. -/
theorem eval₂_balancedProductInducedForm_mfderiv_quotientMk (x : K.RightTranslation × N)
    (v w : TangentSpace (I.prod IN) x) :
    letI := BalancedProduct.rightTranslationChartedSpace K N I IN F
    haveI := BalancedProduct.isManifold_rightTranslation (K := K) (Z := N) (I := I) (IZ := IN)
      (F := F)
    (balancedProductInducedForm I G σ hf hfK hσK hμ).eval₂
        (Quotient.mk (MulAction.orbitRel K (K.RightTranslation × N)) x)
        (mfderiv (I.prod IN) 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EN))
          (Quotient.mk (MulAction.orbitRel K (K.RightTranslation × N))) x v)
        (mfderiv (I.prod IN) 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EN))
          (Quotient.mk (MulAction.orbitRel K (K.RightTranslation × N))) x w) =
      (inducedForm I G σ hf).eval₂ (K.toRightTranslation.symm x.1, x.2) v w := by
  let _ := BalancedProduct.rightTranslationChartedSpace K N I IN F
  have := BalancedProduct.isManifold_rightTranslation (K := K) (Z := N) (I := I) (IZ := IN)
    (F := F)
  rw [← SmoothForm.eval₂_mpullback _ (BalancedProduct.isSubmersion_quotientMk_rightTranslation
      (K := K) (Z := N) (I := I) (IZ := IN) (F := F)).contMDiff,
    mpullback_quotientMk_balancedProductInducedForm, SmoothForm.eval₂_mpullback,
    Subgroup.RightTranslation.mfderiv_prodMap_toRightTranslation_symm_apply,
    Subgroup.RightTranslation.mfderiv_prodMap_toRightTranslation_symm_apply]
  -- `Prod.map K.toRightTranslation.symm id x` is `(K.toRightTranslation.symm x.1, x.2)`.
  rfl

/-- **The induced form on `G ×_K N` is `G`-invariant**: the action `[g, n] ↦ [k g, n]` of `k ∈ G`
preserves it, as left translation of the `G`-factor preserves the induced form on `G × N`. -/
theorem mpullback_smul_balancedProductInducedForm (k : G) :
    letI := BalancedProduct.rightTranslationChartedSpace K N I IN F
    haveI := BalancedProduct.isManifold_rightTranslation (K := K) (Z := N) (I := I) (IZ := IN)
      (F := F)
    haveI := BalancedProduct.contMDiffSMul_rightTranslation (K := K) (Z := N) (I := I) (IZ := IN)
      (F := F)
    SmoothForm.mpullback (fun y : BalancedProduct K K.RightTranslation N ↦ k • y)
        (ContMDiffSMul.contMDiff_const_smul (I := I) k)
        (balancedProductInducedForm I G σ hf hfK hσK hμ) =
      balancedProductInducedForm I G σ hf hfK hσK hμ := by
  let _ := BalancedProduct.rightTranslationChartedSpace K N I IN F
  have := BalancedProduct.isManifold_rightTranslation (K := K) (Z := N) (I := I) (IZ := IN)
    (F := F)
  have := BalancedProduct.contMDiffSMul_rightTranslation (K := K) (Z := N) (I := I) (IZ := IN)
    (F := F)
  have hq := BalancedProduct.isSubmersion_quotientMk_rightTranslation (K := K) (Z := N) (I := I)
    (IZ := IN) (F := F)
  have he := Subgroup.RightTranslation.contMDiff_prodMap_toRightTranslation_symm (K := K) (I := I)
    (IZ := IN) (Z := N) ∞
  -- On representatives, `k` acts by `(g, n) ↦ (k g, n)`, which preserves the induced form.
  have hL : ContMDiff (I.prod IN) (I.prod IN) ∞
      (Prod.map (K.toRightTranslation ∘ (k * ·) ∘ K.toRightTranslation.symm) (id : N → N)) :=
    ((Subgroup.RightTranslation.contMDiff_toRightTranslation ∞).comp (contMDiff_mul_left.comp
      (Subgroup.RightTranslation.contMDiff_toRightTranslation_symm ∞))).prodMap contMDiff_id
  refine SmoothForm.mpullback_injective_of_surjective hq.contMDiff Quotient.mk_surjective
    (hq.surjective_mfderiv (by simp)) ?_
  rw [SmoothForm.mpullback_mpullback_of_comp_eq hq.contMDiff
      (ContMDiffSMul.contMDiff_const_smul (I := I) k) hL hq.contMDiff (hcomp := rfl),
    mpullback_quotientMk_balancedProductInducedForm,
    SmoothForm.mpullback_mpullback_of_comp_eq hL he he
      (contMDiff_mul_left.prodMap contMDiff_id) (g' := Prod.map (k * ·) (id : N → N))
      (hcomp := rfl),
    mpullback_prodMap_mul_left_inducedForm]

/-! ### The moment map -/

variable (G) in
/-- **The moment map of the induced space** `[g, n] ↦ Ad*_g (f n)` on `G ×_K N`, well defined since
`f` is `K`-equivariant: `Ad*_(g k⁻¹) (f (k • n)) = Ad*_g (f n)`. -/
def balancedProductInducedMomentMap
    (hfK : ∀ (k : K) (n : N),
      f (k • n) = f n ∘L Lie.adjointContinuousLinearMap (I := I) (k : G)⁻¹) :
    BalancedProduct K K.RightTranslation N → Module.Dual ℝ (GroupLieAlgebra I G) :=
  Quotient.lift (fun x ↦ Lie.coadjointRepresentation ℝ I G (K.toRightTranslation.symm x.1)
    (f x.2 : E →ₗ[ℝ] ℝ)) fun _ y ⟨k, hk⟩ ↦ by
      rw [← hk, Prod.smul_fst, Prod.smul_snd, coe_apply_smul hfK,
        Subgroup.RightTranslation.toRightTranslation_symm_smul]
      -- `Ad*_(g k⁻¹) (Ad*_k ν) = Ad*_(g k⁻¹ k) ν`: the product of `Module.End` acts by
      -- composition.
      exact (LinearMap.congr_fun (map_mul (Lie.coadjointRepresentation ℝ I G) _ (k : G))
        _).symm.trans (by rw [inv_mul_cancel_right])

omit [TopologicalSpace N] [FiniteDimensional ℝ E] [I.Boundaryless] [IsClosed (K : Set G)]
  [T2Space N] in
/-- The moment map of the induced space at `[g, n]` is `Ad*_g (f n)`. -/
@[simp]
theorem balancedProductInducedMomentMap_mk (g : G) (n : N) :
    balancedProductInducedMomentMap G hfK (BalancedProduct.mk K (K.toRightTranslation g) n) =
      Lie.coadjointRepresentation ℝ I G g (f n : E →ₗ[ℝ] ℝ) := by
  simp [balancedProductInducedMomentMap]

omit [TopologicalSpace N] [FiniteDimensional ℝ E] [I.Boundaryless] [IsClosed (K : Set G)]
  [T2Space N] in
/-- **The momentum map on the fibre.** On the fibre `n ↦ [1, n]`, the momentum map
`[g, n] ↦ Ad*_g (f n)` of `G ×_K N` is `f`. -/
theorem balancedProductInducedMomentMap_mk_one (n : N) :
    balancedProductInducedMomentMap G hfK (BalancedProduct.mk K (K.toRightTranslation 1) n) =
      (f n : E →ₗ[ℝ] ℝ) := by
  rw [balancedProductInducedMomentMap_mk, map_one]
  exact one_apply_eq_self _

omit [TopologicalSpace N] [FiniteDimensional ℝ E] [I.Boundaryless] [IsClosed (K : Set G)]
  [T2Space N] in
/-- **The level of the momentum map through a class `[g, n]`.** If `g` fixes `ν` under the
coadjoint action, the momentum map `[g, n] ↦ Ad*_g (f n)` of `G ×_K N` takes the value `ν` at
`[g, n]` exactly when `f n = ν`. -/
theorem balancedProductInducedMomentMap_mk_eq_iff_apply_eq {ν : E →L[ℝ] ℝ} (g : G)
    (hν : Lie.coadjointRepresentation ℝ I G g (ν : E →ₗ[ℝ] ℝ) = (ν : E →ₗ[ℝ] ℝ)) (n : N) :
    balancedProductInducedMomentMap G hfK (BalancedProduct.mk K (K.toRightTranslation g) n) =
        (ν : E →ₗ[ℝ] ℝ) ↔ f n = ν := by
  rw [balancedProductInducedMomentMap_mk, ← ContinuousLinearMap.coe_inj]
  -- `Ad*_g` is injective and fixes `ν`.
  conv_lhs => rw [← hν]
  exact (Function.LeftInverse.injective
    (Representation.inv_self_apply (Lie.coadjointRepresentation ℝ I G) g)).eq_iff

omit [TopologicalSpace N] [FiniteDimensional ℝ E] [I.Boundaryless] [IsClosed (K : Set G)]
  [T2Space N] in
/-- **The momentum map of a commutative group** is read off the fibre: if `G` is commutative, its
coadjoint action is trivial, so the momentum map of `G ×_K N` is `[g, n] ↦ f n`. -/
theorem balancedProductInducedMomentMap_mk_of_isMulCommutative [IsMulCommutative G] (g : G)
    (n : N) :
    balancedProductInducedMomentMap G hfK (BalancedProduct.mk K (K.toRightTranslation g) n) =
      (f n : E →ₗ[ℝ] ℝ) := by
  rw [balancedProductInducedMomentMap_mk, Lie.coadjointRepresentation_eq_one]
  exact one_apply_eq_self _

omit [TopologicalSpace N] [FiniteDimensional ℝ E] [I.Boundaryless] [IsClosed (K : Set G)]
  [T2Space N] in
/-- **The momentum map of a commutative group is invariant**: if `G` is commutative, the momentum
map of `G ×_K N` satisfies `μ_Y (g • y) = μ_Y y`. -/
@[simp]
theorem balancedProductInducedMomentMap_smul_of_isMulCommutative [IsMulCommutative G] (g : G)
    (y : BalancedProduct K K.RightTranslation N) :
    balancedProductInducedMomentMap G hfK (g • y) = balancedProductInducedMomentMap G hfK y := by
  induction y using BalancedProduct.induction_on_toRightTranslation with
  | h g' n =>
    rw [BalancedProduct.smul_mk_toRightTranslation,
      balancedProductInducedMomentMap_mk_of_isMulCommutative,
      balancedProductInducedMomentMap_mk_of_isMulCommutative]

omit [TopologicalSpace N] [FiniteDimensional ℝ E] [I.Boundaryless] [IsClosed (K : Set G)]
  [T2Space N] in
/-- **The image of the momentum map of a commutative group** is that of `f`: if `G` is
commutative, the momentum map of `G ×_K N` takes exactly the values of `f`, read in `𝔤*`. -/
theorem range_balancedProductInducedMomentMap_of_isMulCommutative [IsMulCommutative G] :
    Set.range (balancedProductInducedMomentMap G hfK) = Set.range fun n ↦ (f n : E →ₗ[ℝ] ℝ) := by
  ext c
  constructor
  · rintro ⟨y, rfl⟩
    induction y using BalancedProduct.induction_on_toRightTranslation with
    | h g n => exact ⟨n, (balancedProductInducedMomentMap_mk_of_isMulCommutative g n).symm⟩
  · rintro ⟨n, rfl⟩
    exact ⟨_, balancedProductInducedMomentMap_mk_of_isMulCommutative 1 n⟩

/-- **The moment map of the induced space** `G ×_K N`. For the left action `k • [g, n] = [k g, n]`
of `G`, the map `[g, n] ↦ Ad*_g (f n)` is a coadjoint-equivariant moment map of the induced form
on `G ×_K N`. It descends from the moment map `(g, n) ↦ Ad*_g (f n)` of `-d⟨f, θ⟩ + pr₂^* σ`
on `G × N` (`TauCeti.CotangentBundle.isMomentMap_inducedForm`). -/
theorem isEquivariantMomentMap_balancedProductInducedForm :
    letI := BalancedProduct.rightTranslationChartedSpace K N I IN F
    haveI := BalancedProduct.isManifold_rightTranslation (K := K) (Z := N) (I := I) (IZ := IN)
      (F := F)
    haveI := BalancedProduct.contMDiffSMul_rightTranslation (K := K) (Z := N) (I := I) (IZ := IN)
      (F := F)
    (balancedProductInducedForm I G σ hf hfK hσK hμ).IsEquivariantMomentMap
      (balancedProductInducedMomentMap G hfK) := by
  let _ := BalancedProduct.rightTranslationChartedSpace K N I IN F
  have := BalancedProduct.isManifold_rightTranslation (K := K) (Z := N) (I := I) (IZ := IN)
    (F := F)
  have := BalancedProduct.contMDiffSMul_rightTranslation (K := K) (Z := N) (I := I) (IZ := IN)
    (F := F)
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have hπ := BalancedProduct.isSubmersion_quotientMk_rightTranslation (K := K) (Z := N) (I := I)
    (IZ := IN) (F := F)
  refine ⟨(isMomentMap_inducedForm (G := G) (σ := σ) hf).of_comp_eq
    (Subgroup.RightTranslation.contMDiff_prodMap_toRightTranslation_symm ∞) hπ
    mpullback_quotientMk_balancedProductInducedForm Quotient.mk_surjective
    (fun ξ x ↦ ⟨(fundamentalVectorField I ξ (K.toRightTranslation.symm x.1), 0), ?_,
      (BalancedProduct.mfderiv_quotientMk_fundamentalVectorField_rightTranslation ξ x).trans
        (congrFun (InfinitesimalAction.fundamental_apply ξ) _).symm⟩)
    (funext fun x ↦ rfl), fun g y ↦ ?_⟩
  · -- The lift `(ξ_G(g), 0)` is the generator of left multiplication on the first factor.
    refine (Subgroup.RightTranslation.mfderiv_prodMap_toRightTranslation_symm_apply x _).trans ?_
    simp only [InfinitesimalAction.prod_apply, InfinitesimalAction.zero_apply,
      InfinitesimalAction.fundamental_apply]
    exact Prod.ext
      (prodVectorField_fst (fundamentalVectorField I ξ) (0 : ∀ n : N, TangentSpace IN n)
        (Prod.map K.toRightTranslation.symm id x)).symm
      (prodVectorField_snd (fundamentalVectorField I ξ) (0 : ∀ n : N, TangentSpace IN n)
        (Prod.map K.toRightTranslation.symm id x)).symm
  · induction y using BalancedProduct.induction_on_toRightTranslation with
    | h g' n =>
      rw [BalancedProduct.smul_mk_toRightTranslation, balancedProductInducedMomentMap_mk,
        balancedProductInducedMomentMap_mk, map_mul]
      exact mul_apply_eq_comp _ _ _

/-! ### Naturality in the fibre -/

section Naturality

variable {EN' HN' : Type*} [NormedAddCommGroup EN'] [NormedSpace ℝ EN'] [FiniteDimensional ℝ EN']
  [TopologicalSpace HN'] {IN' : ModelWithCorners ℝ EN' HN'} [IN'.Boundaryless] {N' : Type*}
  [TopologicalSpace N'] [ChartedSpace HN' N'] [IsManifold IN' ∞ N'] [T2Space N'] [MulAction K N']
  [ContMDiffSMul 𝓘(ℝ, F) IN' ∞ K N'] {σ' : SmoothTwoForm IN' N'} {f' : N' → E →L[ℝ] ℝ}
  {hf' : ContMDiff IN' 𝓘(ℝ, E →L[ℝ] ℝ) ∞ f'}
  {hfK' : ∀ (k : K) (n : N'),
    f' (k • n) = f' n ∘L Lie.adjointContinuousLinearMap (I := I) (k : G)⁻¹}
  {hσK' : ∀ k : K, SmoothForm.mpullback (fun n : N' ↦ k • n)
    (ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, F)) k) σ' = σ'}
  {hμ' : σ'.IsMomentMap (InfinitesimalAction.fundamental 𝓘(ℝ, F) K IN' N')
    fun n ↦ (f' n : E →ₗ[ℝ] ℝ) ∘ₗ (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap}
  {φ : N → N'} (hφK : ∀ (k : K) (n : N), φ (k • n) = k • φ n)

/-- **Naturality of the induced form on `G ×_K N` in the fibre.** Let `φ : N → N'` be a smooth
`K`-equivariant map with `f' ∘ φ = f` and `φ^* σ' = σ`. Then `[g, n] ↦ [g, φ n]` pulls the induced
form of `G ×_K N'` back to that of `G ×_K N`. For a `K`-equivariant diffeomorphism `φ`, it is a
`G`-equivariant symplectomorphism of the induced spaces
(`TauCeti.BalancedProduct.congrRightDiffeomorphRightTranslation`), intertwining their moment maps
(`TauCeti.CotangentBundle.balancedProductInducedMomentMap_mapRight`). -/
theorem mpullback_mapRight_balancedProductInducedForm (hφ : ContMDiff IN IN' ∞ φ)
    (hfφ : ∀ n, f' (φ n) = f n) (hσφ : SmoothForm.mpullback φ hφ σ' = σ) :
    letI := BalancedProduct.rightTranslationChartedSpace K N I IN F
    letI := BalancedProduct.rightTranslationChartedSpace K N' I IN' F
    haveI := BalancedProduct.isManifold_rightTranslation (K := K) (Z := N) (I := I) (IZ := IN)
      (F := F)
    haveI := BalancedProduct.isManifold_rightTranslation (K := K) (Z := N') (I := I) (IZ := IN')
      (F := F)
    SmoothForm.mpullback (BalancedProduct.mapRight φ hφK)
        (BalancedProduct.contMDiff_mapRight_rightTranslation le_rfl hφK hφ)
        (balancedProductInducedForm I G σ' hf' hfK' hσK' hμ') =
      balancedProductInducedForm I G σ hf hfK hσK hμ := by
  let _ := BalancedProduct.rightTranslationChartedSpace K N I IN F
  let _ := BalancedProduct.rightTranslationChartedSpace K N' I IN' F
  have := BalancedProduct.isManifold_rightTranslation (K := K) (Z := N) (I := I) (IZ := IN)
    (F := F)
  have := BalancedProduct.isManifold_rightTranslation (K := K) (Z := N') (I := I) (IZ := IN')
    (F := F)
  have hπ := BalancedProduct.isSubmersion_quotientMk_rightTranslation (K := K) (Z := N) (I := I)
    (IZ := IN) (F := F)
  have hπ' := BalancedProduct.isSubmersion_quotientMk_rightTranslation (K := K) (Z := N')
    (I := I) (IZ := IN') (F := F)
  refine (eq_balancedProductInducedForm_iff _).2 ?_
  -- On representatives, `[g, n] ↦ [g, φ n]` is `id × φ`, which commutes with the identification
  -- of `G` with `K.RightTranslation`.
  rw [SmoothForm.mpullback_mpullback_of_comp_eq hπ.contMDiff
      (BalancedProduct.contMDiff_mapRight_rightTranslation le_rfl hφK hφ)
      (contMDiff_id.prodMap hφ) hπ'.contMDiff
      (funext fun x ↦ BalancedProduct.mapRight_mk φ hφK x.1 x.2),
    mpullback_quotientMk_balancedProductInducedForm,
    SmoothForm.mpullback_mpullback_of_comp_eq (contMDiff_id.prodMap hφ)
      (Subgroup.RightTranslation.contMDiff_prodMap_toRightTranslation_symm ∞)
      (Subgroup.RightTranslation.contMDiff_prodMap_toRightTranslation_symm ∞)
      (contMDiff_id.prodMap hφ) rfl,
    mpullback_prodMap_id_inducedForm hf hf' hφ hfφ hσφ]

/-- **A symplectic equivariant diffeomorphism of fibres induces a symplectomorphism of the induced
spaces.** Let `φ : N ≃ N'` be a `K`-equivariant diffeomorphism with `f' ∘ φ = f` and `φ^* σ' = σ`.
Then the diffeomorphism `[g, n] ↦ [g, φ n]` of `G ×_K N` onto `G ×_K N'` pulls the induced form of
`G ×_K N'` back to that of `G ×_K N`. -/
theorem mpullback_congrRightDiffeomorphRightTranslation_balancedProductInducedForm
    (φ : N ≃ₘ⟮IN, IN'⟯ N') (hφK : ∀ (k : K) (n : N), φ (k • n) = k • φ n)
    (hfφ : ∀ n, f' (φ n) = f n) (hσφ : SmoothForm.mpullback φ φ.contMDiff σ' = σ) :
    letI := BalancedProduct.rightTranslationChartedSpace K N I IN F
    letI := BalancedProduct.rightTranslationChartedSpace K N' I IN' F
    haveI := BalancedProduct.isManifold_rightTranslation (K := K) (Z := N) (I := I) (IZ := IN)
      (F := F)
    haveI := BalancedProduct.isManifold_rightTranslation (K := K) (Z := N') (I := I) (IZ := IN')
      (F := F)
    SmoothForm.mpullback (BalancedProduct.congrRightDiffeomorphRightTranslation I F le_rfl φ hφK)
        (BalancedProduct.congrRightDiffeomorphRightTranslation I F le_rfl φ hφK).contMDiff
        (balancedProductInducedForm I G σ' hf' hfK' hσK' hμ') =
      balancedProductInducedForm I G σ hf hfK hσK hμ := by
  let _ := BalancedProduct.rightTranslationChartedSpace K N I IN F
  let _ := BalancedProduct.rightTranslationChartedSpace K N' I IN' F
  have := BalancedProduct.isManifold_rightTranslation (K := K) (Z := N) (I := I) (IZ := IN)
    (F := F)
  have := BalancedProduct.isManifold_rightTranslation (K := K) (Z := N') (I := I) (IZ := IN')
    (F := F)
  rw [SmoothForm.mpullback_congr _
    (BalancedProduct.contMDiff_mapRight_rightTranslation le_rfl hφK φ.contMDiff)
    (BalancedProduct.coe_congrRightDiffeomorphRightTranslation le_rfl φ hφK)]
  exact mpullback_mapRight_balancedProductInducedForm hφK φ.contMDiff hfφ hσφ

/-- **The fibre diffeomorphism of balanced products is symplectic.** Let `e : N ≃ N'` be a
`K`-equivariant diffeomorphism with `f' ∘ e = f` and `e^* σ' = σ`. Then the diffeomorphism
`[g, n] ↦ [g, e n]` of `G ×_K N` onto `G ×_K N'` is a symplectic map from the induced form of
`(N, σ, f)` to that of `(N', σ', f')`. This restates
`mpullback_congrRightDiffeomorphRightTranslation_balancedProductInducedForm`. -/
theorem isSymplecticMap_congrRightDiffeomorphRightTranslation (e : N ≃ₘ⟮IN, IN'⟯ N')
    (heK : ∀ (k : K) (n : N), e (k • n) = k • e n) (hfe : ∀ n, f' (e n) = f n)
    (hσe : SmoothForm.mpullback e e.contMDiff σ' = σ) :
    letI := BalancedProduct.rightTranslationChartedSpace K N I IN F
    letI := BalancedProduct.rightTranslationChartedSpace K N' I IN' F
    haveI := BalancedProduct.isManifold_rightTranslation (K := K) (Z := N) (I := I) (IZ := IN)
      (F := F)
    haveI := BalancedProduct.isManifold_rightTranslation (K := K) (Z := N') (I := I) (IZ := IN')
      (F := F)
    (balancedProductInducedForm I G σ hf hfK hσK hμ).IsSymplecticMap
      (balancedProductInducedForm I G σ' hf' hfK' hσK' hμ')
      (BalancedProduct.congrRightDiffeomorphRightTranslation I F le_rfl e heK) := by
  let _ := BalancedProduct.rightTranslationChartedSpace K N I IN F
  let _ := BalancedProduct.rightTranslationChartedSpace K N' I IN' F
  have := BalancedProduct.isManifold_rightTranslation (K := K) (Z := N) (I := I) (IZ := IN)
    (F := F)
  have := BalancedProduct.isManifold_rightTranslation (K := K) (Z := N') (I := I) (IZ := IN')
    (F := F)
  rw [SmoothTwoForm.isSymplecticMap_iff_mpullback_eq
    (BalancedProduct.congrRightDiffeomorphRightTranslation I F le_rfl e heK).contMDiff]
  exact mpullback_congrRightDiffeomorphRightTranslation_balancedProductInducedForm e heK hfe hσe

/-- **Transport of symplectic charts onto `G ×_K N` along a fibre diffeomorphism.** Let `Φ` be a
chart from an open subset of a manifold `M` onto an open subset of `G ×_K N` which is a symplectic
map on `s ⊆ Φ.source` from a two-form `τ` on `M` to the induced form of `(N, σ, f)`, and let
`e : N ≃ N'` be a `K`-equivariant diffeomorphism with `f' ∘ e = f` and `e^* σ' = σ`. Then `Φ`
followed by the diffeomorphism `[g, n] ↦ [g, e n]` of `G ×_K N` onto `G ×_K N'` is a symplectic map
on `s` from `τ` to the induced form of `(N', σ', f')`. This composes `Φ` with the symplectic map
`TauCeti.CotangentBundle.isSymplecticMap_congrRightDiffeomorphRightTranslation`. -/
theorem isSymplecticMapOn_balancedProductInducedForm_trans_congrRightDiffeomorphRightTranslation
    {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
    {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
    [IsManifold IM ∞ M] {τ : SmoothTwoForm IM M} (e : N ≃ₘ⟮IN, IN'⟯ N')
    (heK : ∀ (k : K) (n : N), e (k • n) = k • e n) (hfe : ∀ n, f' (e n) = f n)
    (hσe : SmoothForm.mpullback e e.contMDiff σ' = σ) :
    letI := BalancedProduct.rightTranslationChartedSpace K N I IN F
    letI := BalancedProduct.rightTranslationChartedSpace K N' I IN' F
    haveI := BalancedProduct.isManifold_rightTranslation (K := K) (Z := N) (I := I) (IZ := IN)
      (F := F)
    haveI := BalancedProduct.isManifold_rightTranslation (K := K) (Z := N') (I := I) (IZ := IN')
      (F := F)
    ∀ (Φ : PartialDiffeomorph IM 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EN)) M
        (BalancedProduct K K.RightTranslation N) ∞) {s : Set M}, s ⊆ Φ.source →
      τ.IsSymplecticMapOn (balancedProductInducedForm I G σ hf hfK hσK hμ) Φ s →
      τ.IsSymplecticMapOn (balancedProductInducedForm I G σ' hf' hfK' hσK' hμ')
        (Φ.trans (BalancedProduct.congrRightDiffeomorphRightTranslation I F le_rfl e
          heK).toPartialDiffeomorph) s := by
  let _ := BalancedProduct.rightTranslationChartedSpace K N I IN F
  let _ := BalancedProduct.rightTranslationChartedSpace K N' I IN' F
  have := BalancedProduct.isManifold_rightTranslation (K := K) (Z := N) (I := I) (IZ := IN)
    (F := F)
  have := BalancedProduct.isManifold_rightTranslation (K := K) (Z := N') (I := I) (IZ := IN')
    (F := F)
  intro Φ s hs hΦ
  set Ψ := BalancedProduct.congrRightDiffeomorphRightTranslation I F le_rfl e heK
  rw [PartialDiffeomorph.coe_trans, Diffeomorph.coe_toPartialDiffeomorph]
  exact ((isSymplecticMap_congrRightDiffeomorphRightTranslation e heK hfe hσe).isSymplecticMapOn
    _).comp hΦ (Set.mapsTo_univ _ _) (fun x _ ↦ Ψ.mdifferentiable (by simp) (Φ x))
    fun x hx ↦ Φ.mdifferentiableAt (by simp) (hs hx)

omit [TopologicalSpace N] [FiniteDimensional ℝ E] [I.Boundaryless] [IsClosed (K : Set G)]
  [T2Space N] [TopologicalSpace N'] [FiniteDimensional ℝ EN'] [IN'.Boundaryless]
  [IsManifold IN' ∞ N'] [T2Space N'] [ContMDiffSMul 𝓘(ℝ, F) IN' ∞ K N'] in
/-- **Naturality of the moment map of `G ×_K N` in the fibre.** For a `K`-equivariant map
`φ : N → N'` with `f' ∘ φ = f`, the map `[g, n] ↦ [g, φ n]` carries the moment map
`[g, n] ↦ Ad*_g (f n)` of `G ×_K N` to that of `G ×_K N'`. -/
theorem balancedProductInducedMomentMap_mapRight (hfφ : ∀ n, f' (φ n) = f n)
    (y : BalancedProduct K K.RightTranslation N) :
    balancedProductInducedMomentMap G hfK' (BalancedProduct.mapRight φ hφK y) =
      balancedProductInducedMomentMap G hfK y := by
  induction y using BalancedProduct.induction_on_toRightTranslation with
  | h g n =>
    rw [BalancedProduct.mapRight_mk, balancedProductInducedMomentMap_mk,
      balancedProductInducedMomentMap_mk, hfφ]

end Naturality

end TauCeti.CotangentBundle
