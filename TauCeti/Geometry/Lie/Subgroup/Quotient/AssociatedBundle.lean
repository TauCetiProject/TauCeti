/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.DiagonalOrbits
public import TauCeti.Geometry.Lie.Subgroup.Quotient.OrbitProjection
public import TauCeti.Geometry.Manifold.GroupAction.BalancedProduct

/-!
# The associated bundle `M ×_G (G ⧸ K)` is the orbit space `M ⧸ K`

Let a finite-dimensional Lie group `G` act smoothly, freely and properly on a boundaryless
manifold `M`, so that `M → M ⧸ G` is a principal `G`-bundle, and let `K` be a closed subgroup of
`G`. The homogeneous space `G ⧸ K` is a smooth `G`-manifold
(`Subgroup.quotientChartedSpaceOfIsClosed`), and the bundle over `M ⧸ G` associated to it is the
balanced product

`M ×_G (G ⧸ K) = (M × G ⧸ K) ⧸ G`

for the diagonal action `k • (x, g K) = (k • x, k g K)` (`TauCeti.BalancedProduct G M (G ⧸ K)`).
By the quotient manifold theorem it is a smooth manifold of dimension `dim M - dim K`
(`Subgroup.balancedProductQuotientChartedSpace`), and its projection `[x, g K] ↦ [x]` to `M ⧸ G`
has fibres the copies of `G ⧸ K`.

This file identifies it with the orbit space `M ⧸ K` of the restricted action
(`Subgroup.orbitRelQuotientChartedSpaceOfIsClosed`): the map

`[x, g K] ↦ [g⁻¹ • x]`, with inverse `[x] ↦ [x, K]`,

is a diffeomorphism `M ×_G (G ⧸ K) ≃ M ⧸ K` (`Subgroup.balancedProductQuotientDiffeomorph`). As a
bijection it is `TauCeti.MulAction.orbitRelQuotientEquivProdQuotient`, read backwards. It
intertwines the projection of the associated bundle with the projection `M ⧸ K → M ⧸ G`,
`[x] ↦ [x]` (`Subgroup.orbitRelQuotientMap_balancedProductQuotientDiffeomorph`), so the
projection of the associated bundle is a smooth submersion
(`Subgroup.isSubmersion_proj_balancedProductQuotient`).

For the cotangent-lifted action of `G` on `T*M` and a value `c` of its moment map, with `K` the
coadjoint stabilizer `G_c`, the homogeneous space `G ⧸ G_c` is the coadjoint orbit `O_c` of `c`.
So `M ×_G O_c` is the associated coadjoint-orbit bundle of cotangent bundle reduction at `c`, and
this file identifies it with `M ⧸ G_c`, the orbit bundle over which the reduced space is the
pullback of `T*(M ⧸ G)`
(`TauCeti.CotangentBundle.fibrationReducedSpaceDiffeomorph`).

## Main definitions

* `Subgroup.balancedProductQuotientChartedSpace`: the charts of the quotient manifold theorem on
  `M ×_G (G ⧸ K)`.
* `Subgroup.balancedProductQuotientDiffeomorph`: the diffeomorphism `M ×_G (G ⧸ K) ≃ M ⧸ K`,
  `[x, g K] ↦ [g⁻¹ • x]`.

## Main results

* `Subgroup.isManifold_balancedProductQuotient`,
  `Subgroup.isSubmersion_quotientMk_balancedProductQuotient`: `M ×_G (G ⧸ K)` is a smooth
  manifold and the projection from `M × G ⧸ K` is a smooth submersion.
* `Subgroup.balancedProductQuotientDiffeomorph_mk`,
  `Subgroup.balancedProductQuotientDiffeomorph_symm_mk`: the formulas for the diffeomorphism and
  its inverse.
* `Subgroup.orbitRelQuotientMap_balancedProductQuotientDiffeomorph`,
  `Subgroup.orbitRelQuotientContinuousMap_balancedProductQuotientDiffeomorph`: the diffeomorphism
  lies over `M ⧸ G`.
* `Subgroup.isSubmersion_proj_balancedProductQuotient`,
  `Subgroup.isSubmersion_projContinuousMap_balancedProductQuotient`: the projection
  `M ×_G (G ⧸ K) → M ⧸ G` is a smooth submersion.
* `Subgroup.contMDiff_balancedProductMk_one`: the map `x ↦ [x, K]` from `M` to `M ×_G (G ⧸ K)` is
  smooth.
* `Subgroup.existsUnique_mpullback_balancedProductMk_eq_mextDerivₗ`: descent of `dα` to
  `M ×_G (G ⧸ K)` along `x ↦ [x, K]`, for a `K`-invariant one-form `α` pairing the fundamental
  vector fields with a constant.

## References

* J. E. Marsden, G. Misiołek, J.-P. Ortega, M. Perlmutter and T. S. Ratiu, *Hamiltonian Reduction
  by Stages*, Lecture Notes in Mathematics 1913, Springer, 2007, §2.3 (the associated
  coadjoint-orbit bundle of cotangent bundle reduction).
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer, 2013, Theorems 21.10 and 21.17
  (the quotient manifold theorem and homogeneous spaces).
-/

public section

noncomputable section

open Function Manifold TauCeti
open scoped ContDiff Manifold

namespace Subgroup

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M] [ProperSMul G M] [IsCancelSMul G M]
  {K : Subgroup G} [hK : IsClosed (K : Set G)]

/-- The homogeneous space `G ⧸ K` is a Hausdorff smooth manifold on which `G` acts smoothly, the
hypotheses on the fibre of the quotient manifold theorem for the balanced product. -/
private theorem fiber_hypotheses :
    letI := quotientChartedSpaceOfIsClosed I hK
    IsManifold 𝓘(ℝ, QuotientModelSpace I K) ∞ (G ⧸ K) ∧
      ContMDiffSMul I 𝓘(ℝ, QuotientModelSpace I K) ∞ G (G ⧸ K) ∧ T2Space (G ⧸ K) := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  exact ⟨isManifold_quotientOfIsClosed hK, contMDiffSMul_quotientOfIsClosed hK, inferInstance⟩

variable (I I' M K) in
/-- **The charts of the associated bundle** `M ×_G (G ⧸ K)`: the charts
`TauCeti.BalancedProduct.chartedSpace` of the quotient manifold theorem for the diagonal action of
`G` on `M × G ⧸ K`, with the homogeneous charts `Subgroup.quotientChartedSpaceOfIsClosed` on
`G ⧸ K`. They are modelled on a space of dimension `dim M - dim K`. -/
@[instance_reducible]
def balancedProductQuotientChartedSpace :
    ChartedSpace (ProperSMul.QuotientModelSpace E (E' × QuotientModelSpace I K))
      (BalancedProduct G M (G ⧸ K)) :=
  letI := quotientChartedSpaceOfIsClosed I hK
  haveI := (fiber_hypotheses (I := I) (K := K)).1
  haveI := (fiber_hypotheses (I := I) (K := K)).2.1
  haveI := (fiber_hypotheses (I := I) (K := K)).2.2
  BalancedProduct.chartedSpace I G I' M 𝓘(ℝ, QuotientModelSpace I K) (G ⧸ K)

/-- **The associated bundle `M ×_G (G ⧸ K)` is a smooth manifold**, for the charts
`Subgroup.balancedProductQuotientChartedSpace`. -/
theorem isManifold_balancedProductQuotient :
    letI := balancedProductQuotientChartedSpace I I' M K
    IsManifold 𝓘(ℝ, ProperSMul.QuotientModelSpace E (E' × QuotientModelSpace I K)) ∞
      (BalancedProduct G M (G ⧸ K)) := by
  let _ := quotientChartedSpaceOfIsClosed I hK
  obtain ⟨_, _, _⟩ := fiber_hypotheses (I := I) (K := K)
  exact BalancedProduct.isManifold (IK := I) (IP := I') (IZ := 𝓘(ℝ, QuotientModelSpace I K))

/-- The projection `M × G ⧸ K → M ×_G (G ⧸ K)` is a smooth submersion, so a map out of the
associated bundle is smooth exactly when its composite with the projection is. -/
theorem isSubmersion_quotientMk_balancedProductQuotient :
    letI := quotientChartedSpaceOfIsClosed I hK
    letI := balancedProductQuotientChartedSpace I I' M K
    IsSubmersion (I'.prod 𝓘(ℝ, QuotientModelSpace I K))
      𝓘(ℝ, ProperSMul.QuotientModelSpace E (E' × QuotientModelSpace I K)) ∞
      (Quotient.mk (MulAction.orbitRel G (M × G ⧸ K))) := by
  let _ := quotientChartedSpaceOfIsClosed I hK
  obtain ⟨_, _, _⟩ := fiber_hypotheses (I := I) (K := K)
  exact BalancedProduct.isSubmersion_quotientMk (IK := I) (IP := I')
    (IZ := 𝓘(ℝ, QuotientModelSpace I K))

/-- The map `x ↦ [x, K]` from `M` to the associated bundle `M ×_G (G ⧸ K)` is smooth. -/
theorem contMDiff_balancedProductMk_one :
    letI := balancedProductQuotientChartedSpace I I' M K
    ContMDiff I' 𝓘(ℝ, ProperSMul.QuotientModelSpace E (E' × QuotientModelSpace I K)) ∞
      (fun x : M ↦ BalancedProduct.mk G x ((1 : G) : G ⧸ K)) := by
  let _ := quotientChartedSpaceOfIsClosed I hK
  let _ := balancedProductQuotientChartedSpace I I' M K
  exact (isSubmersion_quotientMk_balancedProductQuotient (I := I) (I' := I') (M := M)
    (K := K)).contMDiff.comp (contMDiff_id.prodMk (contMDiff_const (c := ((1 : G) : G ⧸ K))))

/-- The map `(x, g) ↦ [g⁻¹ • x]` from `M × G` to `M ⧸ K` is smooth. -/
private theorem contMDiff_orbitRelQuotientMk_inv_smul :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := orbitRelQuotientChartedSpaceOfIsClosed I I' M hK
    ContMDiff (I'.prod I)
      𝓘(ℝ, ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule E')
      ∞ (fun p : M × G ↦ Quotient.mk (MulAction.orbitRel K M) (p.2⁻¹ • p.1)) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ := orbitRelQuotientChartedSpaceOfIsClosed I I' M hK
  exact (isSubmersion_orbitRelQuotientMkOfIsClosed (I := I) (I' := I') (M := M) hK).contMDiff.comp
    ((contMDiff_inv I ∞).comp contMDiff_snd |>.smul contMDiff_fst)

variable (I I' M K) in
/-- **The associated bundle `M ×_G (G ⧸ K)` is the orbit space `M ⧸ K`.** For a free proper smooth
action of a Lie group `G` on `M` and a closed subgroup `K`, the map `[x, g K] ↦ [g⁻¹ • x]` is a
diffeomorphism from the balanced product `M ×_G (G ⧸ K)` onto `M ⧸ K`, with inverse
`[x] ↦ [x, K]` (`Subgroup.balancedProductQuotientDiffeomorph_mk`,
`Subgroup.balancedProductQuotientDiffeomorph_symm_mk`), for the charts of the quotient manifold
theorem on both sides. -/
def balancedProductQuotientDiffeomorph :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := balancedProductQuotientChartedSpace I I' M K
    letI := orbitRelQuotientChartedSpaceOfIsClosed I I' M hK
    BalancedProduct G M (G ⧸ K) ≃ₘ⟮
      𝓘(ℝ, ProperSMul.QuotientModelSpace E (E' × QuotientModelSpace I K)),
      𝓘(ℝ, ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule E')⟯
      MulAction.orbitRel.Quotient K M :=
  letI : T2Space G := I.t2Space_of_lieGroup ∞
  letI := quotientChartedSpaceOfIsClosed I hK
  letI := balancedProductQuotientChartedSpace I I' M K
  letI := orbitRelQuotientChartedSpaceOfIsClosed I I' M hK
  have hπ := isSubmersion_quotientMk_balancedProductQuotient (I := I) (I' := I') (M := M) (K := K)
  have hρ := isSubmersion_orbitRelQuotientMkOfIsClosed (I := I) (I' := I') (M := M) hK
  haveI := (fiber_hypotheses (I := I) (K := K)).1
  { toEquiv := (MulAction.orbitRelQuotientEquivProdQuotient M K).symm
    -- On representatives `(x, g)` of `M × G`, the map is `(x, g) ↦ [g⁻¹ • x]`.
    contMDiff_toFun := (hπ.contMDiff_comp_iff Quotient.mk_surjective le_rfl).1 <|
      ((IsSubmersion.id.prodMap (isSubmersion_quotientMk (I := I) hK)).contMDiff_comp_iff
        (surjective_id.prodMap QuotientGroup.mk_surjective) le_rfl).1 <|
      (contMDiff_orbitRelQuotientMk_inv_smul (I := I) (I' := I') (M := M) (K := K)).congr
        fun p ↦ MulAction.orbitRelQuotientEquivProdQuotient_symm_mk K p.1 p.2
    -- On representatives `x` of `M`, the inverse is `x ↦ [x, K]`.
    contMDiff_invFun := (hρ.contMDiff_comp_iff Quotient.mk_surjective le_rfl).1 <|
      (contMDiff_balancedProductMk_one (I := I) (I' := I') (M := M) (K := K)).congr
        fun x ↦ by
          rw [Function.comp_apply, Equiv.symm_symm,
            MulAction.orbitRelQuotientEquivProdQuotient_mk] }

/-- The diffeomorphism `M ×_G (G ⧸ K) ≃ M ⧸ K` is the bijection
`TauCeti.MulAction.orbitRelQuotientEquivProdQuotient`, read backwards. -/
theorem balancedProductQuotientDiffeomorph_toEquiv :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := balancedProductQuotientChartedSpace I I' M K
    letI := orbitRelQuotientChartedSpaceOfIsClosed I I' M hK
    (balancedProductQuotientDiffeomorph I I' M K).toEquiv =
      (MulAction.orbitRelQuotientEquivProdQuotient M K).symm :=
  (rfl)

/-- **The diffeomorphism `M ×_G (G ⧸ K) ≃ M ⧸ K` on a representative**: `[x, g K] ↦ [g⁻¹ • x]`. -/
@[simp]
theorem balancedProductQuotientDiffeomorph_mk (x : M) (g : G) :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := balancedProductQuotientChartedSpace I I' M K
    letI := orbitRelQuotientChartedSpaceOfIsClosed I I' M hK
    balancedProductQuotientDiffeomorph I I' M K (BalancedProduct.mk G x (g : G ⧸ K)) =
      Quotient.mk (MulAction.orbitRel K M) (g⁻¹ • x) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ := balancedProductQuotientChartedSpace I I' M K
  let _ := orbitRelQuotientChartedSpaceOfIsClosed I I' M hK
  rw [← Diffeomorph.coe_toEquiv, balancedProductQuotientDiffeomorph_toEquiv]
  exact MulAction.orbitRelQuotientEquivProdQuotient_symm_mk K x g

/-- **The inverse diffeomorphism `M ⧸ K ≃ M ×_G (G ⧸ K)`**: `[x] ↦ [x, K]`. -/
@[simp]
theorem balancedProductQuotientDiffeomorph_symm_mk (x : M) :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := balancedProductQuotientChartedSpace I I' M K
    letI := orbitRelQuotientChartedSpaceOfIsClosed I I' M hK
    (balancedProductQuotientDiffeomorph I I' M K).symm (Quotient.mk (MulAction.orbitRel K M) x) =
      BalancedProduct.mk G x ((1 : G) : G ⧸ K) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ := balancedProductQuotientChartedSpace I I' M K
  let _ := orbitRelQuotientChartedSpaceOfIsClosed I I' M hK
  rw [← Diffeomorph.toEquiv_coe_symm, balancedProductQuotientDiffeomorph_toEquiv, Equiv.symm_symm]
  exact MulAction.orbitRelQuotientEquivProdQuotient_mk K x

/-- **The diffeomorphism lies over `M ⧸ G`.** Followed by the projection `M ⧸ K → M ⧸ G`,
`[x] ↦ [x]`, the diffeomorphism `M ×_G (G ⧸ K) ≃ M ⧸ K` is the projection `[x, g K] ↦ [x]` of the
associated bundle. -/
theorem orbitRelQuotientMap_balancedProductQuotientDiffeomorph (z : BalancedProduct G M (G ⧸ K)) :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := balancedProductQuotientChartedSpace I I' M K
    letI := orbitRelQuotientChartedSpaceOfIsClosed I I' M hK
    MulActionHom.orbitRelQuotientMap (σ := K.subtype) (X := M) (Y := M) ⟨id, fun _ _ ↦ rfl⟩
        (balancedProductQuotientDiffeomorph I I' M K z) =
      BalancedProduct.proj (G ⧸ K) (q := Quotient.mk (MulAction.orbitRel G M))
        (fun g _ ↦ Quotient.sound ⟨g, rfl⟩) z := by
  induction z using BalancedProduct.ind with | h x o => ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective o
  rw [balancedProductQuotientDiffeomorph_mk, BalancedProduct.proj_mk,
    MulActionHom.orbitRelQuotientMap_mk]
  exact Quotient.sound ⟨g⁻¹, rfl⟩

/-- **The projection of the associated bundle is a smooth submersion.** The projection
`[x, g K] ↦ [x]` from `M ×_G (G ⧸ K)` to `M ⧸ G` is the projection `M ⧸ K → M ⧸ G` composed with
the diffeomorphism `M ×_G (G ⧸ K) ≃ M ⧸ K`. -/
theorem isSubmersion_proj_balancedProductQuotient :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := balancedProductQuotientChartedSpace I I' M K
    letI := ProperSMul.orbitRelQuotientChartedSpace I G I' M
    IsSubmersion 𝓘(ℝ, ProperSMul.QuotientModelSpace E (E' × QuotientModelSpace I K))
      𝓘(ℝ, ProperSMul.QuotientModelSpace E E') ∞
      (BalancedProduct.proj (G ⧸ K) (q := Quotient.mk (MulAction.orbitRel G M))
        (fun g _ ↦ Quotient.sound ⟨g, rfl⟩)) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ := balancedProductQuotientChartedSpace I I' M K
  let _ := ProperSMul.orbitRelQuotientChartedSpace I G I' M
  let _ := orbitRelQuotientChartedSpaceOfIsClosed I I' M hK
  have := isManifold_balancedProductQuotient (I := I) (I' := I') (M := M) (K := K)
  have hproj : BalancedProduct.proj (G ⧸ K) (q := Quotient.mk (MulAction.orbitRel G M))
      (fun g _ ↦ Quotient.sound ⟨g, rfl⟩) =
      MulActionHom.orbitRelQuotientMap (σ := K.subtype) (X := M) (Y := M) ⟨id, fun _ _ ↦ rfl⟩ ∘
        balancedProductQuotientDiffeomorph I I' M K :=
    funext fun z ↦ (orbitRelQuotientMap_balancedProductQuotientDiffeomorph z).symm
  rw [hproj]
  exact (isSubmersion_orbitRelQuotientMap (I := I) (I' := I') (M := M) (K := K)).comp_diffeomorph
    (balancedProductQuotientDiffeomorph I I' M K) (by simp)

/-- **Descent of the exterior derivative to the associated bundle.** Let `α` be a one-form on `M`
invariant under the closed subgroup `K` and pairing every fundamental vector field of `G` with a
constant, `α(ξ_M) = a(ξ)`. Then `dα` is the pullback along `x ↦ [x, K]` of a unique two-form on
`M ×_G (G ⧸ K)`: the pullback along `M ×_G (G ⧸ K) ≃ M ⧸ K` of the two-form on `M ⧸ K` that
`Subgroup.existsUnique_mpullback_orbitRelQuotientMk_eq_mextDerivₗ` descends from `dα`. -/
theorem existsUnique_mpullback_balancedProductMk_eq_mextDerivₗ
    {α : SmoothForm I' M ℝ 1} {a : Module.Dual ℝ (GroupLieAlgebra I G)}
    (hαinv : ∀ g ∈ K, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) α = α)
    (hα : ∀ x ξ, α.val x ![fundamentalVectorField I' ξ x] = a ξ) :
    letI := balancedProductQuotientChartedSpace I I' M K
    haveI := isManifold_balancedProductQuotient (I := I) (I' := I') (M := M) (K := K)
    ∃! β : SmoothForm 𝓘(ℝ, ProperSMul.QuotientModelSpace E (E' × QuotientModelSpace I K))
        (BalancedProduct G M (G ⧸ K)) ℝ 2,
      SmoothForm.mpullback (fun x : M ↦ BalancedProduct.mk G x ((1 : G) : G ⧸ K))
          (contMDiff_balancedProductMk_one (I := I) (I' := I') (M := M) (K := K)) β =
        mextDerivₗ I' 1 α := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ := balancedProductQuotientChartedSpace I I' M K
  have := isManifold_balancedProductQuotient (I := I) (I' := I') (M := M) (K := K)
  let _ := orbitRelQuotientChartedSpaceOfIsClosed I I' M hK
  have := isManifold_orbitRelQuotientOfIsClosed (I := I) (I' := I') (M := M) hK
  have hρ := (isSubmersion_orbitRelQuotientMkOfIsClosed (I := I) (I' := I') (M := M) hK).contMDiff
  have hmk := contMDiff_balancedProductMk_one (I := I) (I' := I') (M := M) (K := K)
  obtain ⟨β₀, hβ₀, huniq⟩ := existsUnique_mpullback_orbitRelQuotientMk_eq_mextDerivₗ hαinv hα
  -- Transport `β₀` along `Ψ : M ×_G (G ⧸ K) ≃ M ⧸ K`, which carries `[x, K]` to `[x]`.
  let Ψ := balancedProductQuotientDiffeomorph I I' M K
  have hΨ : ⇑Ψ ∘ (fun x : M ↦ BalancedProduct.mk G x ((1 : G) : G ⧸ K)) =
      Quotient.mk (MulAction.orbitRel K M) :=
    funext fun x ↦ by rw [comp_apply, balancedProductQuotientDiffeomorph_mk, inv_one, one_smul]
  have hΨ' : ⇑Ψ.symm ∘ Quotient.mk (MulAction.orbitRel K M) =
      fun x : M ↦ BalancedProduct.mk G x ((1 : G) : G ⧸ K) :=
    funext fun x ↦ balancedProductQuotientDiffeomorph_symm_mk x
  refine ⟨SmoothForm.mpullback Ψ Ψ.contMDiff β₀, ?_, fun β hβ ↦ ?_⟩
  · beta_reduce
    rw [SmoothForm.mpullback_mpullback, SmoothForm.mpullback_congr _ hρ hΨ, hβ₀]
  · rw [← huniq (SmoothForm.mpullback Ψ.symm Ψ.symm.contMDiff β) (by
      beta_reduce
      rw [SmoothForm.mpullback_mpullback, SmoothForm.mpullback_congr _ hmk hΨ', hβ]),
      SmoothForm.mpullback_mpullback_symm]

/-- **The diffeomorphism lies over `M ⧸ G`**, stated for the bundled projections
`Subgroup.orbitRelQuotientContinuousMap` and `TauCeti.BalancedProduct.projContinuousMap`: followed
by the projection `M ⧸ K → M ⧸ G`, the diffeomorphism `M ×_G (G ⧸ K) ≃ M ⧸ K` is the projection of
the associated bundle. -/
theorem orbitRelQuotientContinuousMap_balancedProductQuotientDiffeomorph
    (z : BalancedProduct G M (G ⧸ K)) :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := balancedProductQuotientChartedSpace I I' M K
    letI := orbitRelQuotientChartedSpaceOfIsClosed I I' M hK
    K.orbitRelQuotientContinuousMap M (balancedProductQuotientDiffeomorph I I' M K z) =
      BalancedProduct.projContinuousMap (G ⧸ K) (q := Quotient.mk (MulAction.orbitRel G M))
        (fun g _ ↦ Quotient.sound ⟨g, rfl⟩) continuous_quotient_mk' z := by
  rw [coe_orbitRelQuotientContinuousMap, BalancedProduct.coe_projContinuousMap]
  exact orbitRelQuotientMap_balancedProductQuotientDiffeomorph z

/-- **The projection of the associated bundle is a smooth submersion**, stated for its bundled
form `TauCeti.BalancedProduct.projContinuousMap`, the base map along which bundles over `M ⧸ G`
pull back to `M ×_G (G ⧸ K)`. -/
theorem isSubmersion_projContinuousMap_balancedProductQuotient :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := balancedProductQuotientChartedSpace I I' M K
    letI := ProperSMul.orbitRelQuotientChartedSpace I G I' M
    IsSubmersion 𝓘(ℝ, ProperSMul.QuotientModelSpace E (E' × QuotientModelSpace I K))
      𝓘(ℝ, ProperSMul.QuotientModelSpace E E') ∞
      (BalancedProduct.projContinuousMap (G ⧸ K) (q := Quotient.mk (MulAction.orbitRel G M))
        (fun g _ ↦ Quotient.sound ⟨g, rfl⟩) continuous_quotient_mk') := by
  rw [BalancedProduct.coe_projContinuousMap]
  exact isSubmersion_proj_balancedProductQuotient

end Subgroup
