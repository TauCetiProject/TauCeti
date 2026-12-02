/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.BalancedProduct
public import TauCeti.Geometry.Lie.Subgroup.Quotient
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Quotient
public import TauCeti.Geometry.Manifold.GroupAction.ExtDeriv
public import TauCeti.Geometry.Manifold.GroupAction.Quotient.Form
public import TauCeti.Geometry.Manifold.Submersion.Split

/-!
# Orbit spaces of a closed subgroup over those of the ambient group

Let a finite-dimensional Lie group `G` act smoothly, freely and properly on a boundaryless
manifold `M`, and let `K` be a closed subgroup of `G`. Then `K` acts freely and properly too, and
the orbit spaces `M ⧸ K` and `M ⧸ G` are smooth manifolds
(`Subgroup.orbitRelQuotientChartedSpaceOfIsClosed`, `ProperSMul.orbitRelQuotientChartedSpace`).
This file relates them.

* **The projection.** The map `M ⧸ K → M ⧸ G`, `[x] ↦ [x]`, is the map of orbit spaces
  `MulActionHom.orbitRelQuotientMap` induced by the identity of `M`, equivariant along `K → G`. It
  is a submersion (`Subgroup.isSubmersion_orbitRelQuotientMap`), since composed with the
  submersion `ρ_K : M → M ⧸ K` it is the orbit projection of `G`. Its fibres are the images of the
  `G`-orbits, and its vertical tangent vectors at `ρ_K x` are the images under `dρ_K` of the orbit
  directions `ξ_M(x)` of `G`
  (`Subgroup.ker_mfderiv_orbitRelQuotientMap`).
* **Descending exterior derivatives.** A one-form `α` on `M` that is invariant under `K` and pairs
  every fundamental vector field of `G` with a constant, `α(ξ_M) = a(ξ)`, has `dα = ρ_K^* β` for a
  unique two-form `β` on `M ⧸ K`
  (`Subgroup.existsUnique_mpullback_orbitRelQuotientMk_eq_mextDerivₗ`). This is
  `ProperSMul.existsUnique_mpullback_quotientMk_eq_mextDerivₗ` for the action of `K`, whose
  fundamental vector fields are those of `G` along `𝔨 → 𝔤`. Only the `K`-invariance is used: `dα`
  vanishes on the orbit directions of `K`, while along the orbits of `G` it is
  `dα(ξ_M, η_M) = a ⁅ξ, η⁆`
  (`TauCeti.mextDerivₗ_apply_fundamentalVectorField_fundamentalVectorField`), so it need not
  descend to `M ⧸ G`. Accordingly, on the images `dρ_K(ξ_M)` of the fundamental vector fields,
  which span the tangent spaces of the fibres of `M ⧸ K → M ⧸ G`, the descended form is
  `β(dρ_K(ξ_M), dρ_K(η_M)) = a ⁅ξ, η⁆`
  (`Subgroup.eval₂_mfderiv_orbitRelQuotientMk_fundamentalVectorField`).

For the cotangent moment map of a free proper action on `M = Q` and the coadjoint stabilizer
`K = G_c` of a value `c`, the space `Q ⧸ G_c` is the orbit bundle of cotangent reduction, fibred
over `Q ⧸ G` by copies of the coadjoint orbit of `c`.

## Main results

* `Subgroup.principalBundle_orbitRelQuotient`: the homogeneous-space projection is a smooth
  principal bundle by `ProperSMul.principalBundle_orbitRelFiber` applied to right translation.
* `Subgroup.isSubmersion_orbitRelQuotientMap`, `Subgroup.ker_mfderiv_orbitRelQuotientMap`: the
  projection `M ⧸ K → M ⧸ G` is a submersion whose vertical vectors are the images of the orbit
  directions of `G`; `Subgroup.isSubmersion_orbitRelQuotientContinuousMap` is the same statement
  for its bundled continuous form `Subgroup.orbitRelQuotientContinuousMap`.
* `Subgroup.existsUnique_mpullback_orbitRelQuotientMk_eq_mextDerivₗ`: descent of `dα` to `M ⧸ K`.
* `Subgroup.eval₂_mfderiv_orbitRelQuotientMk_fundamentalVectorField`: along the fibres of
  `M ⧸ K → M ⧸ G`, the descended form is `a ⁅ξ, η⁆` on the images of `ξ_M` and `η_M`.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Graduate Texts in
  Mathematics 218, Springer, 2013, Theorem 21.10 (the quotient manifold theorem) and Theorem 4.29
  (smooth maps out of the target of a surjective submersion).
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

section PrincipalBundle

open Bundle

attribute [local instance] ContMDiffMul.boundarylessManifold

/-- For a closed subgroup `K` of a finite-dimensional real Lie group `G` with boundaryless model,
the orbit projection for `k • g = g k⁻¹` is a smooth principal `K`-bundle. Its total space is
diffeomorphic to `G` over the orbit quotient, with right action by multiplication.
The model of `K` is the one from the closed subgroup theorem. See Lee, Theorem 21.17. -/
theorem principalBundle_orbitRelQuotient (K : Subgroup G) (hK : IsClosed (K : Set G)) :
    haveI : T2Space G := I.t2Space_of_lieGroup ∞
    haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hK).chartedSpace
    ∃ (_ : ChartedSpace (K.QuotientModelSpace I) (MulAction.orbitRel.Quotient K K.RightTranslation))
      (_ : FiberBundle K (orbitRelFiber K K.RightTranslation)),
      IsManifold 𝓘(ℝ, K.QuotientModelSpace I) ∞ (MulAction.orbitRel.Quotient K K.RightTranslation) ∧
      PrincipalBundle K (orbitRelFiber K K.RightTranslation) ∧
      ContMDiffFiberBundle ∞ K (orbitRelFiber K K.RightTranslation)
        𝓘(ℝ, K.QuotientModelSpace I) 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule) ∧
      ∃ φ : ManifoldTotalSpace K (orbitRelFiber K K.RightTranslation) ≃ₘ^∞⟮
          𝓘(ℝ, K.QuotientModelSpace I).prod
            𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule), I⟯ G,
        (∀ x, Quotient.mk _ (K.toRightTranslation (φ x)) =
          ((ManifoldTotalSpace.homeomorph K (orbitRelFiber K K.RightTranslation)).symm x).proj) ∧
        ∀ (k : K) x, φ (MulOpposite.op k • x) = φ x * (k : G) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let _ : IsClosed (K : Set G) := hK
  let d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hK
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.finiteDimensional
  have := d.contMDiffSMul (I'' := I) (M := G)
  let IK := 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule)
  let _ := ProperSMul.orbitRelQuotientChartedSpace IK K I K.RightTranslation
  let _ := ProperSMul.orbitRelFiberBundle IK K I K.RightTranslation
  let e : K.RightTranslation ≃ₘ^∞⟮I, I⟯ G :=
    ⟨K.toRightTranslation.symm, RightTranslation.contMDiff_toRightTranslation_symm ∞,
      RightTranslation.contMDiff_toRightTranslation ∞⟩
  let ψ := ProperSMul.orbitRelFiberDiffeomorph IK K I K.RightTranslation
  refine ⟨_, _, inferInstance,
    ProperSMul.principalBundle_orbitRelFiber, ProperSMul.contMDiffFiberBundle_orbitRelFiber,
    ψ.trans e, ?_, ?_⟩
  · intro x
    have h : K.toRightTranslation ((ψ.trans e) x) = ψ x :=
      K.toRightTranslation.apply_symm_apply (ψ x)
    rw [h]
    exact ProperSMul.quotientMk_orbitRelFiberDiffeomorph (I := IK) (I' := I) x
  · intro k x
    have h : K.toRightTranslation.symm (ψ (MulOpposite.op k • x)) =
        K.toRightTranslation.symm (k⁻¹ • ψ x) :=
      congrArg K.toRightTranslation.symm
        (ProperSMul.orbitRelFiberDiffeomorph_op_smul (I := IK) (I' := I) k x)
    rw [RightTranslation.toRightTranslation_symm_smul, coe_inv, inv_inv] at h
    exact h

end PrincipalBundle

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M] [ProperSMul G M] [IsCancelSMul G M]
  {K : Subgroup G} [hK : IsClosed (K : Set G)]

/-! ### The projection `M ⧸ K → M ⧸ G` -/

/-- **The projection `M ⧸ K → M ⧸ G` is a submersion**: composed with the orbit projection of `K`
it is the orbit projection of `G`, which is a submersion. -/
theorem isSubmersion_orbitRelQuotientMap :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := ProperSMul.orbitRelQuotientChartedSpace I G I' M
    letI := orbitRelQuotientChartedSpaceOfIsClosed I I' M hK
    IsSubmersion
      𝓘(ℝ, ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule E')
      𝓘(ℝ, ProperSMul.QuotientModelSpace E E') ∞
      (MulActionHom.orbitRelQuotientMap (σ := K.subtype) (X := M) (Y := M)
        ⟨id, fun _ _ ↦ rfl⟩) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ := ProperSMul.orbitRelQuotientChartedSpace I G I' M
  let _ := orbitRelQuotientChartedSpaceOfIsClosed I I' M hK
  have := isManifold_orbitRelQuotientOfIsClosed (I := I) (I' := I') (M := M) hK
  have hρK := isSubmersion_orbitRelQuotientMkOfIsClosed (I := I) (I' := I') (M := M) hK
  -- Composed with the submersion `ρ_K`, the projection is the orbit projection of `G`.
  have hρ : IsSubmersion I' 𝓘(ℝ, ProperSMul.QuotientModelSpace E E') ∞
      (MulActionHom.orbitRelQuotientMap (σ := K.subtype) (X := M) (Y := M)
        ⟨id, fun _ _ ↦ rfl⟩ ∘ Quotient.mk _) := by
    rw [MulActionHom.orbitRelQuotientMap_comp_mk]
    exact ProperSMul.isSubmersion_quotientMk
  exact IsSubmersion.of_comp hρ hρK.contMDiff Quotient.mk_surjective
    ((hρK.contMDiff_comp_iff Quotient.mk_surjective le_rfl).1 hρ.contMDiff) (by simp)

/-- **The continuous projection `M ⧸ K → M ⧸ G` is a submersion**: as a function it is
`MulActionHom.orbitRelQuotientMap` (`Subgroup.coe_orbitRelQuotientContinuousMap`), which is a
submersion by `Subgroup.isSubmersion_orbitRelQuotientMap`. -/
theorem isSubmersion_orbitRelQuotientContinuousMap :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := ProperSMul.orbitRelQuotientChartedSpace I G I' M
    letI := orbitRelQuotientChartedSpaceOfIsClosed I I' M hK
    IsSubmersion
      𝓘(ℝ, ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule E')
      𝓘(ℝ, ProperSMul.QuotientModelSpace E E') ∞ (K.orbitRelQuotientContinuousMap M) := by
  rw [coe_orbitRelQuotientContinuousMap]
  exact isSubmersion_orbitRelQuotientMap

/-- **The vertical vectors of `M ⧸ K → M ⧸ G` are the images of the orbit directions.** At
`ρ_K x`, the kernel of the differential of the projection is the image under `dρ_K` of the orbit
tangent space `𝔤 · x` of `G`. -/
theorem ker_mfderiv_orbitRelQuotientMap (x : M) :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := ProperSMul.orbitRelQuotientChartedSpace I G I' M
    letI := orbitRelQuotientChartedSpaceOfIsClosed I I' M hK
    (mfderiv
        𝓘(ℝ, ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule E')
        𝓘(ℝ, ProperSMul.QuotientModelSpace E E')
        (MulActionHom.orbitRelQuotientMap (σ := K.subtype) (X := M) (Y := M)
          ⟨id, fun _ _ ↦ rfl⟩)
        (Quotient.mk _ x)).ker =
      ((InfinitesimalAction.fundamental I G I' M).orbitTangent x).map
        (mfderiv I' 𝓘(ℝ,
          ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule E')
          (Quotient.mk (MulAction.orbitRel K M)) x :
          TangentSpace I' x →ₗ[ℝ] TangentSpace 𝓘(ℝ,
            ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule E')
            (Quotient.mk _ x)) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ := ProperSMul.orbitRelQuotientChartedSpace I G I' M
  let _ := orbitRelQuotientChartedSpaceOfIsClosed I I' M hK
  have hρK := isSubmersion_orbitRelQuotientMkOfIsClosed (I := I) (I' := I') (M := M) hK
  have hσ := (isSubmersion_orbitRelQuotientMap (I := I) (I' := I') (M := M) (K := K)).contMDiff
  -- By the chain rule `dρ = dσ ∘ dρ_K`; the kernel of `dρ` is the orbit tangent space of `G`, and
  -- `dρ_K` is onto, so `ker dσ = dρ_K (dρ_K⁻¹ (ker dσ)) = dρ_K (ker dρ)`.
  have hcomp :
      mfderiv I' 𝓘(ℝ, ProperSMul.QuotientModelSpace E E') (Quotient.mk (MulAction.orbitRel G M)) x =
        (mfderiv 𝓘(ℝ, ProperSMul.QuotientModelSpace
            (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule E')
          𝓘(ℝ, ProperSMul.QuotientModelSpace E E')
          (MulActionHom.orbitRelQuotientMap (σ := K.subtype) (X := M) (Y := M)
            ⟨id, fun _ _ ↦ rfl⟩)
          (Quotient.mk _ x)).comp
          (mfderiv I' 𝓘(ℝ, ProperSMul.QuotientModelSpace
            (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule E')
            (Quotient.mk (MulAction.orbitRel K M)) x) := by
    have hmk : MulActionHom.orbitRelQuotientMap (σ := K.subtype) (X := M) (Y := M)
        ⟨id, fun _ _ ↦ rfl⟩ ∘ Quotient.mk _ = Quotient.mk (MulAction.orbitRel G M) :=
      MulActionHom.orbitRelQuotientMap_comp_mk _
    rw [← hmk]
    exact mfderiv_comp x (hσ.mdifferentiableAt (by simp))
      (hρK.contMDiff.mdifferentiableAt (by simp))
  rw [← ProperSMul.ker_mfderiv_quotientMk (I := I) (G := G) (I' := I') (M := M) x, hcomp,
    ContinuousLinearMap.toLinearMap_comp]
  exact (Submodule.map_comap_eq_of_surjective (hρK.surjective_mfderiv (by simp) x) _).symm.trans
    (congrArg _ (LinearMap.ker_comp _ _).symm)

/-! ### Descending exterior derivatives to `M ⧸ K` -/

/-- **Descent of the exterior derivative to the orbit space of a closed subgroup.** Let `α` be a
one-form on `M` invariant under the closed subgroup `K` and pairing every fundamental vector field
of `G` with a constant, `α(ξ_M) = a(ξ)`. Then `dα` is the pullback along the orbit projection
`ρ_K : M → M ⧸ K` of a unique two-form on `M ⧸ K`. This is
`ProperSMul.existsUnique_mpullback_quotientMk_eq_mextDerivₗ` for the action of `K`, whose
fundamental vector fields are those of `G` along `𝔨 → 𝔤`. -/
theorem existsUnique_mpullback_orbitRelQuotientMk_eq_mextDerivₗ {α : SmoothForm I' M ℝ 1}
    {a : Module.Dual ℝ (GroupLieAlgebra I G)}
    (hαinv : ∀ g ∈ K, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) α = α)
    (hα : ∀ x ξ, α.val x ![fundamentalVectorField I' ξ x] = a ξ) :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := orbitRelQuotientChartedSpaceOfIsClosed I I' M hK
    haveI := isManifold_orbitRelQuotientOfIsClosed (I := I) (I' := I') (M := M) hK
    ∃! β : SmoothForm 𝓘(ℝ,
        ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule E')
        (MulAction.orbitRel.Quotient K M) ℝ 2,
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel K M))
          (isSubmersion_orbitRelQuotientMkOfIsClosed (I := I) (I' := I') (M := M) hK).contMDiff
          β =
        mextDerivₗ I' 1 α := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ := orbitRelQuotientChartedSpaceOfIsClosed I I' M hK
  -- The charts of `M ⧸ K` are those of the orbit space of the Lie group `K`
  -- (`orbitRelQuotientChartedSpaceOfIsClosed_eq`). Generalize the manifold and smoothness proofs
  -- stated for these charts, so that they can be rewritten.
  generalize (isSubmersion_orbitRelQuotientMkOfIsClosed (I := I) (I' := I') (M := M) hK).contMDiff
    = hρ
  generalize isManifold_orbitRelQuotientOfIsClosed (I := I) (I' := I') (M := M) hK = hM
  revert hρ hM
  rw [orbitRelQuotientChartedSpaceOfIsClosed_eq hK]
  intro _ _
  let d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hK
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.contMDiffSMul (I'' := I') (M := M)
  -- The fundamental vector fields of `K` are those of `G`, along the differential of `K → G`, so
  -- `α` pairs them with the restriction of `a`.
  have hαK (y : M) (ζ : GroupLieAlgebra 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule)
      K) :
      α.val y ![fundamentalVectorField I' ζ y] = a.comp (K.subtype.groupLieAlgebraMap
        𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule) I).toLinearMap ζ := by
    rw [← MonoidHom.fundamentalVectorField_groupLieAlgebraMap (I := I) K.subtype
      (d.contMDiff_subtypeVal.mdifferentiableAt (by simp)) (fun k x ↦ Subgroup.smul_def k x) ζ, hα]
    simp
  exact ProperSMul.existsUnique_mpullback_quotientMk_eq_mextDerivₗ
    (I := 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule)) (G := K)
    (fun g ↦ hαinv g g.property) hαK

/-- **The descended exterior derivative along the fibres of `M ⧸ K → M ⧸ G`.** Let `α` pair every
fundamental vector field of `G` with a constant, `α(ζ_M) = a(ζ)`, and let `β` be a two-form on
`M ⧸ K` with `ρ_K^* β = dα`. At `ρ_K x`, on the images of the fundamental vector fields, which span
the tangent spaces of the fibres of `M ⧸ K → M ⧸ G`,
`β(dρ_K(ξ_M), dρ_K(η_M)) = a ⁅ξ, η⁆`. -/
theorem eval₂_mfderiv_orbitRelQuotientMk_fundamentalVectorField {α : SmoothForm I' M ℝ 1}
    {a : Module.Dual ℝ (GroupLieAlgebra I G)}
    (hα : ∀ x ξ, α.val x ![fundamentalVectorField I' ξ x] = a ξ) :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := orbitRelQuotientChartedSpaceOfIsClosed I I' M hK
    haveI := isManifold_orbitRelQuotientOfIsClosed (I := I) (I' := I') (M := M) hK
    ∀ {β : SmoothForm 𝓘(ℝ,
        ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule E')
        (MulAction.orbitRel.Quotient K M) ℝ 2},
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel K M))
          (isSubmersion_orbitRelQuotientMkOfIsClosed (I := I) (I' := I') (M := M) hK).contMDiff
          β =
        mextDerivₗ I' 1 α →
      ∀ (x : M) (ξ η : GroupLieAlgebra I G),
        β.eval₂ (Quotient.mk _ x)
            (mfderiv I' 𝓘(ℝ, ProperSMul.QuotientModelSpace
              (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule E') (Quotient.mk _) x
              (fundamentalVectorField I' ξ x))
            (mfderiv I' 𝓘(ℝ, ProperSMul.QuotientModelSpace
              (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule E') (Quotient.mk _) x
              (fundamentalVectorField I' η x)) =
          a ⁅ξ, η⁆ := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ := orbitRelQuotientChartedSpaceOfIsClosed I I' M hK
  have := isManifold_orbitRelQuotientOfIsClosed (I := I) (I' := I') (M := M) hK
  intro β hβ x ξ η
  rw [← SmoothForm.eval₂_mpullback _
    (isSubmersion_orbitRelQuotientMkOfIsClosed (I := I) (I' := I') (M := M) hK).contMDiff, hβ,
    SmoothBundleForm.eval₂_apply]
  exact mextDerivₗ_apply_fundamentalVectorField_fundamentalVectorField hα ξ η x

end Subgroup
