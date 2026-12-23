/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.NormalQuotient
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Stages.ReducedSpace
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Cotangent.ReducedSpace
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Cotangent.LieGroup
import TauCeti.Geometry.Lie.Submersion

/-!
# Cotangent reduction of a Lie group in stages

Let `N` be a closed normal subgroup of a Lie group `G`. Both act on the cotangent bundle `T*G` by
the cotangent lift of left multiplication, with the moment map `⟨μ(g, p), ξ⟩ = p(ξ_G(g))`
(`TauCeti.CotangentBundle.momentMap`). Reduction in stages at zero
(`NormalSecondStageData.exists_diffeomorph_quotientMk_eq_and_mpullback_eq_subtypeLevel`, in the
namespace `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`) first reduces `T*G` by `N`, with the
restricted moment map `μ_N = μ ∘ dι`, and then reduces the first stage `μ_N⁻¹(0) / N` by the
residual group `G ⧸ N`. This file computes both stages:

`T*G ⟶ T*(G ⧸ N) ⟶ point`.

* **The first stage is a cotangent bundle.** Let `N` be the kernel of a surjective smooth
  homomorphism `φ : G → G'` with surjective Lie map, such as the projection `G → G ⧸ N` or the
  determinant `U(n) → U(1)`. A covector `p` at `g` lies in `μ_N⁻¹(0)` exactly when it vanishes on
  the `N`-orbit directions `𝔫 · g`, which are the kernel of `dφ_g`
  (`Subgroup.ker_mfderiv_eq_orbitTangent_of_ker_eq`), that is when `p = p' ∘ dφ_g` for a unique
  covector `p'` at `φ g`. The reduction map `p ↦ p'` descends along the `N`-orbits to a
  symplectomorphism from the first stage onto `T*G'`, compatible with the Liouville forms
  (`TauCeti.CotangentBundle.exists_diffeomorph_comp_quotientMk_subtypeLevel_eq_reductionMap`), by
  cotangent reduction at zero along a submersion
  (`TauCeti.CotangentBundle.exists_diffeomorph_comp_eq_reductionMap_comp`).
* **The second stage is a point.** For every closed normal subgroup `N`, the reduction of the first
  stage by `G ⧸ N` at zero is a single point
  (`subsingleton_and_nonempty_orbitRel_quotient_levelSubMulAction_quotient`, in the namespace
  `TauCeti.CotangentBundle`). Its points are the classes of covectors of `μ⁻¹(0)`, and two
  covectors of `μ⁻¹(0)` are related by a left translation, as in the direct reduction `T*G //₀ G`,
  which is a point too
  (`TauCeti.CotangentBundle.subsingleton_orbitRel_quotient_levelSubMulAction_iff`).

## Main results

* `TauCeti.CotangentBundle.exists_diffeomorph_comp_quotientMk_subtypeLevel_eq_reductionMap`: the
  first stage of the reduction of `T*G` by `ker φ` is symplectomorphic to `T*G'`.
* `subsingleton_and_nonempty_orbitRel_quotient_levelSubMulAction_quotient`, in the namespace
  `TauCeti.CotangentBundle`: the second stage is a point.

## References

* J. Marsden, G. Misiołek, J.-P. Ortega, M. Perlmutter, T. Ratiu, *Hamiltonian Reduction by
  Stages*, Lecture Notes in Mathematics 1913, Springer, 2007, Chapter 2 (cotangent bundle reduction
  at zero) and Chapter 5 (reduction by stages for a normal subgroup).
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Lecture 24 (reduction in stages).
-/

public section

noncomputable section

open Function Manifold Module
open scoped ContDiff Manifold

namespace TauCeti.CotangentBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G'] [LieGroup I' ∞ G']
  {N : Subgroup G} [N.Normal] {n₁ : ℕ}

/-- The dimension count of the first stage: if `dim G' + dim N = dim G` and the level in `T*G` has
dimension `n₁ = dim T*G - dim N`, then the first stage has the dimension `2 dim G'` of `T*G'`. -/
private theorem finrank_quotientModelSpace_eq_finrank_prod {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (h : finrank ℝ E' + finrank ℝ F = finrank ℝ E)
    (hn₁ : finrank ℝ (E × (E →L[ℝ] ℝ)) - finrank ℝ F = n₁) :
    finrank ℝ (ProperSMul.QuotientModelSpace F (Fin n₁ → ℝ)) =
      finrank ℝ (E' × (E' →L[ℝ] ℝ)) := by
  rw [ProperSMul.finrank_quotientModelSpace, Module.finrank_fin_fun, ← hn₁, Module.finrank_prod,
    Module.finrank_prod, ContinuousLinearMap.dual_finrank_eq, ContinuousLinearMap.dual_finrank_eq]
  omega

/-- **Cotangent reduction by the kernel of a homomorphism.** Let `φ : G → G'` be a surjective
smooth homomorphism of Lie groups with surjective Lie map, and let `N` be its kernel, a closed
normal subgroup acting on `T*G` by the cotangent lift of left multiplication, with the restricted
moment map `μ_N = μ ∘ dι`. Then the first stage `μ_N⁻¹(0) / N` of reduction in stages, carrying
any nondegenerate form `η₁` with `π₁^* η₁ = i₁^* ω`, such as its reduced symplectic form, is
symplectomorphic to `T*G'`. The diffeomorphism `Φ` sends the orbit of a covector `p ∈ μ_N⁻¹(0)`
at `g` to the unique covector `p'` at `φ g` with `p = p' ∘ dφ_g`
(`TauCeti.CotangentBundle.reductionMap`). It pulls the canonical symplectic form of `T*G'` back to
`η₁`, and the Liouville form of `T*G'` back to a form whose pullback to `μ_N⁻¹(0)` is the
restriction of the Liouville form of `T*G`.

The atlas of the first stage is built inside the statement from the moment map property
`TauCeti.CotangentBundle.isEquivariantMomentMap_momentMap` and from the freeness of the cotangent
lift of left multiplication (`TauCeti.CotangentBundle.instIsCancelSMul`), so neither is a
hypothesis. -/
theorem exists_diffeomorph_comp_quotientMk_subtypeLevel_eq_reductionMap
    (hN : IsClosed (N : Set G)) (φ : ContMDiffMonoidMorphism I I' ∞ G G')
    (hφ : φ.toMonoidHom.ker = N) (hsurj : Surjective φ) (hlie : Surjective (lieMap φ)) :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    haveI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    haveI := properSMul (IG := I) (G := G) (I := I) (M := G)
    letI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).chartedSpace
    haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).lieGroup
    haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).contMDiffSMul
      (I'' := I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (M := CotangentBundle I G)
    haveI hμ : (symplecticForm I G).IsEquivariantMomentMap (momentMap I G) :=
      isEquivariantMomentMap_momentMap
    haveI hfree₁ : ∀ x : CotangentBundle I G, (momentMap I G x).comp (N.subtype.groupLieAlgebraMap
        𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I) N).toSubmodule) I).toLinearMap = 0 →
          MulAction.stabilizer N x = ⊥ :=
      fun x _ ↦ IsCancelSMul.stabilizer_eq_bot x
    ∀ (hn₁ : finrank ℝ (E × (E →L[ℝ] ℝ)) - finrank ℝ (GroupLieAlgebra
        𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I) N).toSubmodule) N) = n₁),
      haveI : T2Space (CotangentBundle I G) := t2Space_of_properSMul_of_t1Group (G := G)
      haveI hreg₁ := (hμ.comp_subtype_ofIsClosed
        hN).forall_differential_surjective_of_stabilizer_eq_bot
          isSymplectic_symplecticForm.isNondegenerate hfree₁
      letI := (hμ.comp_subtype_ofIsClosed hN).levelSubMulActionChartedSpace 0 hreg₁ hn₁
      letI := hμ.subtypeLevelMulAction hN
      haveI := (hμ.comp_subtype_ofIsClosed hN).isManifold_levelSubMulAction hreg₁ hn₁
      haveI := hμ.contMDiffSMul_subtypeLevelMulAction hN hreg₁ hn₁
      haveI := hμ.properSMul_subtypeLevelMulAction hN
      haveI : IsClosed (N : Set G) := hN
      haveI := hμ.isCancelSMul_subtypeLevelMulAction hN hfree₁
      letI := Subgroup.orbitRelQuotientChartedSpaceOfIsClosed I 𝓘(ℝ, Fin n₁ → ℝ)
        ((hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN
      haveI := Subgroup.isManifold_orbitRelQuotientOfIsClosed (I := I)
        (I' := 𝓘(ℝ, Fin n₁ → ℝ)) (M := (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN
      ∀ {η₁ : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup
          (I := I) N).toSubmodule (Fin n₁ → ℝ)) (MulAction.orbitRel.Quotient N
            ((hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0))},
        η₁.IsNondegenerate →
        SmoothForm.mpullback _ (Subgroup.isSubmersion_orbitRelQuotientMkOfIsClosed (I := I)
            (I' := 𝓘(ℝ, Fin n₁ → ℝ)) (M := (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0)
              hN).contMDiff η₁ =
          SmoothForm.mpullback Subtype.val ((hμ.comp_subtype_ofIsClosed
            hN).isSmoothEmbedding_coe_levelSubMulAction hreg₁ hn₁).contMDiff (symplecticForm I G) →
        ∃ Φ : MulAction.orbitRel.Quotient N ((hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0)
            ≃ₘ⟮𝓘(ℝ, ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup (I := I)
              N).toSubmodule (Fin n₁ → ℝ)), I'.prod 𝓘(ℝ, E' →L[ℝ] ℝ)⟯ CotangentBundle I' G',
          ⇑Φ ∘ Quotient.mk _ = reductionMap I I' φ ∘ Subtype.val ∧
          SmoothForm.mpullback Φ Φ.contMDiff (symplecticForm I' G') = η₁ ∧
          SmoothForm.mpullback _ (Subgroup.isSubmersion_orbitRelQuotientMkOfIsClosed (I := I)
              (I' := 𝓘(ℝ, Fin n₁ → ℝ)) (M := (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0)
                hN).contMDiff (SmoothForm.mpullback Φ Φ.contMDiff (liouvilleForm I' G')) =
            SmoothForm.mpullback Subtype.val ((hμ.comp_subtype_ofIsClosed
              hN).isSmoothEmbedding_coe_levelSubMulAction hreg₁ hn₁).contMDiff
                (liouvilleForm I G) := by
  -- Install the instances of the statement.
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have := properSMul (IG := I) (G := G) (I := I) (M := G)
  let d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.contMDiffSMul (I'' := I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (M := CotangentBundle I G)
  have := d.contMDiffSMul (I'' := I) (M := G)
  have hμ := isEquivariantMomentMap_momentMap (IG := I) (G := G) (I := I) (M := G)
  intro hn₁
  have hreg₁ := (hμ.comp_subtype_ofIsClosed hN).forall_differential_surjective_of_stabilizer_eq_bot
    isSymplectic_symplecticForm.isNondegenerate (c := 0) fun x _ ↦ IsCancelSMul.stabilizer_eq_bot x
  let _ := (hμ.comp_subtype_ofIsClosed hN).levelSubMulActionChartedSpace 0 hreg₁ hn₁
  let _ := hμ.subtypeLevelMulAction hN
  have := (hμ.comp_subtype_ofIsClosed hN).isManifold_levelSubMulAction hreg₁ hn₁
  have := hμ.contMDiffSMul_subtypeLevelMulAction hN hreg₁ hn₁
  have := hμ.properSMul_subtypeLevelMulAction hN
  have : IsClosed (N : Set G) := hN
  have := hμ.isCancelSMul_subtypeLevelMulAction hN fun x _ ↦ IsCancelSMul.stabilizer_eq_bot x
  let _ := Subgroup.orbitRelQuotientChartedSpaceOfIsClosed I 𝓘(ℝ, Fin n₁ → ℝ)
    ((hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN
  have := Subgroup.isManifold_orbitRelQuotientOfIsClosed (I := I)
    (I' := 𝓘(ℝ, Fin n₁ → ℝ)) (M := (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN
  intro η₁ hη₁ hπη₁
  -- The moment map of `N` acting on `T*G` is the restriction of that of `G`.
  have hμN := momentMap_comp_groupLieAlgebraMap (I := I) (M := G) N.subtype
    (d.contMDiff_subtypeVal.mdifferentiableAt (by simp)) (fun _ _ ↦ rfl)
  refine exists_diffeomorph_comp_eq_reductionMap_comp (G := N)
    (φ.isSubmersion_of_surjective_lieMap hlie) hsurj
    (Subgroup.ker_mfderiv_eq_orbitTangent_of_ker_eq hN φ hφ hsurj hlie) (fun g g' ↦ ?_)
    ((hμ.comp_subtype_ofIsClosed hN).isSmoothEmbedding_coe_levelSubMulAction hreg₁ hn₁).contMDiff
    (fun z ↦ (hμN z).symm.trans
      ((hμ.comp_subtype_ofIsClosed hN).mem_levelSubMulAction.1 z.property))
    (fun x hx ↦ ⟨⟨x, (hμ.comp_subtype_ofIsClosed hN).mem_levelSubMulAction.2
      ((hμN x).trans hx)⟩, rfl⟩)
    (Subgroup.isSubmersion_orbitRelQuotientMkOfIsClosed (I := I) (I' := 𝓘(ℝ, Fin n₁ → ℝ))
      (M := (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN)
    Quotient.mk_surjective (fun z z' ↦ ?_) hη₁ hπη₁ ?_
  · -- The fibres of `φ` are the cosets of its kernel.
    refine ⟨fun h ↦ ⟨⟨g' * g⁻¹, ?_⟩, ?_⟩, fun ⟨k, hk⟩ ↦ ?_⟩
    · exact hφ ▸ MonoidHom.mem_ker.2 (by rw [map_mul, map_inv]; exact mul_inv_eq_one.2 h.symm)
    · rw [Subgroup.smul_def, Subgroup.coe_mk, smul_eq_mul, inv_mul_cancel_right]
    · have hk1 : φ k = 1 := MonoidHom.mem_ker.1 (hφ ▸ k.property)
      rw [← hk, Subgroup.smul_def, smul_eq_mul, map_mul, hk1, one_mul]
  · -- The fibres of the first-stage projection are the `N`-orbits. The cotangent lift of the
    -- action of `k ∈ N` on `G` is the cotangent-lifted action of `k` as an element of `G`.
    rw [eq_comm, hμ.quotientMk_eq_quotientMk_iff_subtypeLevel hN z' z]
    exact exists_congr fun k ↦ by rw [Subgroup.smul_def, subgroup_smul_def]
  · -- Dimensions: `dim T*G - 2 dim N = 2 dim G'`.
    exact finrank_quotientModelSpace_eq_finrank_prod
      (Subgroup.finrank_add_finrank_lieSubalgebraOfSubgroup_of_ker_eq hN φ hφ hsurj hlie) hn₁

/-- **Reduction of `T*G` in stages at zero ends in a point.** Let `N` be a closed normal subgroup of
a Lie group `G`, acting on `T*G` by the cotangent lift of left multiplication. Let the first stage
`μ_N⁻¹(0) / N` carry a form `η₁` and a coadjoint-equivariant moment map `μ₁` of the residual action
of `G ⧸ N` with `μ₁ [z] ∘ dπ = μ z`, such as its reduced form and residual moment map. Then the
second stage `μ₁⁻¹(0) / (G ⧸ N)` is a single point, as is the direct reduction `T*G //₀ G`
(`TauCeti.CotangentBundle.subsingleton_orbitRel_quotient_levelSubMulAction_iff`). -/
theorem subsingleton_and_nonempty_orbitRel_quotient_levelSubMulAction_quotient
    (hN : IsClosed (N : Set G)) :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    haveI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    haveI := properSMul (IG := I) (G := G) (I := I) (M := G)
    letI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).chartedSpace
    haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).lieGroup
    haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).contMDiffSMul
      (I'' := I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (M := CotangentBundle I G)
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hN
    haveI := Subgroup.lieGroup_quotientOfIsClosed (I := I) hN
    haveI hμ : (symplecticForm I G).IsEquivariantMomentMap (momentMap I G) :=
      isEquivariantMomentMap_momentMap
    haveI hfree₁ : ∀ x : CotangentBundle I G, (momentMap I G x).comp (N.subtype.groupLieAlgebraMap
        𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I) N).toSubmodule) I).toLinearMap = 0 →
          MulAction.stabilizer N x = ⊥ :=
      fun x _ ↦ IsCancelSMul.stabilizer_eq_bot x
    ∀ (hn₁ : finrank ℝ (E × (E →L[ℝ] ℝ)) - finrank ℝ (GroupLieAlgebra
        𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I) N).toSubmodule) N) = n₁),
      haveI : T2Space (CotangentBundle I G) := t2Space_of_properSMul_of_t1Group (G := G)
      haveI hreg₁ := (hμ.comp_subtype_ofIsClosed
        hN).forall_differential_surjective_of_stabilizer_eq_bot
          isSymplectic_symplecticForm.isNondegenerate hfree₁
      letI := (hμ.comp_subtype_ofIsClosed hN).levelSubMulActionChartedSpace 0 hreg₁ hn₁
      letI := hμ.subtypeLevelMulAction hN
      haveI := (hμ.comp_subtype_ofIsClosed hN).isManifold_levelSubMulAction hreg₁ hn₁
      haveI := hμ.contMDiffSMul_subtypeLevelMulAction hN hreg₁ hn₁
      haveI := hμ.properSMul_subtypeLevelMulAction hN
      haveI : IsClosed (N : Set G) := hN
      haveI := hμ.isCancelSMul_subtypeLevelMulAction hN hfree₁
      letI := Subgroup.orbitRelQuotientChartedSpaceOfIsClosed I 𝓘(ℝ, Fin n₁ → ℝ)
        ((hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN
      haveI := Subgroup.isManifold_orbitRelQuotientOfIsClosed (I := I)
        (I' := 𝓘(ℝ, Fin n₁ → ℝ)) (M := (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN
      haveI := Subgroup.contMDiffSMul_orbitRelQuotientOfIsClosed (I := I)
        (I' := 𝓘(ℝ, Fin n₁ → ℝ)) (M := (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN
      ∀ {η₁ : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup
          (I := I) N).toSubmodule (Fin n₁ → ℝ)) (MulAction.orbitRel.Quotient N
            ((hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0))}
        {μ₁ : MulAction.orbitRel.Quotient N ((hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) →
          Module.Dual ℝ (GroupLieAlgebra 𝓘(ℝ, Subgroup.QuotientModelSpace I N) (G ⧸ N))}
        (h₁ : η₁.IsEquivariantMomentMap μ₁),
        (∀ z, (μ₁ (Quotient.mk _ z)).comp ((QuotientGroup.mk' N).groupLieAlgebraMap I
            𝓘(ℝ, Subgroup.QuotientModelSpace I N)).toLinearMap =
              momentMap I G (z : CotangentBundle I G)) →
        Subsingleton (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ
            𝓘(ℝ, Subgroup.QuotientModelSpace I N) (G ⧸ N)).stabilizer 0)
              (h₁.levelSubMulAction 0)) ∧
          Nonempty (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ
            𝓘(ℝ, Subgroup.QuotientModelSpace I N) (G ⧸ N)).stabilizer 0)
              (h₁.levelSubMulAction 0)) := by
  -- Install the instances of the statement.
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have := properSMul (IG := I) (G := G) (I := I) (M := G)
  let d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.contMDiffSMul (I'' := I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (M := CotangentBundle I G)
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hN
  have := Subgroup.lieGroup_quotientOfIsClosed (I := I) hN
  have hμ := isEquivariantMomentMap_momentMap (IG := I) (G := G) (I := I) (M := G)
  intro hn₁
  have hreg₁ := (hμ.comp_subtype_ofIsClosed hN).forall_differential_surjective_of_stabilizer_eq_bot
    isSymplectic_symplecticForm.isNondegenerate (c := 0) fun x _ ↦ IsCancelSMul.stabilizer_eq_bot x
  let _ := (hμ.comp_subtype_ofIsClosed hN).levelSubMulActionChartedSpace 0 hreg₁ hn₁
  let _ := hμ.subtypeLevelMulAction hN
  have := (hμ.comp_subtype_ofIsClosed hN).isManifold_levelSubMulAction hreg₁ hn₁
  have := hμ.contMDiffSMul_subtypeLevelMulAction hN hreg₁ hn₁
  have := hμ.properSMul_subtypeLevelMulAction hN
  have : IsClosed (N : Set G) := hN
  have := hμ.isCancelSMul_subtypeLevelMulAction hN fun x _ ↦ IsCancelSMul.stabilizer_eq_bot x
  let _ := Subgroup.orbitRelQuotientChartedSpaceOfIsClosed I 𝓘(ℝ, Fin n₁ → ℝ)
    ((hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN
  have := Subgroup.isManifold_orbitRelQuotientOfIsClosed (I := I)
    (I' := 𝓘(ℝ, Fin n₁ → ℝ)) (M := (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN
  have := Subgroup.contMDiffSMul_orbitRelQuotientOfIsClosed (I := I)
    (I' := 𝓘(ℝ, Fin n₁ → ℝ)) (M := (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN
  intro η₁ μ₁ h₁ hμ₁
  -- A point of the first stage lies in `μ₁⁻¹(0)` exactly when its covectors lie in `μ⁻¹(0)`.
  have hzero (z : (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) :
      μ₁ (Quotient.mk _ z) = 0 ↔ momentMap I G (z : CotangentBundle I G) = 0 := by
    rw [← LinearMap.cancel_right (Subgroup.surjective_groupLieAlgebraMap_mk' (I := I) hN), hμ₁ z,
      LinearMap.zero_comp]
  refine ⟨⟨fun w w' ↦ ?_⟩, ?_⟩
  · obtain ⟨⟨q, hq⟩, rfl⟩ := Quotient.mk_surjective w
    obtain ⟨⟨q', hq'⟩, rfl⟩ := Quotient.mk_surjective w'
    obtain ⟨z, rfl⟩ := Quotient.mk_surjective q
    obtain ⟨z', rfl⟩ := Quotient.mk_surjective q'
    have hz := (hzero z).1 (h₁.mem_levelSubMulAction.1 hq)
    have hz' := (hzero z').1 (h₁.mem_levelSubMulAction.1 hq')
    -- Covectors of `μ⁻¹(0)` over `g` and `g'` are related by `g' g⁻¹`.
    set g := (z' : CotangentBundle I G).proj * (z : CotangentBundle I G).proj⁻¹
    have hg : (z' : CotangentBundle I G) = g • (z : CotangentBundle I G) :=
      (proj_mul_inv_proj_smul_eq_of_mem_stabilizer hz' hz
        (by rw [Representation.stabilizer_zero]; exact Subgroup.mem_top _)).symm
    refine (h₁.quotientMk_eq_quotientMk_iff_levelSubMulAction _ _).2 ⟨QuotientGroup.mk' N g⁻¹, ?_⟩
    exact (congrArg (QuotientGroup.mk' N g⁻¹ • ·)
      (hμ.quotientMk_eq_smul_quotientMk_subtypeLevel hN g z z' hg)).trans
        (by rw [smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul])
  · obtain ⟨z, hz, -⟩ := exists_momentMap_eq_and_proj_eq (I := I) (G := G) 0 1
    exact ⟨Quotient.mk _ ⟨Quotient.mk _ ⟨z, by rw [(hμ.comp_subtype_ofIsClosed
      hN).mem_levelSubMulAction, hz, LinearMap.zero_comp]⟩,
        h₁.mem_levelSubMulAction.2 ((hzero _).2 hz)⟩⟩

end TauCeti.CotangentBundle
