/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Stages.ClosedNormal

import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Stages.Normal
-- Elaboration performance: the statement below is about smooth forms on manifolds with long
-- instance-laden presentations, and checking that two such form types agree needs the bodies of
-- `smoothBundleForms` and `SmoothForm.mpullback`. Without them the proof takes many minutes.
import all TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import all TauCeti.Geometry.Manifold.DifferentialForm.Smooth

/-!
# Reduction in stages by a closed normal subgroup: the reduced spaces

Let a Lie group `G` act properly on a symplectic manifold `(M, σ)` with a coadjoint-equivariant
moment map `μ : M → 𝔤*`, and let `N` be a closed normal subgroup of `G`. The file
`TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Stages.ClosedNormal` constructs the first stage
`Z₁ ⧸ N` of reduction in stages by `N`, for the level `Z₁ = μ_N⁻¹(0)` of the restricted moment map,
together with the residual moment map `μ₁` of `G ⧸ N` and the freeness and regularity of the
second stage. This file applies reduction in stages for arbitrary presentations of the reduced
spaces (`IsEquivariantMomentMap.exists_diffeomorph_apply_eq_and_mpullback_eq_of_ker_le_range`) to
the actual reduced spaces.

* **Reduction in stages.** Let `G` act freely on `μ⁻¹(0)` and `N` freely on `Z₁`, and let `η₁` be
  nondegenerate, such as the first-stage reduced symplectic form. Then the Marsden–Weinstein–Meyer
  reduced space `μ⁻¹(0) / G` is diffeomorphic to the second-stage reduced space
  `μ₁⁻¹(0) / (G ⧸ N)` of `(Z₁ ⧸ N, η₁)` by `[z] ↦ [[z]]`, and the diffeomorphism pulls the
  second-stage reduced form back to the direct one
  (`IsEquivariantMomentMap.exists_diffeomorph_apply_eq_and_mpullback_eq_quotient_subtypeLevel`).
  So reducing by `N` and then by `G ⧸ N` gives the direct reduction at `0` as a symplectic
  manifold.

The declaration is in the namespace `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`.

## References

* J. E. Marsden, G. Misiołek, J.-P. Ortega, M. Perlmutter, T. S. Ratiu, *Hamiltonian Reduction by
  Stages*, Lecture Notes in Mathematics 1913, Springer, 2007, Chapter 5.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Lecture 24 (reduction in stages).
-/

public section

noncomputable section

open Module Function
open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm.IsEquivariantMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {N : Subgroup G} [N.Normal] {n₁ : ℕ}

variable (hN : IsClosed (N : Set G))

/-! ### Reduction in stages -/

/-- **Reduction in stages by a closed normal subgroup.** Let `G` act properly on `(M, σ)`, with `σ`
nondegenerate and coadjoint-equivariant moment map `μ`, let `G` act freely on the level `μ⁻¹(0)`,
and let the closed normal subgroup `N` act freely on the level `μ_N⁻¹(0)` of the restricted moment
map. Reduce in two stages: first by `N`, to `Q₁ = μ_N⁻¹(0) ⧸ N` with a nondegenerate form `η₁`
such that `π₁^* η₁ = i₁^* σ`, such as the first-stage reduced symplectic form
(`IsEquivariantMomentMap.existsUnique_isSymplectic_mpullback_quotientMk_subtypeLevel`); then by the
residual group `G ⧸ N`, acting on `Q₁` with a coadjoint-equivariant moment map `μ₁` such that
`μ₁ [z] ∘ dπ = μ z`, such as the residual moment map
(`IsEquivariantMomentMap.existsUnique_comp_groupLieAlgebraMap_mk'_eq_and_isEquivariantMomentMap`),
at `0`. The second stage is again a Marsden–Weinstein–Meyer reduction: the residual action is
proper, free on `μ₁⁻¹(0)`, and `0` is a regular value of `μ₁`.

Then the Marsden–Weinstein–Meyer reduced space `μ⁻¹(0) / G` is diffeomorphic to the second-stage
reduced space `μ₁⁻¹(0) / (G ⧸ N)` by `[z] ↦ [[z]]`, and this diffeomorphism pulls the
second-stage reduced form `η₂`, with `π₂^* η₂ = i₂^* η₁`, back to the direct reduced form `η`, with
`π^* η = i^* σ`. Both reduced spaces carry the atlases of the Marsden–Weinstein–Meyer theorem for
the coadjoint stabilizers of `0`, which are all of `G` and of `G ⧸ N`, with the embedded Lie
subgroup structures `d` and `d₂`. -/
theorem exists_diffeomorph_apply_eq_and_mpullback_eq_quotient_subtypeLevel [ProperSMul G M]
    {n n₂ : ℕ} (hμ : σ.IsEquivariantMomentMap μ) (hσ : σ.IsNondegenerate)
    (hfreeG : ∀ x, μ x = 0 → MulAction.stabilizer G x = ⊥)
    (hn : finrank ℝ E' - finrank ℝ (GroupLieAlgebra I G) = n)
    {F F₂ : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
    (d : Lie.EmbeddedLieSubgroupData I ((Lie.coadjointRepresentation ℝ I G).stabilizer 0) F) :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).chartedSpace
    haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).lieGroup
    haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).contMDiffSMul
      (I'' := I') (M := M)
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hN
    haveI := Subgroup.lieGroup_quotientOfIsClosed (I := I) hN
    ∀ (hfree : ∀ x, (μ x).comp (N.subtype.groupLieAlgebraMap 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup
        (I := I) N).toSubmodule) I).toLinearMap = 0 → MulAction.stabilizer N x = ⊥)
      (hn₁ : finrank ℝ E' - finrank ℝ (GroupLieAlgebra 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I)
          N).toSubmodule) N) = n₁),
      haveI : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
      letI := (hμ.comp_subtype_ofIsClosed hN).levelSubMulActionChartedSpace 0
        ((hμ.comp_subtype_ofIsClosed hN).forall_differential_surjective_of_stabilizer_eq_bot hσ
            hfree) hn₁
      letI := hμ.subtypeLevelMulAction hN
      haveI := (hμ.comp_subtype_ofIsClosed hN).isManifold_levelSubMulAction
        ((hμ.comp_subtype_ofIsClosed hN).forall_differential_surjective_of_stabilizer_eq_bot hσ
            hfree) hn₁
      haveI := hμ.contMDiffSMul_subtypeLevelMulAction hN
        ((hμ.comp_subtype_ofIsClosed hN).forall_differential_surjective_of_stabilizer_eq_bot hσ
            hfree) hn₁
      haveI := hμ.properSMul_subtypeLevelMulAction hN
      haveI : IsClosed (N : Set G) := hN
      haveI := hμ.isCancelSMul_subtypeLevelMulAction hN hfree
      letI := Subgroup.orbitRelQuotientChartedSpaceOfIsClosed I 𝓘(ℝ, Fin n₁ → ℝ)
        ((hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN
      haveI := Subgroup.isManifold_orbitRelQuotientOfIsClosed (I := I)
        (I' := 𝓘(ℝ, Fin n₁ → ℝ)) (M := (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN
      haveI := Subgroup.contMDiffSMul_orbitRelQuotientOfIsClosed (I := I)
        (I' := 𝓘(ℝ, Fin n₁ → ℝ)) (M := (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN
      haveI := hμ.properSMul_quotientGroup_subtypeLevel hN
      haveI := hμ.isCancelSMul_levelSubMulAction hfreeG
      letI := hμ.levelSubMulActionChartedSpace 0
        (hμ.forall_differential_surjective_of_stabilizer_eq_bot hσ hfreeG) hn
      haveI := hμ.isManifold_levelSubMulAction
        (hμ.forall_differential_surjective_of_stabilizer_eq_bot hσ hfreeG) hn
      letI := hμ.orbitRelQuotientChartedSpace 0
        (hμ.forall_differential_surjective_of_stabilizer_eq_bot hσ hfreeG) hn d
      haveI := hμ.isManifold_orbitRelQuotient
        (hμ.forall_differential_surjective_of_stabilizer_eq_bot hσ hfreeG) hn d
      ∀ {η₁ : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup
          (I := I) N).toSubmodule (Fin n₁ → ℝ)) (MulAction.orbitRel.Quotient N
              ((hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0))}
        {μ₁ : MulAction.orbitRel.Quotient N ((hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) →
          Module.Dual ℝ (GroupLieAlgebra 𝓘(ℝ, Subgroup.QuotientModelSpace I N) (G ⧸ N))}
        (h₁ : η₁.IsEquivariantMomentMap μ₁)
        (hμ₁ : ∀ z, (μ₁ (Quotient.mk _ z)).comp ((QuotientGroup.mk' N).groupLieAlgebraMap I
            𝓘(ℝ, Subgroup.QuotientModelSpace I N)).toLinearMap = μ z)
        (hn₂ : finrank ℝ (ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup (I := I)
            N).toSubmodule (Fin n₁ → ℝ)) -
              finrank ℝ (GroupLieAlgebra 𝓘(ℝ, Subgroup.QuotientModelSpace I N) (G ⧸ N)) = n₂)
        (d₂ : Lie.EmbeddedLieSubgroupData 𝓘(ℝ, Subgroup.QuotientModelSpace I N)
          ((Lie.coadjointRepresentation ℝ 𝓘(ℝ, Subgroup.QuotientModelSpace I N)
            (G ⧸ N)).stabilizer 0) F₂)
        (hη₁ : η₁.IsNondegenerate),
        haveI := h₁.isCancelSMul_levelSubMulAction
          (hμ.stabilizer_quotient_eq_bot_of_stabilizer_eq_bot hN hμ₁ hfreeG)
        letI := h₁.levelSubMulActionChartedSpace 0
          (h₁.forall_differential_surjective_of_stabilizer_eq_bot hη₁
            (hμ.stabilizer_quotient_eq_bot_of_stabilizer_eq_bot hN hμ₁ hfreeG)) hn₂
        haveI := h₁.isManifold_levelSubMulAction
          (h₁.forall_differential_surjective_of_stabilizer_eq_bot hη₁
            (hμ.stabilizer_quotient_eq_bot_of_stabilizer_eq_bot hN hμ₁ hfreeG)) hn₂
        letI := h₁.orbitRelQuotientChartedSpace 0
          (h₁.forall_differential_surjective_of_stabilizer_eq_bot hη₁
            (hμ.stabilizer_quotient_eq_bot_of_stabilizer_eq_bot hN hμ₁ hfreeG)) hn₂ d₂
        haveI := h₁.isManifold_orbitRelQuotient
          (h₁.forall_differential_surjective_of_stabilizer_eq_bot hη₁
            (hμ.stabilizer_quotient_eq_bot_of_stabilizer_eq_bot hN hμ₁ hfreeG)) hn₂ d₂
        ∀ {η : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ))
            (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ I G).stabilizer 0)
              (hμ.levelSubMulAction 0))}
          {η₂ : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace F₂ (Fin n₂ → ℝ))
            (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ
              𝓘(ℝ, Subgroup.QuotientModelSpace I N) (G ⧸ N)).stabilizer 0)
                (h₁.levelSubMulAction 0))},
          SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel N ((hμ.comp_subtype_ofIsClosed
              hN).levelSubMulAction 0))) (Subgroup.isSubmersion_orbitRelQuotientMkOfIsClosed
                (I := I) (I' := 𝓘(ℝ, Fin n₁ → ℝ))
                (M := (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN).contMDiff η₁ =
            SmoothForm.mpullback Subtype.val ((hμ.comp_subtype_ofIsClosed
                hN).isSmoothEmbedding_coe_levelSubMulAction
              ((hμ.comp_subtype_ofIsClosed hN).forall_differential_surjective_of_stabilizer_eq_bot
                  hσ hfree) hn₁).contMDiff σ →
          SmoothForm.mpullback _ (h₁.isSubmersion_quotientMk_levelSubMulAction
              (h₁.forall_differential_surjective_of_stabilizer_eq_bot hη₁
                (hμ.stabilizer_quotient_eq_bot_of_stabilizer_eq_bot hN hμ₁ hfreeG)) hn₂
              d₂).contMDiff η₂ =
            SmoothForm.mpullback Subtype.val (h₁.isSmoothEmbedding_coe_levelSubMulAction
              (h₁.forall_differential_surjective_of_stabilizer_eq_bot hη₁
                (hμ.stabilizer_quotient_eq_bot_of_stabilizer_eq_bot hN hμ₁ hfreeG))
              hn₂).contMDiff η₁ →
          SmoothForm.mpullback _ (hμ.isSubmersion_quotientMk_levelSubMulAction
              (hμ.forall_differential_surjective_of_stabilizer_eq_bot hσ hfreeG) hn d).contMDiff
              η =
            SmoothForm.mpullback Subtype.val (hμ.isSmoothEmbedding_coe_levelSubMulAction
              (hμ.forall_differential_surjective_of_stabilizer_eq_bot hσ hfreeG) hn).contMDiff σ →
          ∃ Φ : MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ I G).stabilizer 0)
                (hμ.levelSubMulAction 0) ≃ₘ⟮𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ)),
              𝓘(ℝ, ProperSMul.QuotientModelSpace F₂ (Fin n₂ → ℝ))⟯
              MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ
                𝓘(ℝ, Subgroup.QuotientModelSpace I N) (G ⧸ N)).stabilizer 0)
                  (h₁.levelSubMulAction 0),
            (∀ (z : hμ.levelSubMulAction 0)
              (z₁ : (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0)
              (y : h₁.levelSubMulAction 0), (z₁ : M) = z →
                (y : MulAction.orbitRel.Quotient N
                  ((hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0)) = Quotient.mk _ z₁ →
                Φ (Quotient.mk (MulAction.orbitRel
                  ((Lie.coadjointRepresentation ℝ I G).stabilizer 0) (hμ.levelSubMulAction 0)) z) =
                  Quotient.mk (MulAction.orbitRel ((Lie.coadjointRepresentation ℝ
                    𝓘(ℝ, Subgroup.QuotientModelSpace I N) (G ⧸ N)).stabilizer 0)
                      (h₁.levelSubMulAction 0)) y) ∧
              SmoothForm.mpullback Φ Φ.contMDiff η₂ = η := by
  -- Install the instances of the statement.
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let dN := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN
  let _ := dN.chartedSpace
  have := dN.lieGroup
  have := dN.contMDiffSMul (I'' := I') (M := M)
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hN
  have := Subgroup.lieGroup_quotientOfIsClosed (I := I) hN
  intro hfree hn₁
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  have hreg₁ := (hμ.comp_subtype_ofIsClosed hN).forall_differential_surjective_of_stabilizer_eq_bot
    hσ hfree
  let _ := (hμ.comp_subtype_ofIsClosed hN).levelSubMulActionChartedSpace 0 hreg₁ hn₁
  let _ := hμ.subtypeLevelMulAction hN
  have := (hμ.comp_subtype_ofIsClosed hN).isManifold_levelSubMulAction hreg₁ hn₁
  have := hμ.contMDiffSMul_subtypeLevelMulAction hN hreg₁ hn₁
  have := hμ.properSMul_subtypeLevelMulAction hN
  have := hμ.isCancelSMul_subtypeLevelMulAction hN hfree
  let _ := Subgroup.orbitRelQuotientChartedSpaceOfIsClosed I 𝓘(ℝ, Fin n₁ → ℝ)
    ((hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN
  have := Subgroup.isManifold_orbitRelQuotientOfIsClosed (I := I)
    (I' := 𝓘(ℝ, Fin n₁ → ℝ)) (M := (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN
  have := Subgroup.contMDiffSMul_orbitRelQuotientOfIsClosed (I := I)
    (I' := 𝓘(ℝ, Fin n₁ → ℝ)) (M := (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN
  have := hμ.properSMul_quotientGroup_subtypeLevel hN
  have := hμ.isCancelSMul_levelSubMulAction hfreeG
  have hreg := hμ.forall_differential_surjective_of_stabilizer_eq_bot hσ hfreeG
  let _ := hμ.levelSubMulActionChartedSpace 0 hreg hn
  let _ := hμ.orbitRelQuotientChartedSpace 0 hreg hn d
  have := hμ.isManifold_orbitRelQuotient hreg hn d
  intro η₁ μ₁ h₁ hμ₁ hn₂ d₂ hη₁
  have hfree₂ := hμ.stabilizer_quotient_eq_bot_of_stabilizer_eq_bot hN hμ₁ hfreeG
  have hreg₂ := h₁.forall_differential_surjective_of_stabilizer_eq_bot hη₁ hfree₂
  have := h₁.isCancelSMul_levelSubMulAction hfree₂
  let _ := h₁.levelSubMulActionChartedSpace 0 hreg₂ hn₂
  let _ := h₁.orbitRelQuotientChartedSpace 0 hreg₂ hn₂ d₂
  have := h₁.isManifold_orbitRelQuotient hreg₂ hn₂ d₂
  intro η η₂ hη₁σ hη₂ hη
  -- Reduction in stages for the three orbit projections, whose fibres are the orbits of `N`, of
  -- `G ⧸ N` on `μ₁⁻¹(0)` and of `G` on `μ⁻¹(0)`.
  have hι : MDifferentiableAt _ I (N.subtype : N → G) 1 :=
    dN.contMDiff_subtypeVal.mdifferentiableAt (by simp)
  exact hμ.exists_diffeomorph_apply_eq_and_mpullback_eq_of_ker_le_range hι (fun _ _ ↦ rfl)
    (QuotientGroup.mk'_surjective N) (Subgroup.surjective_groupLieAlgebraMap_mk' hN)
    (Subgroup.ker_groupLieAlgebraMap_mk' hN _).le hreg₁ hn₁ hn h₁ hreg₂ hn₂
    Quotient.mk_surjective (hμ.quotientMk_eq_quotientMk_iff_subtypeLevel hN)
    (hμ.quotientMk_eq_smul_quotientMk_subtypeLevel hN) hμ₁
    Quotient.mk_surjective h₁.quotientMk_eq_quotientMk_iff_levelSubMulAction
    Quotient.mk_surjective hμ.quotientMk_eq_quotientMk_iff_levelSubMulAction
    (Subgroup.isSubmersion_orbitRelQuotientMkOfIsClosed (I := I) (I' := 𝓘(ℝ, Fin n₁ → ℝ))
      (M := (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN)
    (h₁.isSubmersion_quotientMk_levelSubMulAction hreg₂ hn₂ d₂)
    (hμ.isSubmersion_quotientMk_levelSubMulAction hreg hn d) hη₁σ hη₂ hη

end TauCeti.SmoothTwoForm.IsEquivariantMomentMap
