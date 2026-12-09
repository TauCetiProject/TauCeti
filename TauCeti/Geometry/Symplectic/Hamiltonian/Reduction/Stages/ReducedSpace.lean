/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Stages.ClosedNormal
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Stages.Normal

import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Naturality
-- Elaboration performance: the statements below are about smooth forms on manifolds with long
-- instance-laden presentations, and checking that two such form types agree needs the bodies of
-- `smoothBundleForms` and `SmoothForm.mpullback`. Without them the proofs take many minutes.
import all TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import all TauCeti.Geometry.Manifold.DifferentialForm.Smooth

/-!
# Reduction in stages at zero for the Marsden–Weinstein–Meyer reduced spaces

Let a Lie group `G` act smoothly and properly on a symplectic manifold `(M, σ)` with a
coadjoint-equivariant moment map `μ : M → 𝔤*`, and let `N` be a closed normal subgroup of `G`,
with restricted moment map `μ_N = μ ∘ dι` for the inclusion `ι : N → G`. Suppose that `N` acts
freely on the level `μ_N⁻¹(0)` and that `G` acts freely on the level `μ⁻¹(0)`. Three reduced
spaces at `0` are then defined as orbit spaces of regular levels:

* the **first stage** `Q₁ = μ_N⁻¹(0) / N`, a symplectic manifold with the reduced form `η₁`
  (`IsEquivariantMomentMap.existsUnique_isSymplectic_mpullback_quotientMk_subtypeLevel`), on which
  the quotient Lie group `G ⧸ N` acts by `[g] • [z] = [g • z]`, with the residual moment map
  `μ₁ : Q₁ → Lie(G ⧸ N)*`, `μ₁ [z] ∘ dπ = μ z`
  (`IsEquivariantMomentMap.existsUnique_comp_groupLieAlgebraMap_mk'_eq_and_isEquivariantMomentMap`);
* the **second stage** `Q₂ = μ₁⁻¹(0) / (G ⧸ N)`, the reduction of `Q₁` at `0`;
* the **direct reduction** `Q = μ⁻¹(0) / G`.

The level `μ₁⁻¹(0)` is regular
(`IsEquivariantMomentMap.forall_differential_surjective_iff_quotient_subtypeLevel`), `G ⧸ N` acts
properly on `Q₁` (`IsEquivariantMomentMap.properSMul_quotientGroup_subtypeLevel`) and freely on
`μ₁⁻¹(0)` (`IsEquivariantMomentMap.stabilizer_quotient_eq_bot_of_stabilizer_eq_bot`), and if `G`
preserves `σ`, then `G ⧸ N` preserves every form `η₁` on `Q₁` with `π₁^* η₁ = i₁^* σ`
(`IsEquivariantMomentMap.mpullback_smul_orbitRelQuotient_subtypeLevel_eq_self`). So the second
stage is itself a Marsden–Weinstein–Meyer reduction: for a symplectic `η₁`, such as the
first-stage reduced form, it carries a unique symplectic form `η₂` with `π₂^* η₂ = i₂^* η₁`
(`IsEquivariantMomentMap.existsUnique_isSymplectic_mpullback_quotientMk_quotient_subtypeLevel`).

**Reduction in stages at zero** says that the two-stage reduction is the direct one: there is a
diffeomorphism `Φ : Q → Q₂` with `Φ [z] = [[z]]` pulling `η₂` back to the reduced form `η` of the
direct reduction
(`IsEquivariantMomentMap.exists_diffeomorph_quotientMk_eq_and_mpullback_eq_subtypeLevel`). It
holds for all forms `η₁`, `η₂`, `η` on these spaces satisfying the three pullback equations, in
particular for the reduced symplectic forms, so `Φ` is a symplectomorphism. The theorem
instantiates reduction in stages for arbitrary presentations
(`IsEquivariantMomentMap.exists_diffeomorph_apply_eq_and_mpullback_eq_of_ker_le_range`) with the
three orbit projections. Their fibres are the orbits of `N`, of `G ⧸ N` and of `G`: on a level
`μ⁻¹(c)`, orbits of the coadjoint stabilizer `G_c` are the `G`-orbits meeting it
(`IsEquivariantMomentMap.quotientMk_eq_quotientMk_iff_levelSubMulAction`).

The Lie group structures on the coadjoint stabilizers of `0` in `G` and in `G ⧸ N`, which define
the atlases of `Q` and `Q₂`, are arbitrary data, as in the Marsden–Weinstein–Meyer theorem
(`IsEquivariantMomentMap.existsUnique_isSymplectic_mpullback_quotientMk_eq_mpullback`).

All declarations are in the namespace `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`.

## References

* J. E. Marsden, G. Misiołek, J.-P. Ortega, M. Perlmutter, T. S. Ratiu, *Hamiltonian Reduction by
  Stages*, Lecture Notes in Mathematics 1913, Springer, 2007, Chapter 5 (reduction by stages for a
  normal subgroup).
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
  {N : Subgroup G} [N.Normal] {n₁ n₂ n : ℕ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]

variable (hN : IsClosed (N : Set G))

/-- **The residual action preserves the first-stage form.** If `G` acts on `M` preserving `σ`,
then the quotient group `G ⧸ N` preserves every form `η₁` on the first-stage space
`μ_N⁻¹(0) / N` with `π₁^* η₁ = i₁^* σ`, such as the first-stage reduced form. -/
theorem mpullback_smul_orbitRelQuotient_subtypeLevel_eq_self [ProperSMul G M]
    (hμ : σ.IsEquivariantMomentMap μ) (hσ : σ.IsNondegenerate)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).chartedSpace
    haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).lieGroup
    haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).contMDiffSMul
      (I'' := I') (M := M)
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hN
    haveI := Subgroup.lieGroup_quotientOfIsClosed (I := I) hN
    ∀ (hfree₁ : ∀ x, (μ x).comp (N.subtype.groupLieAlgebraMap 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup
        (I := I) N).toSubmodule) I).toLinearMap = 0 → MulAction.stabilizer N x = ⊥)
      (hn₁ : finrank ℝ E' - finrank ℝ (GroupLieAlgebra 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I)
          N).toSubmodule) N) = n₁),
      haveI : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
      haveI hreg₁ := (hμ.comp_subtype_ofIsClosed
        hN).forall_differential_surjective_of_stabilizer_eq_bot hσ hfree₁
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
              ((hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0))},
        SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel N ((hμ.comp_subtype_ofIsClosed
            hN).levelSubMulAction 0))) (Subgroup.isSubmersion_orbitRelQuotientMkOfIsClosed (I := I)
          (I' := 𝓘(ℝ, Fin n₁ → ℝ)) (M := (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction
              0) hN).contMDiff η₁ =
            SmoothForm.mpullback Subtype.val ((hμ.comp_subtype_ofIsClosed
              hN).isSmoothEmbedding_coe_levelSubMulAction hreg₁ hn₁).contMDiff σ →
          ∀ r : G ⧸ N, SmoothForm.mpullback (fun q ↦ r • q)
            (ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, Subgroup.QuotientModelSpace I N)) r)
              η₁ = η₁ := by
  -- Install the instances of the statement.
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.contMDiffSMul (I'' := I') (M := M)
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hN
  have := Subgroup.lieGroup_quotientOfIsClosed (I := I) hN
  intro hfree₁ hn₁
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  have hreg₁ := (hμ.comp_subtype_ofIsClosed hN).forall_differential_surjective_of_stabilizer_eq_bot
    hσ hfree₁
  let _ := (hμ.comp_subtype_ofIsClosed hN).levelSubMulActionChartedSpace 0 hreg₁ hn₁
  let _ := hμ.subtypeLevelMulAction hN
  have := (hμ.comp_subtype_ofIsClosed hN).isManifold_levelSubMulAction hreg₁ hn₁
  have := hμ.contMDiffSMul_subtypeLevelMulAction hN hreg₁ hn₁
  have := hμ.properSMul_subtypeLevelMulAction hN
  have : IsClosed (N : Set G) := hN
  have := hμ.isCancelSMul_subtypeLevelMulAction hN hfree₁
  let _ := Subgroup.orbitRelQuotientChartedSpaceOfIsClosed I 𝓘(ℝ, Fin n₁ → ℝ)
    ((hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN
  have := Subgroup.isManifold_orbitRelQuotientOfIsClosed (I := I)
    (I' := 𝓘(ℝ, Fin n₁ → ℝ)) (M := (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN
  have := Subgroup.contMDiffSMul_orbitRelQuotientOfIsClosed (I := I)
    (I' := 𝓘(ℝ, Fin n₁ → ℝ)) (M := (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN
  intro η₁ hη₁ r
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N r
  have hπ₁ := Subgroup.isSubmersion_orbitRelQuotientMkOfIsClosed (I := I)
    (I' := 𝓘(ℝ, Fin n₁ → ℝ)) (M := (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN
  have hi := ((hμ.comp_subtype_ofIsClosed hN).isSmoothEmbedding_coe_levelSubMulAction hreg₁
    hn₁).contMDiff
  have hg := ContMDiffSMul.contMDiff_const_smul (I := I) (I' := 𝓘(ℝ, Fin n₁ → ℝ)) (n := ∞)
    (M := (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) g
  -- `π₁` intertwines `g` on the level with `[g]` on `Q₁`, and the inclusion intertwines `g` on
  -- the level with `g` on `M`, which preserves `σ`.
  refine SmoothForm.mpullback_eq_of_mpullback_eq hi _ hi _ hη₁ hη₁ Quotient.mk_surjective
    (fun z ↦ hπ₁.surjective_mfderiv (by simp) z) hg ?_ _
    (funext fun z ↦ (hμ.quotientMk_eq_smul_quotientMk_subtypeLevel hN g z (g • z)
      (hμ.coe_smul_subtypeLevelMulAction hN g z)).symm)
  rw [SmoothForm.mpullback_mpullback_of_comp_eq hg hi hi
    (ContMDiffSMul.contMDiff_const_smul (I := I) g)
    (funext fun z ↦ hμ.coe_smul_subtypeLevelMulAction hN g z), hG g]

/-- **The second stage is a Marsden–Weinstein–Meyer reduction.** Let `G` act properly on
`(M, σ)` preserving the nondegenerate form `σ`, let `N` act freely on `μ_N⁻¹(0)` and `G` freely
on `μ⁻¹(0)`, and let `η₁` be a symplectic form on the first-stage space `Q₁ = μ_N⁻¹(0) / N` with
`π₁^* η₁ = i₁^* σ`, such as the first-stage reduced form, with a coadjoint-equivariant moment map
`μ₁` of the residual action of `G ⧸ N` satisfying `μ₁ [z] ∘ dπ = μ z`, such as the residual moment
map. Then the second-stage space `μ₁⁻¹(0) / (G ⧸ N)` carries a unique symplectic form `η₂` with
`π₂^* η₂ = i₂^* η₁`, for the orbit projection `π₂` and the inclusion `i₂ : μ₁⁻¹(0) → Q₁`. -/
theorem existsUnique_isSymplectic_mpullback_quotientMk_quotient_subtypeLevel [ProperSMul G M]
    (hμ : σ.IsEquivariantMomentMap μ) (hσ : σ.IsNondegenerate)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).chartedSpace
    haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).lieGroup
    haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).contMDiffSMul
      (I'' := I') (M := M)
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hN
    haveI := Subgroup.lieGroup_quotientOfIsClosed (I := I) hN
    ∀ (hfree₁ : ∀ x, (μ x).comp (N.subtype.groupLieAlgebraMap 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup
        (I := I) N).toSubmodule) I).toLinearMap = 0 → MulAction.stabilizer N x = ⊥)
      (hn₁ : finrank ℝ E' - finrank ℝ (GroupLieAlgebra 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I)
          N).toSubmodule) N) = n₁)
      (hfree : ∀ x, μ x = 0 → MulAction.stabilizer G x = ⊥),
      haveI : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
      haveI hreg₁ := (hμ.comp_subtype_ofIsClosed
        hN).forall_differential_surjective_of_stabilizer_eq_bot hσ hfree₁
      letI := (hμ.comp_subtype_ofIsClosed hN).levelSubMulActionChartedSpace 0 hreg₁ hn₁
      letI := hμ.subtypeLevelMulAction hN
      haveI := (hμ.comp_subtype_ofIsClosed hN).isManifold_levelSubMulAction hreg₁ hn₁
      haveI : IsManifold 𝓘(ℝ, Fin n₁ → ℝ) 1 ((hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) :=
        .of_le (n := ∞) ENat.LEInfty.out
      haveI := hμ.contMDiffSMul_subtypeLevelMulAction hN hreg₁ hn₁
      haveI := hμ.properSMul_subtypeLevelMulAction hN
      haveI : IsClosed (N : Set G) := hN
      haveI := hμ.isCancelSMul_subtypeLevelMulAction hN hfree₁
      letI := Subgroup.orbitRelQuotientChartedSpaceOfIsClosed I 𝓘(ℝ, Fin n₁ → ℝ)
        ((hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN
      haveI := Subgroup.isManifold_orbitRelQuotientOfIsClosed (I := I)
        (I' := 𝓘(ℝ, Fin n₁ → ℝ)) (M := (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN
      haveI : IsManifold 𝓘(ℝ, ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup (I := I)
          N).toSubmodule (Fin n₁ → ℝ)) 1
          (MulAction.orbitRel.Quotient N ((hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0)) :=
        .of_le (n := ∞) ENat.LEInfty.out
      haveI := Subgroup.contMDiffSMul_orbitRelQuotientOfIsClosed (I := I)
        (I' := 𝓘(ℝ, Fin n₁ → ℝ)) (M := (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN
      haveI := hμ.properSMul_quotientGroup_subtypeLevel hN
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
            (G ⧸ N)).stabilizer 0) F₂),
        haveI hreg₂ := (hμ.forall_differential_surjective_iff_quotient_subtypeLevel hN
          hσ hfree₁ hn₁ h₁ hμ₁).1
            (hμ.forall_differential_surjective_of_stabilizer_eq_bot hσ hfree)
        letI := h₁.levelSubMulActionChartedSpace 0 hreg₂ hn₂
        haveI := h₁.isCancelSMul_levelSubMulAction
          (hμ.stabilizer_quotient_eq_bot_of_stabilizer_eq_bot hN hμ₁ hfree)
        letI := h₁.orbitRelQuotientChartedSpace 0 hreg₂ hn₂ d₂
        haveI := h₁.isManifold_levelSubMulAction hreg₂ hn₂
        haveI : IsManifold 𝓘(ℝ, Fin n₂ → ℝ) 1 (h₁.levelSubMulAction 0) :=
          .of_le (n := ∞) ENat.LEInfty.out
        haveI := h₁.isManifold_orbitRelQuotient hreg₂ hn₂ d₂
        haveI : IsManifold 𝓘(ℝ, ProperSMul.QuotientModelSpace F₂ (Fin n₂ → ℝ)) 1
            (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ
              𝓘(ℝ, Subgroup.QuotientModelSpace I N) (G ⧸ N)).stabilizer 0)
                (h₁.levelSubMulAction 0)) :=
          .of_le (n := ∞) ENat.LEInfty.out
        η₁.IsSymplectic →
        SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel N ((hμ.comp_subtype_ofIsClosed
            hN).levelSubMulAction 0))) (Subgroup.isSubmersion_orbitRelQuotientMkOfIsClosed (I := I)
          (I' := 𝓘(ℝ, Fin n₁ → ℝ)) (M := (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction
              0) hN).contMDiff η₁ =
            SmoothForm.mpullback Subtype.val ((hμ.comp_subtype_ofIsClosed
              hN).isSmoothEmbedding_coe_levelSubMulAction hreg₁ hn₁).contMDiff σ →
        ∃! η₂ : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace F₂ (Fin n₂ → ℝ))
            (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ
              𝓘(ℝ, Subgroup.QuotientModelSpace I N) (G ⧸ N)).stabilizer 0)
                (h₁.levelSubMulAction 0)),
          η₂.IsSymplectic ∧
            SmoothForm.mpullback _
                (h₁.isSubmersion_quotientMk_levelSubMulAction hreg₂ hn₂ d₂).contMDiff η₂ =
              SmoothForm.mpullback Subtype.val
                (h₁.isSmoothEmbedding_coe_levelSubMulAction hreg₂ hn₂).contMDiff η₁ := by
  -- Install the instances of the statement.
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.contMDiffSMul (I'' := I') (M := M)
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hN
  have := Subgroup.lieGroup_quotientOfIsClosed (I := I) hN
  intro hfree₁ hn₁ hfree
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  have hreg₁ := (hμ.comp_subtype_ofIsClosed hN).forall_differential_surjective_of_stabilizer_eq_bot
    hσ hfree₁
  let _ := (hμ.comp_subtype_ofIsClosed hN).levelSubMulActionChartedSpace 0 hreg₁ hn₁
  let _ := hμ.subtypeLevelMulAction hN
  have := (hμ.comp_subtype_ofIsClosed hN).isManifold_levelSubMulAction hreg₁ hn₁
  have := hμ.contMDiffSMul_subtypeLevelMulAction hN hreg₁ hn₁
  have := hμ.properSMul_subtypeLevelMulAction hN
  have : IsClosed (N : Set G) := hN
  have := hμ.isCancelSMul_subtypeLevelMulAction hN hfree₁
  let _ := Subgroup.orbitRelQuotientChartedSpaceOfIsClosed I 𝓘(ℝ, Fin n₁ → ℝ)
    ((hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN
  have := Subgroup.isManifold_orbitRelQuotientOfIsClosed (I := I)
    (I' := 𝓘(ℝ, Fin n₁ → ℝ)) (M := (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN
  have := Subgroup.contMDiffSMul_orbitRelQuotientOfIsClosed (I := I)
    (I' := 𝓘(ℝ, Fin n₁ → ℝ)) (M := (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN
  have := hμ.properSMul_quotientGroup_subtypeLevel hN
  intro η₁ μ₁ h₁ hμ₁ hn₂ d₂
  have hreg₂ := (hμ.forall_differential_surjective_iff_quotient_subtypeLevel hN hσ
    hfree₁ hn₁ h₁ hμ₁).1 (hμ.forall_differential_surjective_of_stabilizer_eq_bot hσ
      hfree)
  have := h₁.isCancelSMul_levelSubMulAction
    (hμ.stabilizer_quotient_eq_bot_of_stabilizer_eq_bot hN hμ₁ hfree)
  intro hη₁σ hη₁
  exact h₁.existsUnique_isSymplectic_mpullback_quotientMk_eq_mpullback hreg₂ hn₂ d₂ hη₁σ
    (hμ.mpullback_smul_orbitRelQuotient_subtypeLevel_eq_self hN hσ hG hfree₁ hn₁
      hη₁)

/-- **Reduction in stages at zero by a closed normal subgroup.** Let `G` act properly on `(M, σ)`,
with `σ` nondegenerate and a coadjoint-equivariant moment map `μ`, let the closed normal subgroup
`N` act freely on the level `μ_N⁻¹(0)` of `μ_N = μ ∘ dι`, and let `G` act freely on `μ⁻¹(0)`.
Consider the three reduced spaces at `0`, with their orbit projections:

* the first stage `π₁ : μ_N⁻¹(0) → Q₁ = μ_N⁻¹(0) / N`, with a form `η₁` such that
  `π₁^* η₁ = i₁^* σ` and a coadjoint-equivariant moment map `μ₁` of the residual action of
  `G ⧸ N` with `μ₁ [z] ∘ dπ = μ z`;
* the second stage `π₂ : μ₁⁻¹(0) → Q₂ = μ₁⁻¹(0) / (G ⧸ N)`, with a form `η₂` such that
  `π₂^* η₂ = i₂^* η₁`;
* the direct reduction `π : μ⁻¹(0) → Q = μ⁻¹(0) / G`, with a form `η` such that `π^* η = i^* σ`.

Then there is a diffeomorphism `Φ : Q → Q₂` with `Φ [z] = [[z]]` and `Φ^* η₂ = η`. For the
reduced symplectic forms at each stage it is a symplectomorphism. -/
theorem exists_diffeomorph_quotientMk_eq_and_mpullback_eq_subtypeLevel [ProperSMul G M]
    (hμ : σ.IsEquivariantMomentMap μ) (hσ : σ.IsNondegenerate) :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).chartedSpace
    haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).lieGroup
    haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).contMDiffSMul
      (I'' := I') (M := M)
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hN
    haveI := Subgroup.lieGroup_quotientOfIsClosed (I := I) hN
    ∀ (hfree₁ : ∀ x, (μ x).comp (N.subtype.groupLieAlgebraMap 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup
        (I := I) N).toSubmodule) I).toLinearMap = 0 → MulAction.stabilizer N x = ⊥)
      (hn₁ : finrank ℝ E' - finrank ℝ (GroupLieAlgebra 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I)
          N).toSubmodule) N) = n₁)
      (hfree : ∀ x, μ x = 0 → MulAction.stabilizer G x = ⊥)
      (hn : finrank ℝ E' - finrank ℝ (GroupLieAlgebra I G) = n)
      (d : Lie.EmbeddedLieSubgroupData I ((Lie.coadjointRepresentation ℝ I G).stabilizer 0) F),
      haveI : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
      haveI hreg₁ := (hμ.comp_subtype_ofIsClosed
        hN).forall_differential_surjective_of_stabilizer_eq_bot hσ hfree₁
      haveI hreg := hμ.forall_differential_surjective_of_stabilizer_eq_bot hσ hfree
      letI := (hμ.comp_subtype_ofIsClosed hN).levelSubMulActionChartedSpace 0 hreg₁ hn₁
      letI := hμ.subtypeLevelMulAction hN
      haveI := (hμ.comp_subtype_ofIsClosed hN).isManifold_levelSubMulAction hreg₁ hn₁
      haveI : IsManifold 𝓘(ℝ, Fin n₁ → ℝ) 1 ((hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) :=
        .of_le (n := ∞) ENat.LEInfty.out
      haveI := hμ.contMDiffSMul_subtypeLevelMulAction hN hreg₁ hn₁
      haveI := hμ.properSMul_subtypeLevelMulAction hN
      haveI : IsClosed (N : Set G) := hN
      haveI := hμ.isCancelSMul_subtypeLevelMulAction hN hfree₁
      letI := Subgroup.orbitRelQuotientChartedSpaceOfIsClosed I 𝓘(ℝ, Fin n₁ → ℝ)
        ((hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN
      haveI := Subgroup.isManifold_orbitRelQuotientOfIsClosed (I := I)
        (I' := 𝓘(ℝ, Fin n₁ → ℝ)) (M := (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN
      haveI : IsManifold 𝓘(ℝ, ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup (I := I)
          N).toSubmodule (Fin n₁ → ℝ)) 1
          (MulAction.orbitRel.Quotient N ((hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0)) :=
        .of_le (n := ∞) ENat.LEInfty.out
      haveI := Subgroup.contMDiffSMul_orbitRelQuotientOfIsClosed (I := I)
        (I' := 𝓘(ℝ, Fin n₁ → ℝ)) (M := (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN
      haveI := hμ.properSMul_quotientGroup_subtypeLevel hN
      letI := hμ.levelSubMulActionChartedSpace 0 hreg hn
      haveI := hμ.isManifold_levelSubMulAction hreg hn
      haveI : IsManifold 𝓘(ℝ, Fin n → ℝ) 1 (hμ.levelSubMulAction 0) :=
        .of_le (n := ∞) ENat.LEInfty.out
      haveI := hμ.isCancelSMul_levelSubMulAction hfree
      letI := hμ.orbitRelQuotientChartedSpace 0 hreg hn d
      haveI := hμ.isManifold_orbitRelQuotient hreg hn d
      haveI : IsManifold 𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ)) 1
          (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ I G).stabilizer 0)
            (hμ.levelSubMulAction 0)) :=
        .of_le (n := ∞) ENat.LEInfty.out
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
            (G ⧸ N)).stabilizer 0) F₂),
        haveI hreg₂ :=
          (hμ.forall_differential_surjective_iff_quotient_subtypeLevel hN hσ hfree₁ hn₁ h₁ hμ₁).1
            hreg
        letI := h₁.levelSubMulActionChartedSpace 0 hreg₂ hn₂
        haveI := h₁.isCancelSMul_levelSubMulAction
          (hμ.stabilizer_quotient_eq_bot_of_stabilizer_eq_bot hN hμ₁ hfree)
        letI := h₁.orbitRelQuotientChartedSpace 0 hreg₂ hn₂ d₂
        haveI := h₁.isManifold_levelSubMulAction hreg₂ hn₂
        haveI : IsManifold 𝓘(ℝ, Fin n₂ → ℝ) 1 (h₁.levelSubMulAction 0) :=
          .of_le (n := ∞) ENat.LEInfty.out
        haveI := h₁.isManifold_orbitRelQuotient hreg₂ hn₂ d₂
        haveI : IsManifold 𝓘(ℝ, ProperSMul.QuotientModelSpace F₂ (Fin n₂ → ℝ)) 1
            (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ
              𝓘(ℝ, Subgroup.QuotientModelSpace I N) (G ⧸ N)).stabilizer 0)
                (h₁.levelSubMulAction 0)) :=
          .of_le (n := ∞) ENat.LEInfty.out
        ∀ {η₂ : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace F₂ (Fin n₂ → ℝ))
            (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ
              𝓘(ℝ, Subgroup.QuotientModelSpace I N) (G ⧸ N)).stabilizer 0)
                (h₁.levelSubMulAction 0))}
          {η : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ))
            (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ I G).stabilizer 0)
              (hμ.levelSubMulAction 0))},
          SmoothForm.mpullback _ (Subgroup.isSubmersion_orbitRelQuotientMkOfIsClosed (I := I)
              (I' := 𝓘(ℝ, Fin n₁ → ℝ))
              (M := (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN).contMDiff η₁ =
            SmoothForm.mpullback Subtype.val ((hμ.comp_subtype_ofIsClosed
              hN).isSmoothEmbedding_coe_levelSubMulAction hreg₁ hn₁).contMDiff σ →
          SmoothForm.mpullback _
              (h₁.isSubmersion_quotientMk_levelSubMulAction hreg₂ hn₂ d₂).contMDiff η₂ =
            SmoothForm.mpullback Subtype.val
              (h₁.isSmoothEmbedding_coe_levelSubMulAction hreg₂ hn₂).contMDiff η₁ →
          SmoothForm.mpullback _ (hμ.isSubmersion_quotientMk_levelSubMulAction hreg hn d).contMDiff
              η =
            SmoothForm.mpullback Subtype.val
              (hμ.isSmoothEmbedding_coe_levelSubMulAction hreg hn).contMDiff σ →
          ∃ Φ : MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ I G).stabilizer 0)
                (hμ.levelSubMulAction 0) ≃ₘ⟮𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ)),
                  𝓘(ℝ, ProperSMul.QuotientModelSpace F₂ (Fin n₂ → ℝ))⟯
              MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ
                𝓘(ℝ, Subgroup.QuotientModelSpace I N) (G ⧸ N)).stabilizer 0)
                  (h₁.levelSubMulAction 0),
            (∀ (z : hμ.levelSubMulAction 0)
              (z₁ : (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0)
              (y : h₁.levelSubMulAction 0),
              (z₁ : M) = z → (y : MulAction.orbitRel.Quotient N
                ((hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0)) = Quotient.mk _ z₁ →
                Φ (Quotient.mk _ z) = Quotient.mk _ y) ∧
            SmoothForm.mpullback Φ Φ.contMDiff η₂ = η := by
  -- Install the instances of the statement.
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let dN := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN
  let _ := dN.chartedSpace
  have := dN.lieGroup
  have := dN.contMDiffSMul (I'' := I') (M := M)
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hN
  have := Subgroup.lieGroup_quotientOfIsClosed (I := I) hN
  intro hfree₁ hn₁ hfree hn d
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  have hreg₁ := (hμ.comp_subtype_ofIsClosed hN).forall_differential_surjective_of_stabilizer_eq_bot
    hσ hfree₁
  let _ := (hμ.comp_subtype_ofIsClosed hN).levelSubMulActionChartedSpace 0 hreg₁ hn₁
  let _ := hμ.subtypeLevelMulAction hN
  have := (hμ.comp_subtype_ofIsClosed hN).isManifold_levelSubMulAction hreg₁ hn₁
  have := hμ.contMDiffSMul_subtypeLevelMulAction hN hreg₁ hn₁
  have := hμ.properSMul_subtypeLevelMulAction hN
  have : IsClosed (N : Set G) := hN
  have := hμ.isCancelSMul_subtypeLevelMulAction hN hfree₁
  let _ := Subgroup.orbitRelQuotientChartedSpaceOfIsClosed I 𝓘(ℝ, Fin n₁ → ℝ)
    ((hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN
  have := Subgroup.isManifold_orbitRelQuotientOfIsClosed (I := I)
    (I' := 𝓘(ℝ, Fin n₁ → ℝ)) (M := (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN
  have := Subgroup.contMDiffSMul_orbitRelQuotientOfIsClosed (I := I)
    (I' := 𝓘(ℝ, Fin n₁ → ℝ)) (M := (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN
  have := hμ.properSMul_quotientGroup_subtypeLevel hN
  have hreg := hμ.forall_differential_surjective_of_stabilizer_eq_bot hσ hfree
  let _ := hμ.levelSubMulActionChartedSpace 0 hreg hn
  have := hμ.isManifold_levelSubMulAction hreg hn
  have := hμ.isCancelSMul_levelSubMulAction hfree
  let _ := hμ.orbitRelQuotientChartedSpace 0 hreg hn d
  have := hμ.isManifold_orbitRelQuotient hreg hn d
  intro η₁ μ₁ h₁ hμ₁ hn₂ d₂
  have hreg₂ := (hμ.forall_differential_surjective_iff_quotient_subtypeLevel hN hσ hfree₁ hn₁ h₁
    hμ₁).1 hreg
  let _ := h₁.levelSubMulActionChartedSpace 0 hreg₂ hn₂
  have := h₁.isCancelSMul_levelSubMulAction
    (hμ.stabilizer_quotient_eq_bot_of_stabilizer_eq_bot hN hμ₁ hfree)
  let _ := h₁.orbitRelQuotientChartedSpace 0 hreg₂ hn₂ d₂
  have := h₁.isManifold_levelSubMulAction hreg₂ hn₂
  have := h₁.isManifold_orbitRelQuotient hreg₂ hn₂ d₂
  intro η₂ η hη₁ hη₂ hη
  -- Reduction in stages for arbitrary presentations, applied to the three orbit projections: by
  -- `N`, whose fibres are the `N`-orbits, and by the coadjoint stabilizers of `0` in `G ⧸ N` and
  -- in `G`, whose fibres are the orbits of these groups.
  exact hμ.exists_diffeomorph_apply_eq_and_mpullback_eq_of_ker_le_range
    (dN.contMDiff_subtypeVal.mdifferentiableAt (by simp)) (fun _ _ ↦ rfl)
    (QuotientGroup.mk'_surjective N) (Subgroup.surjective_groupLieAlgebraMap_mk' hN)
    (Subgroup.ker_groupLieAlgebraMap_mk' hN _).le hreg₁ hn₁ hn h₁ hreg₂ hn₂
    Quotient.mk_surjective (hμ.quotientMk_eq_quotientMk_iff_subtypeLevel hN)
    (hμ.quotientMk_eq_smul_quotientMk_subtypeLevel hN) hμ₁ Quotient.mk_surjective
    h₁.quotientMk_eq_quotientMk_iff_levelSubMulAction Quotient.mk_surjective
    hμ.quotientMk_eq_quotientMk_iff_levelSubMulAction
    (Subgroup.isSubmersion_orbitRelQuotientMkOfIsClosed (I := I) (I' := 𝓘(ℝ, Fin n₁ → ℝ))
      (M := (hμ.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN)
    (h₁.isSubmersion_quotientMk_levelSubMulAction hreg₂ hn₂ d₂)
    (hμ.isSubmersion_quotientMk_levelSubMulAction hreg hn d) hη₁ hη₂ hη

end TauCeti.SmoothTwoForm.IsEquivariantMomentMap
