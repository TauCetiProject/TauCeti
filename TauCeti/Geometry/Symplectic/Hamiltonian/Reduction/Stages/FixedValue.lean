/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Stages.ReducedSpace
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Transport

import TauCeti.RepresentationTheory.Stabilizer
-- Elaboration performance: the statements below are about smooth forms on manifolds with long
-- instance-laden presentations, and checking that two such form types agree needs the bodies of
-- `smoothBundleForms` and `SmoothForm.mpullback`. Without them the proofs take many minutes.
import all TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import all TauCeti.Geometry.Manifold.DifferentialForm.Smooth

/-!
# Reduction in stages at a coadjoint-fixed value

Let a Lie group `G` act smoothly and properly on a symplectic manifold `(M, σ)` with a
coadjoint-equivariant moment map `μ : M → 𝔤*`, and let `N` be a closed normal subgroup of `G`.
Reduction in stages at zero
(`IsEquivariantMomentMap.exists_diffeomorph_quotientMk_eq_and_mpullback_eq_subtypeLevel`) compares
the direct reduction `μ⁻¹(0) / G` with the reduction first by `N` at zero and then by `G ⧸ N` at
zero. This file extends it to a value `c ∈ 𝔤*` fixed by the coadjoint action, which need not be
zero.

Write `c = -ν` with `ν` coadjoint-fixed. Then `μ + ν` is again a coadjoint-equivariant moment map
(`IsEquivariantMomentMap.add_const`), with `(μ + ν)⁻¹(0) = μ⁻¹(c)`, and its restriction to `𝔫` is
`μ_N + ν|_𝔫`, so that the first stage is the level `μ_N⁻¹(c|_𝔫)`. Since `c` is fixed by every
`g ∈ G`, its coadjoint stabilizer is all of `G`, as is that of `0`. The reduced spaces are:

* the **first stage** `Q₁ = μ_N⁻¹(c|_𝔫) / N`, the reduction of `μ + ν` by `N` at zero, with a
  form `η₁` such that `π₁^* η₁ = i₁^* σ` and a coadjoint-equivariant moment map `μ₁` of the residual
  action of `G ⧸ N` with `μ₁ [z] ∘ dπ = μ z + ν`;
* the **second stage** `Q₂ = μ₁⁻¹(0) / (G ⧸ N)`, with a form `η₂` such that `π₂^* η₂ = i₂^* η₁`;
* the **direct reduction** `Q = μ⁻¹(c) / G_c` of `μ` at `c`, with a form `η` such that
  `π^* η = i^* σ`.

**Reduction in stages at a coadjoint-fixed value** says that there is a diffeomorphism
`Φ : Q → Q₂` with `Φ [z] = [[z]]` and `Φ^* η₂ = η`
(`IsEquivariantMomentMap.exists_diffeomorph_quotientMk_eq_and_mpullback_eq_subtypeLevel_add_const`).
The residual value is zero. The proof composes reduction in stages at zero for `μ + ν` with the
diffeomorphism `(μ + ν)⁻¹(0) / G_0 ≃ μ⁻¹(c) / G_c` induced by the identity of `M`
(`IsEquivariantMomentMap.addConstOrbitRelQuotientDiffeomorph`), along which the reduced form of `μ`
at `c` pulls back to a reduced form of `μ + ν` at zero
(`IsEquivariantMomentMap.mpullback_quotientMk_mpullback_addConstOrbitRelQuotientDiffeomorph`).

For a value that is not coadjoint-fixed, `μ + ν` is not equivariant, and the first stage is not
preserved by `G`; that case goes through the shifting construction instead.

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
  {ν c : Module.Dual ℝ (GroupLieAlgebra I G)}
  {N : Subgroup G} [N.Normal] {n₁ n₂ n : ℕ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]

variable (hN : IsClosed (N : Set G))

/-- **Reduction in stages at a coadjoint-fixed value.** Let `G` act properly on `(M, σ)`, with `σ`
nondegenerate and a coadjoint-equivariant moment map `μ`, let `ν ∈ 𝔤*` be fixed by the coadjoint
action and `c = -ν`, so that `c + ν = 0`. Let the closed normal subgroup `N` act freely on the
level `μ_N⁻¹(c|_𝔫)` of `μ_N = μ ∘ dι`, which is the zero level of `(μ + ν) ∘ dι`, and let `G` act
freely on `μ⁻¹(c)`. Consider the three reduced spaces, with their orbit projections:

* the first stage `π₁ : μ_N⁻¹(c|_𝔫) → Q₁ = μ_N⁻¹(c|_𝔫) / N`, with a form `η₁` such that
  `π₁^* η₁ = i₁^* σ` and a coadjoint-equivariant moment map `μ₁` of the residual action of
  `G ⧸ N` with `μ₁ [z] ∘ dπ = μ z + ν`;
* the second stage `π₂ : μ₁⁻¹(0) → Q₂ = μ₁⁻¹(0) / (G ⧸ N)`, with a form `η₂` such that
  `π₂^* η₂ = i₂^* η₁`;
* the direct reduction `π : μ⁻¹(c) → Q = μ⁻¹(c) / G_c`, with a form `η` such that `π^* η = i^* σ`.

Then there is a diffeomorphism `Φ : Q → Q₂` with `Φ [z] = [[z]]` and `Φ^* η₂ = η`. For the
reduced symplectic forms at each stage it is a symplectomorphism. -/
theorem exists_diffeomorph_quotientMk_eq_and_mpullback_eq_subtypeLevel_add_const
    [ProperSMul G M] (hμ : σ.IsEquivariantMomentMap μ) (hσ : σ.IsNondegenerate)
    (hν : ∀ g : G, Lie.coadjointRepresentation ℝ I G g ν = ν) (hc : c + ν = 0) :
    haveI hμν := hμ.add_const hν
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).chartedSpace
    haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).lieGroup
    haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).contMDiffSMul
      (I'' := I') (M := M)
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hN
    haveI := Subgroup.lieGroup_quotientOfIsClosed (I := I) hN
    ∀ (hfree₁ : ∀ x, (μ x + ν).comp (N.subtype.groupLieAlgebraMap 𝓘(ℝ,
        (Lie.lieSubalgebraOfSubgroup (I := I) N).toSubmodule) I).toLinearMap = 0 →
          MulAction.stabilizer N x = ⊥)
      (hn₁ : finrank ℝ E' - finrank ℝ (GroupLieAlgebra 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I)
          N).toSubmodule) N) = n₁)
      (hfree : ∀ x, μ x = c → MulAction.stabilizer G x = ⊥)
      (hn : finrank ℝ E' - finrank ℝ (GroupLieAlgebra I G) = n)
      (d : Lie.EmbeddedLieSubgroupData I ((Lie.coadjointRepresentation ℝ I G).stabilizer c) F),
      haveI : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
      haveI hfreeν : ∀ x, μ x + ν = 0 → MulAction.stabilizer G x = ⊥ :=
        fun x hx ↦ hfree x (add_right_cancel (hx.trans hc.symm))
      haveI hreg₁ := (hμν.comp_subtype_ofIsClosed
        hN).forall_differential_surjective_of_stabilizer_eq_bot hσ hfree₁
      haveI hreg := hμ.forall_differential_surjective_of_stabilizer_eq_bot hσ hfree
      letI := (hμν.comp_subtype_ofIsClosed hN).levelSubMulActionChartedSpace 0 hreg₁ hn₁
      letI := hμν.subtypeLevelMulAction hN
      haveI := (hμν.comp_subtype_ofIsClosed hN).isManifold_levelSubMulAction hreg₁ hn₁
      haveI : IsManifold 𝓘(ℝ, Fin n₁ → ℝ) 1
          ((hμν.comp_subtype_ofIsClosed hN).levelSubMulAction 0) :=
        .of_le (n := ∞) ENat.LEInfty.out
      haveI := hμν.contMDiffSMul_subtypeLevelMulAction hN hreg₁ hn₁
      haveI := hμν.properSMul_subtypeLevelMulAction hN
      haveI : IsClosed (N : Set G) := hN
      haveI := hμν.isCancelSMul_subtypeLevelMulAction hN hfree₁
      letI := Subgroup.orbitRelQuotientChartedSpaceOfIsClosed I 𝓘(ℝ, Fin n₁ → ℝ)
        ((hμν.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN
      haveI := Subgroup.isManifold_orbitRelQuotientOfIsClosed (I := I)
        (I' := 𝓘(ℝ, Fin n₁ → ℝ)) (M := (hμν.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN
      haveI : IsManifold 𝓘(ℝ, ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup (I := I)
          N).toSubmodule (Fin n₁ → ℝ)) 1
          (MulAction.orbitRel.Quotient N ((hμν.comp_subtype_ofIsClosed hN).levelSubMulAction 0)) :=
        .of_le (n := ∞) ENat.LEInfty.out
      haveI := Subgroup.contMDiffSMul_orbitRelQuotientOfIsClosed (I := I)
        (I' := 𝓘(ℝ, Fin n₁ → ℝ)) (M := (hμν.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN
      haveI := hμν.properSMul_quotientGroup_subtypeLevel hN
      letI := hμ.levelSubMulActionChartedSpace c hreg hn
      haveI := hμ.isManifold_levelSubMulAction hreg hn
      haveI : IsManifold 𝓘(ℝ, Fin n → ℝ) 1 (hμ.levelSubMulAction c) :=
        .of_le (n := ∞) ENat.LEInfty.out
      haveI := hμ.isCancelSMul_levelSubMulAction hfree
      letI := hμ.orbitRelQuotientChartedSpace c hreg hn d
      haveI := hμ.isManifold_orbitRelQuotient hreg hn d
      haveI : IsManifold 𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ)) 1
          (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
            (hμ.levelSubMulAction c)) :=
        .of_le (n := ∞) ENat.LEInfty.out
      ∀ {η₁ : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup
          (I := I) N).toSubmodule (Fin n₁ → ℝ)) (MulAction.orbitRel.Quotient N
              ((hμν.comp_subtype_ofIsClosed hN).levelSubMulAction 0))}
        {μ₁ : MulAction.orbitRel.Quotient N ((hμν.comp_subtype_ofIsClosed hN).levelSubMulAction 0) →
          Module.Dual ℝ (GroupLieAlgebra 𝓘(ℝ, Subgroup.QuotientModelSpace I N) (G ⧸ N))}
        (h₁ : η₁.IsEquivariantMomentMap μ₁)
        (hμ₁ : ∀ z, (μ₁ (Quotient.mk _ z)).comp ((QuotientGroup.mk' N).groupLieAlgebraMap I
            𝓘(ℝ, Subgroup.QuotientModelSpace I N)).toLinearMap = μ z + ν)
        (hn₂ : finrank ℝ (ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup (I := I)
            N).toSubmodule (Fin n₁ → ℝ)) -
          finrank ℝ (GroupLieAlgebra 𝓘(ℝ, Subgroup.QuotientModelSpace I N) (G ⧸ N)) = n₂)
        (d₂ : Lie.EmbeddedLieSubgroupData 𝓘(ℝ, Subgroup.QuotientModelSpace I N)
          ((Lie.coadjointRepresentation ℝ 𝓘(ℝ, Subgroup.QuotientModelSpace I N)
            (G ⧸ N)).stabilizer 0) F₂),
        haveI hreg₂ :=
          (hμν.forall_differential_surjective_iff_quotient_subtypeLevel hN hσ hfree₁ hn₁ h₁
            hμ₁).1 (hμν.forall_differential_surjective_of_stabilizer_eq_bot hσ hfreeν)
        letI := h₁.levelSubMulActionChartedSpace 0 hreg₂ hn₂
        haveI := h₁.isCancelSMul_levelSubMulAction
          (hμν.stabilizer_quotient_eq_bot_of_stabilizer_eq_bot hN hμ₁ hfreeν)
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
            (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
              (hμ.levelSubMulAction c))},
          SmoothForm.mpullback _ (Subgroup.isSubmersion_orbitRelQuotientMkOfIsClosed (I := I)
              (I' := 𝓘(ℝ, Fin n₁ → ℝ))
              (M := (hμν.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN).contMDiff η₁ =
            SmoothForm.mpullback Subtype.val ((hμν.comp_subtype_ofIsClosed
              hN).isSmoothEmbedding_coe_levelSubMulAction hreg₁ hn₁).contMDiff σ →
          SmoothForm.mpullback _
              (h₁.isSubmersion_quotientMk_levelSubMulAction hreg₂ hn₂ d₂).contMDiff η₂ =
            SmoothForm.mpullback Subtype.val
              (h₁.isSmoothEmbedding_coe_levelSubMulAction hreg₂ hn₂).contMDiff η₁ →
          SmoothForm.mpullback _ (hμ.isSubmersion_quotientMk_levelSubMulAction hreg hn d).contMDiff
              η =
            SmoothForm.mpullback Subtype.val
              (hμ.isSmoothEmbedding_coe_levelSubMulAction hreg hn).contMDiff σ →
          ∃ Φ : MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
                (hμ.levelSubMulAction c) ≃ₘ⟮𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ)),
                  𝓘(ℝ, ProperSMul.QuotientModelSpace F₂ (Fin n₂ → ℝ))⟯
              MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ
                𝓘(ℝ, Subgroup.QuotientModelSpace I N) (G ⧸ N)).stabilizer 0)
                  (h₁.levelSubMulAction 0),
            (∀ (z : hμ.levelSubMulAction c)
              (z₁ : (hμν.comp_subtype_ofIsClosed hN).levelSubMulAction 0)
              (y : h₁.levelSubMulAction 0),
              (z₁ : M) = z → (y : MulAction.orbitRel.Quotient N
                ((hμν.comp_subtype_ofIsClosed hN).levelSubMulAction 0)) = Quotient.mk _ z₁ →
                Φ (Quotient.mk _ z) = Quotient.mk _ y) ∧
            SmoothForm.mpullback Φ Φ.contMDiff η₂ = η := by
  have hμν := hμ.add_const hν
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
  have hfreeν : ∀ x, μ x + ν = 0 → MulAction.stabilizer G x = ⊥ :=
    fun x hx ↦ hfree x (add_right_cancel (hx.trans hc.symm))
  have hreg := hμ.forall_differential_surjective_of_stabilizer_eq_bot hσ hfree
  let _ := hμ.levelSubMulActionChartedSpace c hreg hn
  have := hμ.isManifold_levelSubMulAction hreg hn
  have : IsManifold 𝓘(ℝ, Fin n → ℝ) 1 (hμ.levelSubMulAction c) := .of_le (n := ∞) ENat.LEInfty.out
  have := hμ.isCancelSMul_levelSubMulAction hfree
  let _ := hμ.orbitRelQuotientChartedSpace c hreg hn d
  have := hμ.isManifold_orbitRelQuotient hreg hn d
  have : IsManifold 𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ)) 1
      (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
        (hμ.levelSubMulAction c)) :=
    .of_le (n := ∞) ENat.LEInfty.out
  have hreg₁ := (hμν.comp_subtype_ofIsClosed
    hN).forall_differential_surjective_of_stabilizer_eq_bot hσ hfree₁
  let _ := (hμν.comp_subtype_ofIsClosed hN).levelSubMulActionChartedSpace 0 hreg₁ hn₁
  let _ := hμν.subtypeLevelMulAction hN
  have := (hμν.comp_subtype_ofIsClosed hN).isManifold_levelSubMulAction hreg₁ hn₁
  have : IsManifold 𝓘(ℝ, Fin n₁ → ℝ) 1 ((hμν.comp_subtype_ofIsClosed hN).levelSubMulAction 0) :=
    .of_le (n := ∞) ENat.LEInfty.out
  have := hμν.contMDiffSMul_subtypeLevelMulAction hN hreg₁ hn₁
  have := hμν.properSMul_subtypeLevelMulAction hN
  have : IsClosed (N : Set G) := hN
  have := hμν.isCancelSMul_subtypeLevelMulAction hN hfree₁
  let _ := Subgroup.orbitRelQuotientChartedSpaceOfIsClosed I 𝓘(ℝ, Fin n₁ → ℝ)
    ((hμν.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN
  have := Subgroup.isManifold_orbitRelQuotientOfIsClosed (I := I)
    (I' := 𝓘(ℝ, Fin n₁ → ℝ)) (M := (hμν.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN
  have : IsManifold 𝓘(ℝ, ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup (I := I)
      N).toSubmodule (Fin n₁ → ℝ)) 1
      (MulAction.orbitRel.Quotient N ((hμν.comp_subtype_ofIsClosed hN).levelSubMulAction 0)) :=
    .of_le (n := ∞) ENat.LEInfty.out
  have := Subgroup.contMDiffSMul_orbitRelQuotientOfIsClosed (I := I)
    (I' := 𝓘(ℝ, Fin n₁ → ℝ)) (M := (hμν.comp_subtype_ofIsClosed hN).levelSubMulAction 0) hN
  have := hμν.properSMul_quotientGroup_subtypeLevel hN
  intro η₁ μ₁ h₁ hμ₁ hn₂ d₂
  have hregν := hμν.forall_differential_surjective_of_stabilizer_eq_bot hσ hfreeν
  have hreg₂ := (hμν.forall_differential_surjective_iff_quotient_subtypeLevel hN hσ hfree₁ hn₁ h₁
    hμ₁).1 hregν
  let _ := h₁.levelSubMulActionChartedSpace 0 hreg₂ hn₂
  have := h₁.isCancelSMul_levelSubMulAction
    (hμν.stabilizer_quotient_eq_bot_of_stabilizer_eq_bot hN hμ₁ hfreeν)
  let _ := h₁.orbitRelQuotientChartedSpace 0 hreg₂ hn₂ d₂
  have := h₁.isManifold_levelSubMulAction hreg₂ hn₂
  have : IsManifold 𝓘(ℝ, Fin n₂ → ℝ) 1 (h₁.levelSubMulAction 0) := .of_le (n := ∞) ENat.LEInfty.out
  have := h₁.isManifold_orbitRelQuotient hreg₂ hn₂ d₂
  have : IsManifold 𝓘(ℝ, ProperSMul.QuotientModelSpace F₂ (Fin n₂ → ℝ)) 1
      (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ
        𝓘(ℝ, Subgroup.QuotientModelSpace I N) (G ⧸ N)).stabilizer 0) (h₁.levelSubMulAction 0)) :=
    .of_le (n := ∞) ENat.LEInfty.out
  intro η₂ η hη₁ hη₂ hη
  -- The reduced space of `μ` at `c` is the reduced space of `μ + ν` at `0`, through the identity
  -- of `M`. As `ν` is coadjoint-fixed, `0 = c + ν` and `c` have the same stabilizer.
  have hstab : (Lie.coadjointRepresentation ℝ I G).stabilizer 0 =
      (Lie.coadjointRepresentation ℝ I G).stabilizer c :=
    hc ▸ Representation.stabilizer_add_of_forall hν c
  let d₀ : Lie.EmbeddedLieSubgroupData I ((Lie.coadjointRepresentation ℝ I G).stabilizer 0) F :=
    hstab ▸ d
  let _ := hμν.levelSubMulActionChartedSpace 0 hregν hn
  have := hμν.isManifold_levelSubMulAction hregν hn
  have : IsManifold 𝓘(ℝ, Fin n → ℝ) 1 (hμν.levelSubMulAction 0) := .of_le (n := ∞) ENat.LEInfty.out
  have := hμν.isCancelSMul_levelSubMulAction hfreeν
  let _ := hμν.orbitRelQuotientChartedSpace 0 hregν hn d₀
  have := hμν.isManifold_orbitRelQuotient hregν hn d₀
  have : IsManifold 𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ)) 1
      (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ I G).stabilizer 0)
        (hμν.levelSubMulAction 0)) :=
    .of_le (n := ∞) ENat.LEInfty.out
  let Φ₁ := hμ.addConstOrbitRelQuotientDiffeomorph hν hc hreg hregν hn d d₀
  -- Reduction in stages at zero for `μ + ν`, with the direct reduced form `Φ₁^* η`. The forms
  -- are passed explicitly: inferring them from the pullback equations is expensive unification.
  obtain ⟨Φ₂, hΦ₂, hΦ₂η⟩ := hμν.exists_diffeomorph_quotientMk_eq_and_mpullback_eq_subtypeLevel hN
    hσ hfree₁ hn₁ hfreeν hn d₀ h₁ hμ₁ hn₂ d₂ (η₂ := η₂)
    (η := SmoothForm.mpullback _ Φ₁.contMDiff η) hη₁ hη₂
    (hμ.mpullback_quotientMk_mpullback_addConstOrbitRelQuotientDiffeomorph hν hc hreg hregν hn d d₀
      η hη)
  refine ⟨Φ₁.symm.trans Φ₂, fun z z₁ y hz₁ hy ↦ ?_,
    (SmoothForm.mpullback_trans Φ₁.symm Φ₂ η₂).trans
      ((congrArg (SmoothForm.mpullback Φ₁.symm Φ₁.symm.contMDiff) hΦ₂η).trans
        (SmoothForm.mpullback_symm_mpullback Φ₁ η))⟩
  -- `Φ₁` sends the orbit of `z`, as a point of `(μ + ν)⁻¹(0)`, to the orbit of `z`.
  let w : hμν.levelSubMulAction 0 :=
    ⟨z, hμν.mem_levelSubMulAction.2
      ((congrArg (· + ν) (hμ.mem_levelSubMulAction.1 z.property)).trans hc)⟩
  have hw : Φ₁ (Quotient.mk (MulAction.orbitRel _ _) w) = Quotient.mk (MulAction.orbitRel _ _) z :=
    hμ.addConstOrbitRelQuotientDiffeomorph_mk hν hc hreg hregν hn d d₀ w z rfl
  rw [Diffeomorph.coe_trans, Function.comp_apply, ← hw, Diffeomorph.symm_apply_apply]
  exact hΦ₂ w z₁ y hz₁ hy

end TauCeti.SmoothTwoForm.IsEquivariantMomentMap
