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
(`NormalSecondStageData.exists_diffeomorph_quotientMk_eq_and_mpullback_eq_subtypeLevel`) compares
the direct reduction `μ⁻¹(0) / G` with the reduction first by `N` at zero and then by `G ⧸ N` at
zero. This file extends it to a value `c ∈ 𝔤*` fixed by the coadjoint action, which need not be
zero.

Write `c = -ν` with `ν` coadjoint-fixed. Then `μ + ν` is again a coadjoint-equivariant moment map
(`IsEquivariantMomentMap.add_const`), with `(μ + ν)⁻¹(0) = μ⁻¹(c)`, and its restriction to `𝔫` is
`μ_N + ν|_𝔫`, so that the first stage is the level `μ_N⁻¹(c|_𝔫)`. Since `c` is fixed by every
`g ∈ G`, its coadjoint stabilizer is all of `G`, as is that of `0`.

**Reduction in stages at a coadjoint-fixed value** compares the direct reduction
`Q = μ⁻¹(c) / G_c` (with reduced form `η` satisfying `π^* η = i^* σ`) and the two-stage reduction
`Q₂ = μ₁⁻¹(0) / (G ⧸ N)` of the shifted map `μ + ν` (with `π₁^* η₁ = i₁^* σ` on the first stage
`Q₁ = (μ_N + ν|_𝔫)⁻¹(0) / N` and `π₂^* η₂ = i₂^* η₁` on the second stage). It provides a
diffeomorphism `Φ : Q → Q₂` with `Φ [z] = [[z]]` and `Φ^* η₂ = η`
(`NormalFirstStageData.exists_diffeomorph_quotientMk_eq_and_mpullback_eq_subtypeLevel_add_const`).
This identifies the direct reduction at `c` with the reduction at zero of `μ + ν` via the
diffeomorphism `(μ + ν)⁻¹(0) / G_0 ≃ μ⁻¹(c) / G_c` induced by the identity of `M`
(`IsEquivariantMomentMap.addConstOrbitRelQuotientDiffeomorph`), and compares the latter with the
two-stage reduction at zero of `μ + ν`.

All declarations are in the namespace
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap` (specifically its sub-namespace
`NormalFirstStageData`).

## References

* J. E. Marsden, G. Misiołek, J.-P. Ortega, M. Perlmutter and Tudor Ratiu, *Hamiltonian Reduction
  by Stages*, Lecture Notes in Mathematics 1913, Springer, 2007, Chapter 5 (reduction by stages for
  a normal subgroup).
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Lecture 24 (reduction in stages).
-/

public section

noncomputable section

open Module Function
open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm.IsEquivariantMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

section FixedValue

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M] [ProperSMul G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {ν c : Module.Dual ℝ (GroupLieAlgebra I G)}
  {N : Subgroup G} [N.Normal] {n₁ n₂ n : ℕ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]

/-- **Reduction in stages at a coadjoint-fixed value.** Let `ν ∈ 𝔤*` be coadjoint-fixed with
`c + ν = 0`, let `S₁` package the first-stage reduction of the shifted moment map `μ + ν` at `0`,
and let `D` package the direct reduction of `μ` at `c` (so `G` acts freely on `(μ + ν)⁻¹(0)` as
well). Given a first-stage form `η₁` with `π₁^* η₁ = i₁^* σ` and residual moment map `μ₁`
assembling the second stage `S₂`, together with forms `η₂` on `S₂.ReducedSpace` with
`π₂^* η₂ = i₂^* η₁` and `η` on `D.ReducedSpace` with `π^* η = i^* σ`, there is a diffeomorphism
`Φ : D.ReducedSpace → S₂.ReducedSpace` with `Φ [z] = [[z]]` and `Φ^* η₂ = η`. -/
theorem
    NormalFirstStageData.exists_diffeomorph_quotientMk_eq_and_mpullback_eq_subtypeLevel_add_const
    (S₁ : NormalFirstStageData I I' σ (fun x ↦ μ x + ν) N n₁)
    (D : DirectReductionData I I' σ μ c n F)
    (hν : ∀ g : G, Lie.coadjointRepresentation ℝ I G g ν = ν) (hc : c + ν = 0)
    (η₁ : SmoothTwoForm 𝓘(ℝ, S₁.QuotModel) S₁.ReducedSpace)
    (hη₁ : SmoothForm.mpullback S₁.proj S₁.isSubmersion_proj.contMDiff η₁ =
      SmoothForm.mpullback S₁.incl S₁.isSmoothEmbedding_incl.contMDiff σ)
    (μ₁ : S₁.ReducedSpace →
      Module.Dual ℝ (GroupLieAlgebra 𝓘(ℝ, Subgroup.QuotientModelSpace I N) S₁.GroupQuot))
    (h₁ : η₁.IsEquivariantMomentMap μ₁)
    (hμ₁ :
      letI : T2Space G := I.t2Space_of_lieGroup ∞
      letI := Subgroup.quotientChartedSpaceOfIsClosed I S₁.hN
      haveI := Subgroup.lieGroup_quotientOfIsClosed (I := I) S₁.hN
      ∀ z : S₁.Level, (μ₁ (S₁.proj z)).comp ((QuotientGroup.mk' N).groupLieAlgebraMap I
        𝓘(ℝ, Subgroup.QuotientModelSpace I N)).toLinearMap = μ (S₁.incl z) + ν)
    (hn₂ : finrank ℝ S₁.QuotModel -
      finrank ℝ (GroupLieAlgebra 𝓘(ℝ, Subgroup.QuotientModelSpace I N) S₁.GroupQuot) = n₂)
    (d₂ : Lie.EmbeddedLieSubgroupData 𝓘(ℝ, Subgroup.QuotientModelSpace I N)
      ((Lie.coadjointRepresentation ℝ 𝓘(ℝ, Subgroup.QuotientModelSpace I N)
        S₁.GroupQuot).stabilizer 0) F₂) :
    let S₂ : NormalSecondStageData S₁ n₂ F₂ :=
      { hfree := fun x hx ↦ D.hfree x (add_right_cancel (hx.trans hc.symm))
        η₁, hη₁, μ₁, h₁, hμ₁, hn₂, d₂ }
    ∀ {η₂ : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace F₂ (Fin n₂ → ℝ)) S₂.ReducedSpace}
      {η : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ)) D.ReducedSpace},
      SmoothForm.mpullback S₂.proj S₂.isSubmersion_proj.contMDiff η₂ =
        SmoothForm.mpullback S₂.incl S₂.isSmoothEmbedding_incl.contMDiff η₁ →
      SmoothForm.mpullback D.proj D.isSubmersion_proj.contMDiff η =
        SmoothForm.mpullback D.incl D.isSmoothEmbedding_incl.contMDiff σ →
      ∃ Φ : D.ReducedSpace ≃ₘ⟮𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ)),
              𝓘(ℝ, ProperSMul.QuotientModelSpace F₂ (Fin n₂ → ℝ))⟯ S₂.ReducedSpace,
        (∀ (z : D.Level) (z₁ : S₁.Level) (y : S₂.Level),
          S₁.incl z₁ = D.incl z → S₂.incl y = S₁.proj z₁ → Φ (D.proj z) = S₂.proj y) ∧
        SmoothForm.mpullback Φ Φ.contMDiff η₂ = η := by
  intro S₂ η₂ η hη₂ hη
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  have hstab : (Lie.coadjointRepresentation ℝ I G).stabilizer 0 =
      (Lie.coadjointRepresentation ℝ I G).stabilizer c :=
    hc ▸ Representation.stabilizer_add_of_forall hν c
  let d₀ : Lie.EmbeddedLieSubgroupData I ((Lie.coadjointRepresentation ℝ I G).stabilizer 0) F :=
    hstab ▸ D.d
  let D₀ : DirectReductionData I I' σ (fun x ↦ μ x + ν) 0 n F :=
    { hμ := D.hμ.add_const hν
      hσ := D.hσ
      hfree := S₂.hfree
      hn := D.hn
      d := d₀ }
  have : IsCancelSMul ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
      (D.hμ.levelSubMulAction c) := D.instIsCancelSMulLevel
  have : IsCancelSMul ((Lie.coadjointRepresentation ℝ I G).stabilizer 0)
      (D₀.hμ.levelSubMulAction 0) := D₀.instIsCancelSMulLevel
  let Φ₁ : D₀.ReducedSpace ≃ₘ⟮𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ)),
      𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ))⟯ D.ReducedSpace :=
    D.hμ.addConstOrbitRelQuotientDiffeomorph hν hc D.forall_differential_surjective
      D₀.forall_differential_surjective D.hn D.d d₀
  have hη₀ : SmoothForm.mpullback D₀.proj D₀.isSubmersion_proj.contMDiff
      (SmoothForm.mpullback Φ₁ Φ₁.contMDiff η) =
      SmoothForm.mpullback D₀.incl D₀.isSmoothEmbedding_incl.contMDiff σ :=
    D.hμ.mpullback_quotientMk_mpullback_addConstOrbitRelQuotientDiffeomorph hν hc
      D.forall_differential_surjective D₀.forall_differential_surjective D.hn D.d d₀ η hη
  obtain ⟨Φ₂, hΦ₂, hΦ₂η⟩ :=
    S₂.exists_diffeomorph_quotientMk_eq_and_mpullback_eq_subtypeLevel D₀ hη₂ hη₀
  refine ⟨Φ₁.symm.trans Φ₂, fun z z₁ y hz₁ hy ↦ ?_,
    (SmoothForm.mpullback_trans Φ₁.symm Φ₂ η₂).trans
      ((congrArg (SmoothForm.mpullback Φ₁.symm Φ₁.symm.contMDiff) hΦ₂η).trans
        (SmoothForm.mpullback_symm_mpullback Φ₁ η))⟩
  let w : D₀.Level := D₀.mkLevel (D.incl z) ((congrArg (· + ν) (D.incl_mem z)).trans hc)
  have hw : Φ₁ (D₀.proj w) = D.proj z :=
    D.hμ.addConstOrbitRelQuotientDiffeomorph_mk hν hc D.forall_differential_surjective
      D₀.forall_differential_surjective D.hn D.d d₀ w z (D₀.incl_mkLevel _ _)
  rw [Diffeomorph.coe_trans, Function.comp_apply, ← hw, Diffeomorph.symm_apply_apply]
  exact hΦ₂ w z₁ y (hz₁.trans (D₀.incl_mkLevel _ _).symm) hy

end FixedValue

end TauCeti.SmoothTwoForm.IsEquivariantMomentMap
