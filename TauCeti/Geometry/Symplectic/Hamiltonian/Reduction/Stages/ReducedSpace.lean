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

To avoid repeating the manifold, chart, and action setup in every statement and proof, the three
stage setups are packaged in `NormalFirstStageData`, `NormalSecondStageData`, and
`DirectReductionData`, each exposing its level and quotient manifolds with their canonical
instances.

The level `μ₁⁻¹(0)` is regular
(`IsEquivariantMomentMap.forall_differential_surjective_iff_quotient_subtypeLevel`), `G ⧸ N` acts
properly on `Q₁` (`IsEquivariantMomentMap.properSMul_quotientGroup_subtypeLevel`) and freely on
`μ₁⁻¹(0)` (`IsEquivariantMomentMap.stabilizer_quotient_eq_bot_of_stabilizer_eq_bot`), and if `G`
preserves `σ`, then `G ⧸ N` preserves every form `η₁` on `Q₁` with `π₁^* η₁ = i₁^* σ`
(`NormalFirstStageData.mpullback_smul_orbitRelQuotient_subtypeLevel_eq_self`). So the second
stage is itself a Marsden–Weinstein–Meyer reduction: for a symplectic `η₁`, such as the
first-stage reduced form, it carries a unique symplectic form `η₂` with `π₂^* η₂ = i₂^* η₁`
(`NormalSecondStageData.existsUnique_isSymplectic_mpullback_quotientMk_quotient_subtypeLevel`).

**Reduction in stages at zero** says that the two-stage reduction is the direct one: there is a
diffeomorphism `Φ : Q → Q₂` with `Φ [z] = [[z]]` pulling `η₂` back to the reduced form `η` of the
direct reduction
(`NormalSecondStageData.exists_diffeomorph_quotientMk_eq_and_mpullback_eq_subtypeLevel`).

All declarations are in the namespace `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`.

## References

* J. E. Marsden, G. Misiołek, J.-P. Ortega, M. Perlmutter and Tudor Ratiu, *Hamiltonian Reduction
  by Stages*, Lecture Notes in Mathematics 1913, Springer, 2007, Chapter 5 (reduction by stages for
  a normal subgroup).
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Lecture 24 (reduction in stages).
-/

public section

noncomputable section

open Manifold Module Function
open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm.IsEquivariantMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

section StageData

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M] [ProperSMul G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {c : Module.Dual ℝ (GroupLieAlgebra I G)}
  {N : Subgroup G} [N.Normal] {n₁ n₂ n : ℕ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]

/-- Bundled data for the direct Marsden–Weinstein–Meyer reduction `μ⁻¹(c) / G_c`. -/
structure DirectReductionData
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    (I' : ModelWithCorners ℝ E' H') [I'.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
    [MulAction G M] [ContMDiffSMul I I' ∞ G M] [ProperSMul G M]
    (σ : SmoothTwoForm I' M) (μ : M → Module.Dual ℝ (GroupLieAlgebra I G))
    (c : Module.Dual ℝ (GroupLieAlgebra I G)) (n : ℕ) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] where
  /-- `μ` is a coadjoint-equivariant moment map for `σ`. -/
  hμ : σ.IsEquivariantMomentMap μ
  /-- The 2-form `σ` is nondegenerate. -/
  hσ : σ.IsNondegenerate
  /-- `G` acts freely on the level `μ⁻¹(c)`. -/
  hfree : ∀ x, μ x = c → MulAction.stabilizer G x = ⊥
  /-- Codimension count `dim M - dim G = n` giving the dimension of `μ⁻¹(c)`. -/
  hn : finrank ℝ E' - finrank ℝ (GroupLieAlgebra I G) = n
  /-- The coadjoint stabilizer `G_c` as an embedded Lie subgroup. -/
  d : Lie.EmbeddedLieSubgroupData I ((Lie.coadjointRepresentation ℝ I G).stabilizer c) F

namespace DirectReductionData

/-- Every point of the level `μ⁻¹(c)` is regular because `G` acts freely on `μ⁻¹(c)`. -/
theorem forall_differential_surjective (D : DirectReductionData I I' σ μ c n F) :
    ∀ x, μ x = c → Surjective (D.hμ.differential x) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  exact D.hμ.forall_differential_surjective_of_stabilizer_eq_bot D.hσ D.hfree

/-- The regular level `μ⁻¹(c)`. -/
@[expose] def Level (D : DirectReductionData I I' σ μ c n F) : Type _ :=
  D.hμ.levelSubMulAction c

/-- The direct reduced space `μ⁻¹(c) / G_c`. -/
@[expose] def ReducedSpace (D : DirectReductionData I I' σ μ c n F) : Type _ :=
  MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
    (D.hμ.levelSubMulAction c)

@[reducible] instance instTopLevel
    (D : DirectReductionData I I' σ μ c n F) : TopologicalSpace D.Level :=
  inferInstanceAs (TopologicalSpace (D.hμ.levelSubMulAction c))

@[reducible] instance instChartedLevel (D : DirectReductionData I I' σ μ c n F) :
    ChartedSpace (Fin n → ℝ) D.Level := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  exact D.hμ.levelSubMulActionChartedSpace c D.forall_differential_surjective D.hn

instance instManifoldLevel (D : DirectReductionData I I' σ μ c n F) :
    IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ D.Level := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  exact D.hμ.isManifold_levelSubMulAction D.forall_differential_surjective D.hn

@[reducible] instance instTopReducedSpace
    (D : DirectReductionData I I' σ μ c n F) : TopologicalSpace D.ReducedSpace :=
  inferInstanceAs (TopologicalSpace (MulAction.orbitRel.Quotient
    ((Lie.coadjointRepresentation ℝ I G).stabilizer c) (D.hμ.levelSubMulAction c)))

@[reducible] instance instChartedReducedSpace (D : DirectReductionData I I' σ μ c n F) :
    ChartedSpace (ProperSMul.QuotientModelSpace F (Fin n → ℝ)) D.ReducedSpace := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  have := D.hμ.isCancelSMul_levelSubMulAction D.hfree
  exact D.hμ.orbitRelQuotientChartedSpace c D.forall_differential_surjective D.hn D.d

instance instManifoldReducedSpace (D : DirectReductionData I I' σ μ c n F) :
    IsManifold 𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ)) ∞ D.ReducedSpace := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  have := D.hμ.isCancelSMul_levelSubMulAction D.hfree
  exact D.hμ.isManifold_orbitRelQuotient D.forall_differential_surjective D.hn D.d

/-- The orbit projection `μ⁻¹(c) → μ⁻¹(c) / G_c`. -/
@[expose] def proj (D : DirectReductionData I I' σ μ c n F) : D.Level → D.ReducedSpace :=
  Quotient.mk (MulAction.orbitRel ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
    (D.hμ.levelSubMulAction c))

/-- The inclusion `μ⁻¹(c) → M`. -/
@[expose] def incl (D : DirectReductionData I I' σ μ c n F) : D.Level → M :=
  Subtype.val

/-- Construct a point of the level `D.Level` from `x : M` with `μ x = c`. -/
def mkLevel (D : DirectReductionData I I' σ μ c n F) (x : M) (hx : μ x = c) : D.Level :=
  ⟨x, D.hμ.mem_levelSubMulAction.2 hx⟩

/-- Every point of `D.Level` satisfies `μ (D.incl z) = c`. -/
theorem incl_mem (D : DirectReductionData I I' σ μ c n F) (z : D.Level) : μ (D.incl z) = c :=
  D.hμ.mem_levelSubMulAction.1 z.property

/-- The inclusion of `D.mkLevel x hx` is `x`. -/
@[simp] theorem incl_mkLevel (D : DirectReductionData I I' σ μ c n F) (x : M) (hx : μ x = c) :
    D.incl (D.mkLevel x hx) = x := by
  rfl

/-- The inclusion `D.incl : D.Level → M` is injective. -/
theorem incl_injective (D : DirectReductionData I I' σ μ c n F) : Injective D.incl :=
  Subtype.val_injective

/-- The orbit projection `D.proj : D.Level → D.ReducedSpace` is surjective. -/
theorem proj_surjective (D : DirectReductionData I I' σ μ c n F) : Surjective D.proj :=
  Quotient.mk_surjective

/-- Two points of `D.Level` have the same image in `D.ReducedSpace` iff they lie in the same
`G`-orbit. -/
theorem proj_eq_proj_iff (D : DirectReductionData I I' σ μ c n F) (z z' : D.Level) :
    D.proj z = D.proj z' ↔ ∃ g : G, g • D.incl z' = D.incl z :=
  D.hμ.quotientMk_eq_quotientMk_iff_levelSubMulAction z z'

/-- The orbit projection `D.proj : D.Level → D.ReducedSpace` is a smooth submersion. -/
theorem isSubmersion_proj (D : DirectReductionData I I' σ μ c n F) :
    IsSubmersion 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ)) ∞ D.proj := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  have := D.hμ.isCancelSMul_levelSubMulAction D.hfree
  exact D.hμ.isSubmersion_quotientMk_levelSubMulAction D.forall_differential_surjective D.hn D.d

/-- The inclusion `D.incl : D.Level → M` is a smooth embedding. -/
theorem isSmoothEmbedding_incl (D : DirectReductionData I I' σ μ c n F) :
    IsSmoothEmbedding 𝓘(ℝ, Fin n → ℝ) I' ∞ D.incl := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  exact D.hμ.isSmoothEmbedding_coe_levelSubMulAction D.forall_differential_surjective D.hn

end DirectReductionData

/-- Bundled data for the first-stage reduction `Q₁ = μ_N⁻¹(0) / N` by a closed normal subgroup `N`
of `G`. -/
structure NormalFirstStageData
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    (I' : ModelWithCorners ℝ E' H') [I'.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
    [MulAction G M] [ContMDiffSMul I I' ∞ G M] [ProperSMul G M]
    (σ : SmoothTwoForm I' M) (μ : M → Module.Dual ℝ (GroupLieAlgebra I G))
    (N : Subgroup G) [N.Normal] (n₁ : ℕ) where
  /-- The normal subgroup `N` is closed in `G`. -/
  hN : IsClosed (N : Set G)
  /-- `μ` is a coadjoint-equivariant moment map for `σ`. -/
  hμ : σ.IsEquivariantMomentMap μ
  /-- The 2-form `σ` is nondegenerate. -/
  hσ : σ.IsNondegenerate
  /-- `N` acts freely on the first-stage level `μ_N⁻¹(0)`. -/
  hfree₁ :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).chartedSpace
    haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).lieGroup
    ∀ x, (μ x).comp (N.subtype.groupLieAlgebraMap 𝓘(ℝ,
      (Lie.lieSubalgebraOfSubgroup (I := I) N).toSubmodule) I).toLinearMap = 0 →
        MulAction.stabilizer N x = ⊥
  /-- Codimension count `dim M - dim N = n₁` giving the dimension of `μ_N⁻¹(0)`. -/
  hn₁ :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).chartedSpace
    haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hN).lieGroup
    finrank ℝ E' - finrank ℝ (GroupLieAlgebra 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I)
      N).toSubmodule) N) = n₁

namespace NormalFirstStageData

/-- Every point of the first-stage level `μ_N⁻¹(0)` is regular because `N` acts freely on it. -/
theorem forall_differential_surjective (S : NormalFirstStageData I I' σ μ N n₁) :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) S.hN).chartedSpace
    haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) S.hN).lieGroup
    haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) S.hN).contMDiffSMul
      (I'' := I') (M := M)
    ∀ x, (μ x).comp (N.subtype.groupLieAlgebraMap 𝓘(ℝ,
      (Lie.lieSubalgebraOfSubgroup (I := I) N).toSubmodule) I).toLinearMap = 0 →
        Surjective ((S.hμ.comp_subtype_ofIsClosed S.hN).differential x) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) S.hN).chartedSpace
  have := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) S.hN).lieGroup
  have := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) S.hN).contMDiffSMul (I'' := I') (M := M)
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  exact (S.hμ.comp_subtype_ofIsClosed S.hN).forall_differential_surjective_of_stabilizer_eq_bot
    S.hσ S.hfree₁

/-- The quotient Lie group `G ⧸ N`. -/
@[expose] def GroupQuot (_S : NormalFirstStageData I I' σ μ N n₁) : Type _ :=
  G ⧸ N

@[reducible] instance instGroupGroupQuot
    (S : NormalFirstStageData I I' σ μ N n₁) : Group S.GroupQuot :=
  inferInstanceAs (Group (G ⧸ N))

@[reducible] instance instTopGroupQuot (S : NormalFirstStageData I I' σ μ N n₁) :
    TopologicalSpace S.GroupQuot :=
  inferInstanceAs (TopologicalSpace (G ⧸ N))

@[reducible] instance instChartedGroupQuot (S : NormalFirstStageData I I' σ μ N n₁) :
    ChartedSpace (Subgroup.QuotientModelSpace I N) S.GroupQuot := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  exact Subgroup.quotientChartedSpaceOfIsClosed I S.hN

instance instLieGroupGroupQuot (S : NormalFirstStageData I I' σ μ N n₁) :
    LieGroup 𝓘(ℝ, Subgroup.QuotientModelSpace I N) ∞ S.GroupQuot := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  exact Subgroup.lieGroup_quotientOfIsClosed (I := I) S.hN

/-- The model space of the first-stage reduced space `Q₁`. -/
@[expose] def QuotModel (_S : NormalFirstStageData I I' σ μ N n₁) : Type _ :=
  letI : T2Space G := I.t2Space_of_lieGroup ∞
  ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup (I := I) N).toSubmodule (Fin n₁ → ℝ)

@[reducible] instance instNormedAddCommGroupQuotModel (S : NormalFirstStageData I I' σ μ N n₁) :
    NormedAddCommGroup S.QuotModel := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  exact inferInstanceAs (NormedAddCommGroup
    (ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup (I := I) N).toSubmodule
      (Fin n₁ → ℝ)))

@[reducible] instance instNormedSpaceQuotModel (S : NormalFirstStageData I I' σ μ N n₁) :
    NormedSpace ℝ S.QuotModel := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  exact inferInstanceAs (NormedSpace ℝ
    (ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup (I := I) N).toSubmodule
      (Fin n₁ → ℝ)))

instance instFiniteDimensionalQuotModel (S : NormalFirstStageData I I' σ μ N n₁) :
    FiniteDimensional ℝ S.QuotModel := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  exact inferInstanceAs (FiniteDimensional ℝ
    (ProperSMul.QuotientModelSpace (Lie.lieSubalgebraOfSubgroup (I := I) N).toSubmodule
      (Fin n₁ → ℝ)))

/-- The first-stage level `μ_N⁻¹(0)`. -/
@[expose] def Level (S : NormalFirstStageData I I' σ μ N n₁) : Type _ :=
  letI : T2Space G := I.t2Space_of_lieGroup ∞
  letI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) S.hN).chartedSpace
  haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) S.hN).lieGroup
  haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) S.hN).contMDiffSMul
    (I'' := I') (M := M)
  (S.hμ.comp_subtype_ofIsClosed S.hN).levelSubMulAction 0

@[reducible] instance instTopLevel
    (S : NormalFirstStageData I I' σ μ N n₁) : TopologicalSpace S.Level := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) S.hN).chartedSpace
  have := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) S.hN).lieGroup
  have := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) S.hN).contMDiffSMul (I'' := I') (M := M)
  exact inferInstanceAs
    (TopologicalSpace ((S.hμ.comp_subtype_ofIsClosed S.hN).levelSubMulAction 0))

@[reducible] instance instMulActionGLevel
    (S : NormalFirstStageData I I' σ μ N n₁) : MulAction G S.Level := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) S.hN).chartedSpace
  have := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) S.hN).lieGroup
  have := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) S.hN).contMDiffSMul (I'' := I') (M := M)
  exact S.hμ.subtypeLevelMulAction S.hN

@[reducible] instance instChartedLevel (S : NormalFirstStageData I I' σ μ N n₁) :
    ChartedSpace (Fin n₁ → ℝ) S.Level := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) S.hN).chartedSpace
  have := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) S.hN).lieGroup
  have := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) S.hN).contMDiffSMul (I'' := I') (M := M)
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  exact (S.hμ.comp_subtype_ofIsClosed S.hN).levelSubMulActionChartedSpace 0
    S.forall_differential_surjective S.hn₁

instance instManifoldLevel (S : NormalFirstStageData I I' σ μ N n₁) :
    IsManifold 𝓘(ℝ, Fin n₁ → ℝ) ∞ S.Level := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) S.hN).chartedSpace
  have := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) S.hN).lieGroup
  have := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) S.hN).contMDiffSMul (I'' := I') (M := M)
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  exact (S.hμ.comp_subtype_ofIsClosed S.hN).isManifold_levelSubMulAction
    S.forall_differential_surjective S.hn₁

instance instContMDiffSMulLevel (S : NormalFirstStageData I I' σ μ N n₁) :
    ContMDiffSMul I 𝓘(ℝ, Fin n₁ → ℝ) ∞ G S.Level := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) S.hN).chartedSpace
  have := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) S.hN).lieGroup
  have := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) S.hN).contMDiffSMul (I'' := I') (M := M)
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  exact S.hμ.contMDiffSMul_subtypeLevelMulAction S.hN S.forall_differential_surjective S.hn₁

instance instProperSMulLevel (S : NormalFirstStageData I I' σ μ N n₁) :
    ProperSMul G S.Level := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) S.hN).chartedSpace
  have := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) S.hN).lieGroup
  have := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) S.hN).contMDiffSMul (I'' := I') (M := M)
  exact S.hμ.properSMul_subtypeLevelMulAction S.hN

instance instIsCancelSMulLevel (S : NormalFirstStageData I I' σ μ N n₁) :
    IsCancelSMul N S.Level := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) S.hN).chartedSpace
  have := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) S.hN).lieGroup
  have := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) S.hN).contMDiffSMul (I'' := I') (M := M)
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  exact S.hμ.isCancelSMul_subtypeLevelMulAction S.hN S.hfree₁

/-- The first-stage reduced space `Q₁ = μ_N⁻¹(0) / N`. -/
@[expose] def ReducedSpace (S : NormalFirstStageData I I' σ μ N n₁) : Type _ :=
  MulAction.orbitRel.Quotient N S.Level

@[reducible] instance instTopReducedSpace
    (S : NormalFirstStageData I I' σ μ N n₁) : TopologicalSpace S.ReducedSpace :=
  inferInstanceAs (TopologicalSpace (MulAction.orbitRel.Quotient N S.Level))

@[reducible] instance instMulActionReducedSpace (S : NormalFirstStageData I I' σ μ N n₁) :
    MulAction S.GroupQuot S.ReducedSpace :=
  inferInstanceAs (MulAction (G ⧸ N) (MulAction.orbitRel.Quotient N S.Level))

@[reducible] instance instChartedReducedSpace (S : NormalFirstStageData I I' σ μ N n₁) :
    ChartedSpace S.QuotModel S.ReducedSpace := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsClosed (N : Set G) := S.hN
  exact Subgroup.orbitRelQuotientChartedSpaceOfIsClosed I 𝓘(ℝ, Fin n₁ → ℝ) S.Level S.hN

instance instManifoldReducedSpace (S : NormalFirstStageData I I' σ μ N n₁) :
    IsManifold 𝓘(ℝ, S.QuotModel) ∞ S.ReducedSpace := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsClosed (N : Set G) := S.hN
  exact Subgroup.isManifold_orbitRelQuotientOfIsClosed (I := I) (I' := 𝓘(ℝ, Fin n₁ → ℝ))
    (M := S.Level) S.hN

instance instContMDiffSMulReducedSpace (S : NormalFirstStageData I I' σ μ N n₁) :
    ContMDiffSMul 𝓘(ℝ, Subgroup.QuotientModelSpace I N) 𝓘(ℝ, S.QuotModel) ∞
      S.GroupQuot S.ReducedSpace := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsClosed (N : Set G) := S.hN
  exact Subgroup.contMDiffSMul_orbitRelQuotientOfIsClosed (I := I) (I' := 𝓘(ℝ, Fin n₁ → ℝ))
    (M := S.Level) S.hN

instance instProperSMulReducedSpace (S : NormalFirstStageData I I' σ μ N n₁) :
    ProperSMul S.GroupQuot S.ReducedSpace := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) S.hN).chartedSpace
  have := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) S.hN).lieGroup
  have := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) S.hN).contMDiffSMul (I'' := I') (M := M)
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  exact S.hμ.properSMul_quotientGroup_subtypeLevel S.hN

/-- The orbit projection `μ_N⁻¹(0) → Q₁`. -/
@[expose] def proj (S : NormalFirstStageData I I' σ μ N n₁) : S.Level → S.ReducedSpace :=
  Quotient.mk (MulAction.orbitRel N S.Level)

/-- The inclusion `μ_N⁻¹(0) → M`. -/
@[expose] def incl (S : NormalFirstStageData I I' σ μ N n₁) : S.Level → M :=
  Subtype.val

/-- Construct a point of the first-stage level `S.Level` from `x : M` with `μ_N x = 0`. -/
def mkLevel (S : NormalFirstStageData I I' σ μ N n₁) (x : M)
    (hx :
      letI : T2Space G := I.t2Space_of_lieGroup ∞
      letI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) S.hN).chartedSpace
      haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) S.hN).lieGroup
      (μ x).comp (N.subtype.groupLieAlgebraMap 𝓘(ℝ,
        (Lie.lieSubalgebraOfSubgroup (I := I) N).toSubmodule) I).toLinearMap = 0) :
    S.Level := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) S.hN).chartedSpace
  have := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) S.hN).lieGroup
  have := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) S.hN).contMDiffSMul (I'' := I') (M := M)
  exact ⟨x, (S.hμ.comp_subtype_ofIsClosed S.hN).mem_levelSubMulAction.2 hx⟩

/-- Every point of `S.Level` satisfies `μ_N (S.incl z) = 0`. -/
theorem incl_mem (S : NormalFirstStageData I I' σ μ N n₁) (z : S.Level) :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) S.hN).chartedSpace
    haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) S.hN).lieGroup
    (μ (S.incl z)).comp (N.subtype.groupLieAlgebraMap 𝓘(ℝ,
      (Lie.lieSubalgebraOfSubgroup (I := I) N).toSubmodule) I).toLinearMap = 0 := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) S.hN).chartedSpace
  have := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) S.hN).lieGroup
  have := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) S.hN).contMDiffSMul (I'' := I') (M := M)
  exact (S.hμ.comp_subtype_ofIsClosed S.hN).mem_levelSubMulAction.1 z.property

/-- The inclusion of `S.mkLevel x hx` is `x`. -/
@[simp] theorem incl_mkLevel (S : NormalFirstStageData I I' σ μ N n₁) (x : M)
    (hx :
      letI : T2Space G := I.t2Space_of_lieGroup ∞
      letI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) S.hN).chartedSpace
      haveI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) S.hN).lieGroup
      (μ x).comp (N.subtype.groupLieAlgebraMap 𝓘(ℝ,
        (Lie.lieSubalgebraOfSubgroup (I := I) N).toSubmodule) I).toLinearMap = 0) :
    S.incl (S.mkLevel x hx) = x := by
  rfl

/-- The inclusion `S.incl : S.Level → M` is injective. -/
theorem incl_injective (S : NormalFirstStageData I I' σ μ N n₁) : Injective S.incl :=
  Subtype.val_injective

/-- The orbit projection `S.proj : S.Level → S.ReducedSpace` is surjective. -/
theorem proj_surjective (S : NormalFirstStageData I I' σ μ N n₁) : Surjective S.proj :=
  Quotient.mk_surjective

/-- Two points of `S.Level` have the same image in `S.ReducedSpace` iff they lie in the same
`N`-orbit. -/
theorem proj_eq_proj_iff (S : NormalFirstStageData I I' σ μ N n₁) (z z' : S.Level) :
    S.proj z = S.proj z' ↔ ∃ k : N, k • S.incl z' = S.incl z := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) S.hN).chartedSpace
  have := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) S.hN).lieGroup
  have := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) S.hN).contMDiffSMul (I'' := I') (M := M)
  exact S.hμ.quotientMk_eq_quotientMk_iff_subtypeLevel S.hN z z'

/-- The orbit projection `S.proj : S.Level → S.ReducedSpace` is a smooth submersion. -/
theorem isSubmersion_proj (S : NormalFirstStageData I I' σ μ N n₁) :
    IsSubmersion 𝓘(ℝ, Fin n₁ → ℝ) 𝓘(ℝ, S.QuotModel) ∞ S.proj := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsClosed (N : Set G) := S.hN
  exact Subgroup.isSubmersion_orbitRelQuotientMkOfIsClosed (I := I) (I' := 𝓘(ℝ, Fin n₁ → ℝ))
    (M := S.Level) S.hN

/-- The inclusion `S.incl : S.Level → M` is a smooth embedding. -/
theorem isSmoothEmbedding_incl (S : NormalFirstStageData I I' σ μ N n₁) :
    IsSmoothEmbedding 𝓘(ℝ, Fin n₁ → ℝ) I' ∞ S.incl := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) S.hN).chartedSpace
  have := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) S.hN).lieGroup
  have := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) S.hN).contMDiffSMul (I'' := I') (M := M)
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  exact (S.hμ.comp_subtype_ofIsClosed S.hN).isSmoothEmbedding_coe_levelSubMulAction
    S.forall_differential_surjective S.hn₁

/-- **The residual action preserves the first-stage form.** If `G` acts on `M` preserving `σ`,
then the quotient group `G ⧸ N` preserves every form `η₁` on the first-stage space
`μ_N⁻¹(0) / N` with `π₁^* η₁ = i₁^* σ`, such as the first-stage reduced form. -/
theorem mpullback_smul_orbitRelQuotient_subtypeLevel_eq_self
    (S : NormalFirstStageData I I' σ μ N n₁)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    {η₁ : SmoothTwoForm 𝓘(ℝ, S.QuotModel) S.ReducedSpace}
    (hη₁ : SmoothForm.mpullback S.proj S.isSubmersion_proj.contMDiff η₁ =
      SmoothForm.mpullback S.incl S.isSmoothEmbedding_incl.contMDiff σ)
    (r : S.GroupQuot) :
    SmoothForm.mpullback (fun q : S.ReducedSpace ↦ r • q)
      (ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, Subgroup.QuotientModelSpace I N)) r)
        η₁ = η₁ := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) S.hN
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.contMDiffSMul (I'' := I') (M := M)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N r
  have hπ₁ := S.isSubmersion_proj
  have hi := S.isSmoothEmbedding_incl.contMDiff
  have hg := ContMDiffSMul.contMDiff_const_smul (I := I) (I' := 𝓘(ℝ, Fin n₁ → ℝ)) (n := ∞)
    (M := S.Level) g
  refine SmoothForm.mpullback_eq_of_mpullback_eq hi _ hi _ hη₁ hη₁ S.proj_surjective
    (fun z ↦ hπ₁.surjective_mfderiv (by simp) z) hg ?_ _
    (funext fun z ↦ (S.hμ.quotientMk_eq_smul_quotientMk_subtypeLevel S.hN g z (g • z)
      (S.hμ.coe_smul_subtypeLevelMulAction S.hN g z)).symm)
  rw [SmoothForm.mpullback_mpullback_of_comp_eq hg hi hi
    (ContMDiffSMul.contMDiff_const_smul (I := I) g)
    (funext fun z ↦ S.hμ.coe_smul_subtypeLevelMulAction S.hN g z), hG g]

end NormalFirstStageData

/-- Bundled data for the second stage `Q₂ = μ₁⁻¹(0) / (G ⧸ N)` on top of `S₁`. -/
structure NormalSecondStageData
    (S₁ : NormalFirstStageData I I' σ μ N n₁) (n₂ : ℕ) (F₂ : Type*)
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂] where
  /-- `G` acts freely on the full level `μ⁻¹(0)`. -/
  hfree : ∀ x, μ x = 0 → MulAction.stabilizer G x = ⊥
  /-- A 2-form on `S₁.ReducedSpace` with `π₁^* η₁ = i₁^* σ` carrying the residual moment map
  `μ₁`, such as the first-stage reduced symplectic form. -/
  η₁ : SmoothTwoForm 𝓘(ℝ, S₁.QuotModel) S₁.ReducedSpace
  /-- Compatibility of `η₁` with `σ` on the first-stage level: `π₁^* η₁ = i₁^* σ`. -/
  hη₁ : SmoothForm.mpullback S₁.proj S₁.isSubmersion_proj.contMDiff η₁ =
    SmoothForm.mpullback S₁.incl S₁.isSmoothEmbedding_incl.contMDiff σ
  /-- The residual moment map for `G ⧸ N` on the first-stage space. -/
  μ₁ : S₁.ReducedSpace →
    Module.Dual ℝ (GroupLieAlgebra 𝓘(ℝ, Subgroup.QuotientModelSpace I N) S₁.GroupQuot)
  /-- `μ₁` is a coadjoint-equivariant moment map for `η₁`. -/
  h₁ : η₁.IsEquivariantMomentMap μ₁
  /-- Compatibility `μ₁ [z] ∘ dπ = μ z` along the first-stage projection. -/
  hμ₁ :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := Subgroup.quotientChartedSpaceOfIsClosed I S₁.hN
    haveI := Subgroup.lieGroup_quotientOfIsClosed (I := I) S₁.hN
    ∀ z : S₁.Level, (μ₁ (S₁.proj z)).comp ((QuotientGroup.mk' N).groupLieAlgebraMap I
      𝓘(ℝ, Subgroup.QuotientModelSpace I N)).toLinearMap = μ (S₁.incl z)
  /-- Codimension count `dim Q₁ - dim (G ⧸ N) = n₂` giving the dimension of `μ₁⁻¹(0)`. -/
  hn₂ : finrank ℝ S₁.QuotModel -
    finrank ℝ (GroupLieAlgebra 𝓘(ℝ, Subgroup.QuotientModelSpace I N) S₁.GroupQuot) = n₂
  /-- The coadjoint stabilizer of `0` in `G ⧸ N` as an embedded Lie subgroup. -/
  d₂ : Lie.EmbeddedLieSubgroupData 𝓘(ℝ, Subgroup.QuotientModelSpace I N)
    ((Lie.coadjointRepresentation ℝ 𝓘(ℝ, Subgroup.QuotientModelSpace I N)
      S₁.GroupQuot).stabilizer 0) F₂

namespace NormalSecondStageData

variable {S₁ : NormalFirstStageData I I' σ μ N n₁}

/-- Every point of the second-stage level `μ₁⁻¹(0)` is regular because `G` acts freely on
`μ⁻¹(0)`. -/
theorem forall_differential_surjective (S₂ : NormalSecondStageData S₁ n₂ F₂) :
    ∀ x, S₂.μ₁ x = 0 → Surjective (S₂.h₁.differential x) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) S₁.hN).chartedSpace
  have := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) S₁.hN).lieGroup
  have := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) S₁.hN).contMDiffSMul
    (I'' := I') (M := M)
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  exact (S₁.hμ.forall_differential_surjective_iff_quotient_subtypeLevel S₁.hN S₁.hσ S₁.hfree₁
    S₁.hn₁ S₂.h₁ S₂.hμ₁).1
      (S₁.hμ.forall_differential_surjective_of_stabilizer_eq_bot S₁.hσ S₂.hfree)

/-- The second-stage level `μ₁⁻¹(0)`. -/
@[expose] def Level (S₂ : NormalSecondStageData S₁ n₂ F₂) : Type _ :=
  S₂.h₁.levelSubMulAction 0

/-- The second-stage reduced space `Q₂ = μ₁⁻¹(0) / (G ⧸ N)`. -/
@[expose] def ReducedSpace (S₂ : NormalSecondStageData S₁ n₂ F₂) : Type _ :=
  MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ
    𝓘(ℝ, Subgroup.QuotientModelSpace I N) S₁.GroupQuot).stabilizer 0)
      (S₂.h₁.levelSubMulAction 0)

@[reducible] instance instTopLevel
    (S₂ : NormalSecondStageData S₁ n₂ F₂) : TopologicalSpace S₂.Level :=
  inferInstanceAs (TopologicalSpace (S₂.h₁.levelSubMulAction 0))

@[reducible] instance instChartedLevel (S₂ : NormalSecondStageData S₁ n₂ F₂) :
    ChartedSpace (Fin n₂ → ℝ) S₂.Level := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have : T2Space S₁.GroupQuot :=
    ModelWithCorners.t2Space_of_lieGroup 𝓘(ℝ, Subgroup.QuotientModelSpace I N) ∞
  have : T2Space S₁.ReducedSpace := t2Space_of_properSMul_of_t1Group (G := S₁.GroupQuot)
  exact S₂.h₁.levelSubMulActionChartedSpace 0 S₂.forall_differential_surjective S₂.hn₂

instance instManifoldLevel (S₂ : NormalSecondStageData S₁ n₂ F₂) :
    IsManifold 𝓘(ℝ, Fin n₂ → ℝ) ∞ S₂.Level := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have : T2Space S₁.GroupQuot :=
    ModelWithCorners.t2Space_of_lieGroup 𝓘(ℝ, Subgroup.QuotientModelSpace I N) ∞
  have : T2Space S₁.ReducedSpace := t2Space_of_properSMul_of_t1Group (G := S₁.GroupQuot)
  exact S₂.h₁.isManifold_levelSubMulAction S₂.forall_differential_surjective S₂.hn₂

@[reducible] instance instTopReducedSpace
    (S₂ : NormalSecondStageData S₁ n₂ F₂) : TopologicalSpace S₂.ReducedSpace :=
  inferInstanceAs (TopologicalSpace (MulAction.orbitRel.Quotient
    ((Lie.coadjointRepresentation ℝ 𝓘(ℝ, Subgroup.QuotientModelSpace I N)
      S₁.GroupQuot).stabilizer 0) (S₂.h₁.levelSubMulAction 0)))

/-- The coadjoint stabilizer of `0` in `G ⧸ N` acts freely on the second-stage level `μ₁⁻¹(0)`. -/
theorem isCancelSMul_level (S₂ : NormalSecondStageData S₁ n₂ F₂) :
    IsCancelSMul ((Lie.coadjointRepresentation ℝ 𝓘(ℝ, Subgroup.QuotientModelSpace I N)
      S₁.GroupQuot).stabilizer 0) (S₂.h₁.levelSubMulAction 0) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) S₁.hN).chartedSpace
  have := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) S₁.hN).lieGroup
  have := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) S₁.hN).contMDiffSMul
    (I'' := I') (M := M)
  let _ := S₁.hμ.subtypeLevelMulAction S₁.hN
  exact S₂.h₁.isCancelSMul_levelSubMulAction
    (S₁.hμ.stabilizer_quotient_eq_bot_of_stabilizer_eq_bot S₁.hN S₂.hμ₁ S₂.hfree)

@[reducible] instance instChartedReducedSpace (S₂ : NormalSecondStageData S₁ n₂ F₂) :
    ChartedSpace (ProperSMul.QuotientModelSpace F₂ (Fin n₂ → ℝ)) S₂.ReducedSpace := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have : T2Space S₁.GroupQuot :=
    ModelWithCorners.t2Space_of_lieGroup 𝓘(ℝ, Subgroup.QuotientModelSpace I N) ∞
  have : T2Space S₁.ReducedSpace := t2Space_of_properSMul_of_t1Group (G := S₁.GroupQuot)
  have := S₂.isCancelSMul_level
  exact S₂.h₁.orbitRelQuotientChartedSpace 0 S₂.forall_differential_surjective S₂.hn₂ S₂.d₂

instance instManifoldReducedSpace (S₂ : NormalSecondStageData S₁ n₂ F₂) :
    IsManifold 𝓘(ℝ, ProperSMul.QuotientModelSpace F₂ (Fin n₂ → ℝ)) ∞ S₂.ReducedSpace := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have : T2Space S₁.GroupQuot :=
    ModelWithCorners.t2Space_of_lieGroup 𝓘(ℝ, Subgroup.QuotientModelSpace I N) ∞
  have : T2Space S₁.ReducedSpace := t2Space_of_properSMul_of_t1Group (G := S₁.GroupQuot)
  have := S₂.isCancelSMul_level
  exact S₂.h₁.isManifold_orbitRelQuotient S₂.forall_differential_surjective S₂.hn₂ S₂.d₂

/-- The orbit projection `μ₁⁻¹(0) → Q₂`. -/
@[expose] def proj (S₂ : NormalSecondStageData S₁ n₂ F₂) : S₂.Level → S₂.ReducedSpace :=
  Quotient.mk (MulAction.orbitRel ((Lie.coadjointRepresentation ℝ
    𝓘(ℝ, Subgroup.QuotientModelSpace I N) S₁.GroupQuot).stabilizer 0)
      (S₂.h₁.levelSubMulAction 0))

/-- The inclusion `μ₁⁻¹(0) → Q₁`. -/
@[expose] def incl (S₂ : NormalSecondStageData S₁ n₂ F₂) : S₂.Level → S₁.ReducedSpace :=
  Subtype.val

/-- Construct a point of the second-stage level `S₂.Level` from `q : S₁.ReducedSpace` with
`S₂.μ₁ q = 0`. -/
def mkLevel (S₂ : NormalSecondStageData S₁ n₂ F₂) (q : S₁.ReducedSpace) (hq : S₂.μ₁ q = 0) :
    S₂.Level :=
  ⟨q, S₂.h₁.mem_levelSubMulAction.2 hq⟩

/-- Every point of `S₂.Level` satisfies `S₂.μ₁ (S₂.incl y) = 0`. -/
theorem incl_mem (S₂ : NormalSecondStageData S₁ n₂ F₂) (y : S₂.Level) : S₂.μ₁ (S₂.incl y) = 0 :=
  S₂.h₁.mem_levelSubMulAction.1 y.property

/-- The inclusion of `S₂.mkLevel q hq` is `q`. -/
@[simp] theorem incl_mkLevel (S₂ : NormalSecondStageData S₁ n₂ F₂) (q : S₁.ReducedSpace)
    (hq : S₂.μ₁ q = 0) : S₂.incl (S₂.mkLevel q hq) = q := by
  rfl

/-- The inclusion `S₂.incl : S₂.Level → S₁.ReducedSpace` is injective. -/
theorem incl_injective (S₂ : NormalSecondStageData S₁ n₂ F₂) : Injective S₂.incl :=
  Subtype.val_injective

/-- The orbit projection `S₂.proj : S₂.Level → S₂.ReducedSpace` is surjective. -/
theorem proj_surjective (S₂ : NormalSecondStageData S₁ n₂ F₂) : Surjective S₂.proj :=
  Quotient.mk_surjective

/-- Two points of `S₂.Level` have the same image in `S₂.ReducedSpace` iff they lie in the same
`(G ⧸ N)`-orbit. -/
theorem proj_eq_proj_iff (S₂ : NormalSecondStageData S₁ n₂ F₂) (y y' : S₂.Level) :
    S₂.proj y = S₂.proj y' ↔ ∃ r : S₁.GroupQuot, r • S₂.incl y' = S₂.incl y :=
  S₂.h₁.quotientMk_eq_quotientMk_iff_levelSubMulAction y y'

/-- The orbit projection `S₂.proj : S₂.Level → S₂.ReducedSpace` is a smooth submersion. -/
theorem isSubmersion_proj (S₂ : NormalSecondStageData S₁ n₂ F₂) :
    IsSubmersion 𝓘(ℝ, Fin n₂ → ℝ) 𝓘(ℝ, ProperSMul.QuotientModelSpace F₂ (Fin n₂ → ℝ)) ∞
      S₂.proj := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have : T2Space S₁.GroupQuot :=
    ModelWithCorners.t2Space_of_lieGroup 𝓘(ℝ, Subgroup.QuotientModelSpace I N) ∞
  have : T2Space S₁.ReducedSpace := t2Space_of_properSMul_of_t1Group (G := S₁.GroupQuot)
  have := S₂.isCancelSMul_level
  exact S₂.h₁.isSubmersion_quotientMk_levelSubMulAction S₂.forall_differential_surjective S₂.hn₂
    S₂.d₂

/-- The inclusion `S₂.incl : S₂.Level → S₁.ReducedSpace` is a smooth embedding. -/
theorem isSmoothEmbedding_incl (S₂ : NormalSecondStageData S₁ n₂ F₂) :
    IsSmoothEmbedding 𝓘(ℝ, Fin n₂ → ℝ) 𝓘(ℝ, S₁.QuotModel) ∞ S₂.incl := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have : T2Space S₁.GroupQuot :=
    ModelWithCorners.t2Space_of_lieGroup 𝓘(ℝ, Subgroup.QuotientModelSpace I N) ∞
  have : T2Space S₁.ReducedSpace := t2Space_of_properSMul_of_t1Group (G := S₁.GroupQuot)
  exact S₂.h₁.isSmoothEmbedding_coe_levelSubMulAction S₂.forall_differential_surjective S₂.hn₂

/-- **The second stage is a Marsden–Weinstein–Meyer reduction.** If `G` preserves `σ`, then for a
symplectic `η₁` on `Q₁ = μ_N⁻¹(0) / N` with `π₁^* η₁ = i₁^* σ` and residual moment map `μ₁`, the
second-stage space `Q₂ = μ₁⁻¹(0) / (G ⧸ N)` carries a unique symplectic form `η₂` with
`π₂^* η₂ = i₂^* η₁`. -/
theorem existsUnique_isSymplectic_mpullback_quotientMk_quotient_subtypeLevel
    (S₂ : NormalSecondStageData S₁ n₂ F₂)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hη₁σ : S₂.η₁.IsSymplectic) :
    ∃! η₂ : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace F₂ (Fin n₂ → ℝ)) S₂.ReducedSpace,
      η₂.IsSymplectic ∧
        SmoothForm.mpullback S₂.proj S₂.isSubmersion_proj.contMDiff η₂ =
          SmoothForm.mpullback S₂.incl S₂.isSmoothEmbedding_incl.contMDiff S₂.η₁ := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have : T2Space S₁.GroupQuot :=
    ModelWithCorners.t2Space_of_lieGroup 𝓘(ℝ, Subgroup.QuotientModelSpace I N) ∞
  have : T2Space S₁.ReducedSpace := t2Space_of_properSMul_of_t1Group (G := S₁.GroupQuot)
  have := S₂.isCancelSMul_level
  -- Unfold `ReducedSpace`, `proj`, and `incl` to match the underlying `orbitRel.Quotient` theorem.
  dsimp only [NormalSecondStageData.ReducedSpace, NormalSecondStageData.proj,
    NormalSecondStageData.incl]
  exact S₂.h₁.existsUnique_isSymplectic_mpullback_quotientMk_eq_mpullback
    S₂.forall_differential_surjective S₂.hn₂ S₂.d₂ hη₁σ
    (S₁.mpullback_smul_orbitRelQuotient_subtypeLevel_eq_self hG S₂.hη₁)

/-- **Reduction in stages at zero by a closed normal subgroup.** There is a diffeomorphism
`Φ : Q → Q₂` from the direct reduction `μ⁻¹(0) / G` to the two-stage reduction
`μ₁⁻¹(0) / (G ⧸ N)` with `Φ [z] = [[z]]` and `Φ^* η₂ = η`. -/
theorem exists_diffeomorph_quotientMk_eq_and_mpullback_eq_subtypeLevel
    (S₂ : NormalSecondStageData S₁ n₂ F₂)
    (D : DirectReductionData I I' σ μ 0 n F)
    {η₂ : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace F₂ (Fin n₂ → ℝ)) S₂.ReducedSpace}
    {η : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ)) D.ReducedSpace}
    (hη₂ : SmoothForm.mpullback S₂.proj S₂.isSubmersion_proj.contMDiff η₂ =
      SmoothForm.mpullback S₂.incl S₂.isSmoothEmbedding_incl.contMDiff S₂.η₁)
    (hη : SmoothForm.mpullback D.proj D.isSubmersion_proj.contMDiff η =
      SmoothForm.mpullback D.incl D.isSmoothEmbedding_incl.contMDiff σ) :
    ∃ Φ : D.ReducedSpace ≃ₘ⟮𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ)),
            𝓘(ℝ, ProperSMul.QuotientModelSpace F₂ (Fin n₂ → ℝ))⟯ S₂.ReducedSpace,
      (∀ (z : D.Level) (z₁ : S₁.Level) (y : S₂.Level),
        S₁.incl z₁ = D.incl z → S₂.incl y = S₁.proj z₁ → Φ (D.proj z) = S₂.proj y) ∧
      SmoothForm.mpullback Φ Φ.contMDiff η₂ = η := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let dN := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) S₁.hN
  let _ := dN.chartedSpace
  have := dN.lieGroup
  have := dN.contMDiffSMul (I'' := I') (M := M)
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  -- `S₁.GroupQuot` is definitionally `G ⧸ N`; install the bundled instances at `G ⧸ N` for `mk' N`.
  let _ : ChartedSpace (Subgroup.QuotientModelSpace I N) (G ⧸ N) := S₁.instChartedGroupQuot
  have : LieGroup 𝓘(ℝ, Subgroup.QuotientModelSpace I N) ∞ (G ⧸ N) := S₁.instLieGroupGroupQuot
  let _ : MulAction (G ⧸ N) S₁.ReducedSpace := S₁.instMulActionReducedSpace
  let _ : ContMDiffSMul 𝓘(ℝ, Subgroup.QuotientModelSpace I N) 𝓘(ℝ, S₁.QuotModel) ∞
      (G ⧸ N) S₁.ReducedSpace :=
    S₁.instContMDiffSMulReducedSpace
  let _ : ProperSMul (G ⧸ N) S₁.ReducedSpace := S₁.instProperSMulReducedSpace
  exact S₁.hμ.exists_diffeomorph_apply_eq_and_mpullback_eq_of_ker_le_range
    (dN.contMDiff_subtypeVal.mdifferentiableAt (by simp)) (fun _ _ ↦ rfl)
    (QuotientGroup.mk'_surjective N) (Subgroup.surjective_groupLieAlgebraMap_mk' S₁.hN)
    (Subgroup.ker_groupLieAlgebraMap_mk' S₁.hN _).le S₁.forall_differential_surjective S₁.hn₁ D.hn
    S₂.h₁ S₂.forall_differential_surjective S₂.hn₂
    S₁.proj_surjective S₁.proj_eq_proj_iff
    (S₁.hμ.quotientMk_eq_smul_quotientMk_subtypeLevel S₁.hN) S₂.hμ₁ S₂.proj_surjective
    S₂.proj_eq_proj_iff D.proj_surjective D.proj_eq_proj_iff
    S₁.isSubmersion_proj S₂.isSubmersion_proj D.isSubmersion_proj S₂.hη₁ hη₂ hη

end NormalSecondStageData

end StageData

end TauCeti.SmoothTwoForm.IsEquivariantMomentMap
