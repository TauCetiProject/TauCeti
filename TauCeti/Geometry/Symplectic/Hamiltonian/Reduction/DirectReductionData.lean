/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ReducedSpace

/-!
# Bundled data for the direct Marsden–Weinstein–Meyer reduction

This file packages the hypotheses and canonical manifold structures of a direct
Marsden–Weinstein–Meyer reduction `μ⁻¹(c) / G_c` into the structure `DirectReductionData`, built
on top of `TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ReducedSpace`.

Given a smooth proper action of a Lie group `G` on `(M, σ)` with coadjoint-equivariant moment map
`μ : M → 𝔤*`, nondegenerate `σ`, a value `c ∈ 𝔤*` on whose level `μ⁻¹(c)` the action of `G` is
free, the codimension count `dim M - dim G = n`, and an embedded Lie subgroup structure on the
coadjoint stabilizer `G_c`, `DirectReductionData` registers the topology, charted-space, manifold
(`∞`), and free-action instances on `D.Level = μ⁻¹(c)` and `D.ReducedSpace = μ⁻¹(c) / G_c` once as
named instances, together with the orbit projection `D.proj`, the inclusion `D.incl`, the level
constructor `D.mkLevel`, and their characterizing lemmas.

All declarations are in the namespace
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap` and its sub-namespace `DirectReductionData`.
-/

public section

noncomputable section

open Manifold Module Function
open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm.IsEquivariantMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

section DirectReductionData

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M] [ProperSMul G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {c : Module.Dual ℝ (GroupLieAlgebra I G)} {n : ℕ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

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

@[reducible] instance instMulActionLevel (D : DirectReductionData I I' σ μ c n F) :
    MulAction ((Lie.coadjointRepresentation ℝ I G).stabilizer c) D.Level :=
  inferInstanceAs
    (MulAction ((Lie.coadjointRepresentation ℝ I G).stabilizer c) (D.hμ.levelSubMulAction c))

instance instIsCancelSMulLevel (D : DirectReductionData I I' σ μ c n F) :
    IsCancelSMul ((Lie.coadjointRepresentation ℝ I G).stabilizer c) D.Level :=
  D.hμ.isCancelSMul_levelSubMulAction D.hfree

@[reducible] instance instTopReducedSpace
    (D : DirectReductionData I I' σ μ c n F) : TopologicalSpace D.ReducedSpace :=
  inferInstanceAs (TopologicalSpace (MulAction.orbitRel.Quotient
    ((Lie.coadjointRepresentation ℝ I G).stabilizer c) (D.hμ.levelSubMulAction c)))

@[reducible] instance instChartedReducedSpace (D : DirectReductionData I I' σ μ c n F) :
    ChartedSpace (ProperSMul.QuotientModelSpace F (Fin n → ℝ)) D.ReducedSpace := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  have : IsCancelSMul ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
      (D.hμ.levelSubMulAction c) := D.instIsCancelSMulLevel
  exact D.hμ.orbitRelQuotientChartedSpace c D.forall_differential_surjective D.hn D.d

instance instManifoldReducedSpace (D : DirectReductionData I I' σ μ c n F) :
    IsManifold 𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ)) ∞ D.ReducedSpace := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  have : IsCancelSMul ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
      (D.hμ.levelSubMulAction c) := D.instIsCancelSMulLevel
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

/-- Rebuilding a point of `D.Level` from its inclusion recovers the original point. -/
@[simp] theorem mkLevel_incl (D : DirectReductionData I I' σ μ c n F) (z : D.Level) :
    D.mkLevel (D.incl z) (D.incl_mem z) = z :=
  D.incl_injective (D.incl_mkLevel _ _)

/-- The orbit projection `D.proj : D.Level → D.ReducedSpace` is surjective. -/
theorem proj_surjective (D : DirectReductionData I I' σ μ c n F) : Surjective D.proj :=
  Quotient.mk_surjective

/-- Two points of `D.Level` have the same image in `D.ReducedSpace` iff they lie in the same
`G`-orbit. -/
theorem proj_eq_proj_iff (D : DirectReductionData I I' σ μ c n F) (z z' : D.Level) :
    D.proj z = D.proj z' ↔ ∃ g : G, g • D.incl z' = D.incl z :=
  D.hμ.quotientMk_eq_quotientMk_iff_levelSubMulAction z z'

/-- Descend a map `f : D.Level → X` that is constant on fibres of `D.proj` to `D.ReducedSpace`. -/
def lift (D : DirectReductionData I I' σ μ c n F) {X : Type*} (f : D.Level → X)
    (hf : ∀ z z', D.proj z = D.proj z' → f z = f z') : D.ReducedSpace → X :=
  Quotient.lift f fun z z' h ↦ hf z z' (Quotient.sound h)

/-- Evaluating `D.lift f hf` on `D.proj z` returns `f z`. -/
@[simp] theorem lift_proj (D : DirectReductionData I I' σ μ c n F) {X : Type*} (f : D.Level → X)
    (hf : ∀ z z', D.proj z = D.proj z' → f z = f z') (z : D.Level) :
    D.lift f hf (D.proj z) = f z := by
  rfl

/-- Two maps out of `D.ReducedSpace` that agree on `D.proj` are equal. -/
theorem ext_of_proj (D : DirectReductionData I I' σ μ c n F) {X : Type*}
    {f g : D.ReducedSpace → X} (h : ∀ z : D.Level, f (D.proj z) = g (D.proj z)) : f = g := by
  funext q
  obtain ⟨z, rfl⟩ := D.proj_surjective q
  exact h z

/-- The orbit projection `D.proj : D.Level → D.ReducedSpace` is a smooth submersion. -/
theorem isSubmersion_proj (D : DirectReductionData I I' σ μ c n F) :
    IsSubmersion 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ)) ∞ D.proj := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  have : IsCancelSMul ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
      (D.hμ.levelSubMulAction c) := D.instIsCancelSMulLevel
  exact D.hμ.isSubmersion_quotientMk_levelSubMulAction D.forall_differential_surjective D.hn D.d

/-- The inclusion `D.incl : D.Level → M` is a smooth embedding. -/
theorem isSmoothEmbedding_incl (D : DirectReductionData I I' σ μ c n F) :
    IsSmoothEmbedding 𝓘(ℝ, Fin n → ℝ) I' ∞ D.incl := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  exact D.hμ.isSmoothEmbedding_coe_levelSubMulAction D.forall_differential_surjective D.hn

end DirectReductionData

end DirectReductionData

end TauCeti.SmoothTwoForm.IsEquivariantMomentMap
