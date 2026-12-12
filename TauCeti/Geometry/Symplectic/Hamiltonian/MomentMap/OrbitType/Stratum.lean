/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import TauCeti.Geometry.Lie.Subgroup.Embedded
public import TauCeti.Geometry.Manifold.GroupAction.Quotient.Effective
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.OrbitType.Normalizer
public import TauCeti.Geometry.Symplectic.Manifold.Descent

import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Stabilizer
import TauCeti.Geometry.Lie.Exponential.Basic
import TauCeti.Geometry.Lie.FundamentalVectorField.FixedTangentSubspace
import TauCeti.Geometry.Lie.Subgroup.Differential
import TauCeti.Geometry.Manifold.GroupAction.Restrict
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.PullbackGroupoid
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.LevelAction
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.OrbitType.Level
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.OrbitType.ReducedForm
import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Symplectic.Basic
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic
import TauCeti.GroupTheory.GroupAction.SubMulAction
import TauCeti.Topology.Algebra.ProperAction.Basic

/-!
# The orbit-type strata of a singular reduced space

Let a Lie group `G` act smoothly and properly on a manifold `M` with a symplectic form `σ`
preserved by `G` and a coadjoint-equivariant moment map `μ : M → 𝔤*`. At a singular value `c` the
reduced space `μ⁻¹(c) / G_c` is not a manifold, but it is stratified by orbit types (Lerman and
Sjamaar; Bates and Lerman). For a compact subgroup `K` of `G`, the points of the level with
stabilizer exactly `K` and `K`-fixed tangent spaces of dimension `d` form the orbit-type piece
`P = μ⁻¹(c) ∩ M_K` (`orbitTypeLevelSubMulAction`), on which `N_{G_c}(K) = N_G(K) ∩ G_c` acts. The
stratum of type `K` of the reduced space is the orbit space `P / N_{G_c}(K)`. This file constructs
it as a symplectic manifold. Unless stated otherwise, the declarations named here are in the
namespace `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`.

The piece `P` is an embedded submanifold of the orbit-type submanifold `M^K_d`, which is one of
`M` (`exists_isSmoothEmbedding_setOf_stabilizer_eq_apply_eq`). Composing the two inclusions, which
are topological embeddings with injective differentials, `P` is an embedded submanifold of `M`
with tangent spaces `ker dμ ∩ (T M)^K` (`exists_isSmoothEmbedding_coe_orbitTypeLevelSubMulAction`).
Given such an atlas on `P`, and an embedded Lie subgroup structure on `N_{G_c}(K)` (for instance
`TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed`, the subgroup being closed by
`Subgroup.isClosed_normalizer` and `TauCeti.Lie.isClosed_stabilizer_coadjointRepresentation`):

* every point of `P` has the stabilizer `K ∩ N_{G_c}(K)` in `N_{G_c}(K)`, which is therefore the
  kernel of its action on `P` (`stabilizer_orbitTypeLevelSubMulAction_le_ker`), and this action is
  proper (`properSMul_orbitTypeLevelSubMulAction`);
* so `N_{G_c}(K) / K` acts freely and properly, and the stratum `P / N_{G_c}(K)` is a smooth
  manifold (`isManifold_orbitTypeStratum`) for the charts of
  `ProperSMul.effectiveOrbitRelQuotientChartedSpace`, onto which the orbit projection is a smooth
  submersion (`isSubmersion_quotientMk_orbitTypeStratum`);
* the vertical vectors of the projection at `z` are those sent by the inclusion into
  `𝔤_c · z ∩ (T_z M)^K` (`ker_mfderiv_quotientMk_orbitTypeStratum`): the Lie algebra of
  `N_{G_c}(K)` consists of the `ξ` whose one-parameter subgroups lie in it
  (`TauCeti.Lie.EmbeddedLieSubgroupData.mem_range_groupLieAlgebraMap_subtype_iff`), and these
  generate exactly `𝔤_c · z ∩ (T_z M)^K`
  (`TauCeti.mem_map_lieAnnihilator_inf_fixedTangentSubspace_iff`);
* hence the form `σ` restricted to `P` descends to a unique symplectic form `ω_K` on the stratum
  with `π^* ω_K = i^* σ`
  (`existsUnique_isSymplectic_mpullback_quotientMk_orbitTypeStratum`), by the descent theorem for
  stratum data (`existsUnique_isSymplectic_mpullback_eq_mpullback_of_fixedTangentSubspace`, in the
  namespace `TauCeti.SmoothTwoForm.IsMomentMap`).

## References

* E. Lerman and R. Sjamaar, *Stratified symplectic spaces and reduction*, Ann. of Math. (2) 134
  (1991), 375–422, Theorem 2.1.
* L. Bates and E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J.
  Math. 181 (1997), 201–229, Theorem 7.
* J.-P. Ortega and T. S. Ratiu, *Momentum Maps and Hamiltonian Reduction*, Progress in Mathematics
  222, Birkhäuser, 2004, Theorem 8.1.1.
-/

public section

noncomputable section

open Bundle Function Manifold MulAction Module
open scoped ContDiff Manifold

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### The Lie algebra of an embedded Lie subgroup -/

namespace Lie.EmbeddedLieSubgroupData

attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {K : Subgroup G} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The Lie algebra of an embedded Lie subgroup is its exponential Lie algebra.** For any
embedded Lie subgroup structure `dK` on `K`, the differential at `1` of the inclusion `K → G` has
as its range the `ξ ∈ 𝔤` whose one-parameter subgroup `t ↦ exp (t ξ)` lies in `K`. -/
theorem mem_range_groupLieAlgebraMap_subtype_iff [T2Space G] (dK : EmbeddedLieSubgroupData I K F)
    {ξ : GroupLieAlgebra I G} :
    letI := dK.chartedSpace
    ξ ∈ (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).range ↔
      ∀ t : ℝ, mulInvariantExp (I := I) (t • ξ) ∈ K := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let := dK.chartedSpace
  have := dK.finiteDimensional
  have hrange := dK.range_groupLieAlgebraMap_subtype
  dsimp only at hrange
  set e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  -- The exponential of a derivation `X` is that of the tangent vector `e X`.
  have hexp (t : ℝ) (X : LeftInvariantDerivation I G) :
      lieExp (I := I) (t • X) = mulInvariantExp (I := I) (t • e X) := by
    rw [lieExp_eq_mulInvariantExp, ← leftInvariantDerivationLieEquivGroupLieAlgebra_apply,
      map_smul]
  rw [hrange, LieSubalgebra.mem_toSubmodule, LieSubalgebra.mem_map]
  refine ⟨fun ⟨X, hX, hXξ⟩ t ↦ ?_, fun hξ ↦ ⟨e.symm ξ, ?_, e.apply_symm_apply ξ⟩⟩
  · rw [← hXξ, LieEquiv.coe_toLieHom, ← hexp]
    exact (mem_lieSubalgebraOfSubgroup dK.isClosed).1 hX t
  · refine (mem_lieSubalgebraOfSubgroup dK.isClosed).2 fun t ↦ ?_
    rw [hexp, e.apply_symm_apply]
    exact hξ t

end Lie.EmbeddedLieSubgroupData

/-! ### Orbit-type pieces of a level -/

namespace SmoothTwoForm.IsEquivariantMomentMap

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M] {σ : SmoothTwoForm I' M} {μ : M → Dual ℝ (GroupLieAlgebra I G)}
  (h : σ.IsEquivariantMomentMap μ) {K : Subgroup G} {d : ℕ} {c : Dual ℝ (GroupLieAlgebra I G)}

/-- The points of the orbit-type piece of the level `μ⁻¹(c)` are those of the level of `μ` in the
orbit-type piece `M^K_d` of `M`. -/
private def orbitTypeLevelHomeomorph :
    h.orbitTypeLevelSubMulAction K d c ≃ₜ
      {y : ↥({y : M | stabilizer G y = K} ∩ fixedPointsOfFinrank I' K M d) // μ y = c} where
  toFun z := ⟨⟨z, (h.mem_orbitTypeLevelSubMulAction.1 z.property).1,
    (h.mem_orbitTypeLevelSubMulAction.1 z.property).2.1⟩,
    (h.mem_orbitTypeLevelSubMulAction.1 z.property).2.2⟩
  invFun y := ⟨y.val, h.mem_orbitTypeLevelSubMulAction.2
    ⟨y.val.property.1, y.val.property.2, y.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _

private theorem coe_orbitTypeLevelHomeomorph (z : h.orbitTypeLevelSubMulAction K d c) :
    ((h.orbitTypeLevelHomeomorph z : ↥({y : M | stabilizer G y = K} ∩
      fixedPointsOfFinrank I' K M d)) : M) = z :=
  (rfl)

/-- **The orbit-type piece of a level is an embedded submanifold.** Let `G` act properly on `M`,
with a nondegenerate two-form `σ` and an equivariant moment map `μ`, and let `K` act by isometries
and preserve `σ`. If `d` is the dimension of some subspace of the model space of `M`, the orbit-type
piece of the level `μ⁻¹(c)` (the points with stabilizer `K`, `K`-fixed tangent spaces of dimension
`d` and `μ = c`) has an atlas making it an embedded submanifold of `M` whose tangent space at `z` is
`ker dμ_z ∩ (T_z M)^K`. -/
theorem exists_isSmoothEmbedding_coe_orbitTypeLevelSubMulAction [I.Boundaryless]
    [I'.Boundaryless] [RiemannianBundle (fun x : M ↦ TangentSpace I' x)]
    [IsContMDiffRiemannianBundle I' ∞ E' (fun x : M ↦ TangentSpace I' x)] [ProperSMul G M]
    (hσ : σ.IsNondegenerate)
    (hK : ∀ k ∈ K, ∀ (x : M) (u w : TangentSpace I' x),
      inner ℝ (mfderiv I' I' (k • ·) x u) (mfderiv I' I' (k • ·) x w) = inner ℝ u w)
    (hσK : ∀ k ∈ K, SmoothForm.mpullback (fun y : M ↦ k • y)
      (ContMDiffSMul.contMDiff_const_smul (I := I) k) σ = σ)
    {L : Submodule ℝ E'} (hL : finrank ℝ L = d) :
    ∃ (n : ℕ) (C : ChartedSpace (Fin n → ℝ) (h.orbitTypeLevelSubMulAction K d c)),
      letI := C
      IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ (h.orbitTypeLevelSubMulAction K d c) ∧
      IsSmoothEmbedding 𝓘(ℝ, Fin n → ℝ) I' ∞
        (Subtype.val : h.orbitTypeLevelSubMulAction K d c → M) ∧
      ∀ z : h.orbitTypeLevelSubMulAction K d c,
        LinearMap.range (mfderiv 𝓘(ℝ, Fin n → ℝ) I'
            (Subtype.val : h.orbitTypeLevelSubMulAction K d c → M) z).toLinearMap =
          LinearMap.ker (h.differential (z : M)) ⊓ fixedTangentSubspace I' K (z : M) := by
  obtain ⟨C, _, hemb, n, C', hC'M, hemb', hrange⟩ :=
    h.exists_isSmoothEmbedding_setOf_stabilizer_eq_apply_eq hσ hK hσK hL c
  let := C
  let := C'
  set e := h.orbitTypeLevelHomeomorph (K := K) (d := d) (c := c)
  let := e.pullbackChartedSpace (H := Fin n → ℝ)
  have hPM := e.pullback_isManifold 𝓘(ℝ, Fin n → ℝ) ∞
  set D := e.pullbackDiffeomorph 𝓘(ℝ, Fin n → ℝ) ∞
  -- The inclusion of the level of `μ` in `M^K_d`, followed by that of `M^K_d` in `M`, is a smooth
  -- embedding: a topological embedding with injective differential, in finite dimensions.
  set f := (Subtype.val : ↥({y : M | stabilizer G y = K} ∩ fixedPointsOfFinrank I' K M d) → M) ∘
    (Subtype.val : {y : ↥({y : M | stabilizer G y = K} ∩ fixedPointsOfFinrank I' K M d) //
      μ y = c} → _)
  have hf : ContMDiff 𝓘(ℝ, Fin n → ℝ) I' ∞ f :=
    hemb.isSmoothEmbedding.contMDiff.comp hemb'.contMDiff
  have hfemb : IsSmoothEmbedding 𝓘(ℝ, Fin n → ℝ) I' ∞ f := by
    refine ⟨hf.isImmersion_of_injective_mfderiv (by simp) fun y ↦ ?_,
      hemb.isSmoothEmbedding.isEmbedding.comp hemb'.isEmbedding⟩
    rw [mfderiv_comp y (hemb.isSmoothEmbedding.contMDiff.mdifferentiableAt (by simp))
      (hemb'.contMDiff.mdifferentiableAt (by simp)), ContinuousLinearMap.coe_comp]
    exact (hemb.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) _).comp
      (hemb'.isImmersion.mfderiv_injective (by simp) y)
  have hval : (Subtype.val : h.orbitTypeLevelSubMulAction K d c → M) = f ∘ D := by
    funext z
    rw [comp_apply, Homeomorph.coe_pullbackDiffeomorph]
    exact (h.coe_orbitTypeLevelHomeomorph z).symm
  refine ⟨n, _, hPM, hval ▸ isSmoothEmbedding_comp_diffeomorph D hfemb, fun z ↦ ?_⟩
  rw [hval, (D.isLocalDiffeomorph z).range_mfderiv_comp (by simp)]
  exact hrange (D z)

/-! ### The action of the normalizer on an orbit-type piece -/

/-- **The stabilizers on an orbit-type piece are the kernel.** Every element of `N_{G_c}(K)`
fixing one point of the orbit-type piece of the level `μ⁻¹(c)` lies in `K`, hence fixes every
point of the piece: all points have the stabilizer `K ∩ N_{G_c}(K)`. -/
theorem stabilizer_orbitTypeLevelSubMulAction_le_ker (y : h.orbitTypeLevelSubMulAction K d c) :
    stabilizer ↥(Subgroup.normalizer (K : Set G) ⊓
        (Lie.coadjointRepresentation ℝ I G).stabilizer c) y ≤
      (toPermHom ↥(Subgroup.normalizer (K : Set G) ⊓
        (Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.orbitTypeLevelSubMulAction K d c)).ker
      := by
  rw [h.stabilizer_orbitTypeLevelSubMulAction]
  intro k hk
  refine mem_ker_toPermHom_iff.2 fun y' ↦ Subtype.ext ?_
  -- The stabilizer of `y'` in `G` is `K`, which contains `k`.
  have hk' : (k : G) ∈ stabilizer G (y' : M) := by
    rw [((h.mem_orbitTypeLevelSubMulAction).1 y'.property).1]
    exact Subgroup.mem_subgroupOf.1 hk
  rw [SubMulAction.val_smul, Subgroup.smul_def]
  exact mem_stabilizer_iff.1 hk'

/-- **The normalizer acts properly on an orbit-type piece of a level.** If `G` acts properly on
`M`, then `N_{G_c}(K)` acts properly on the orbit-type piece of the level `μ⁻¹(c)`: an element of
`G` carrying a point of the piece into the piece normalizes `K`, as both points have stabilizer
`K`, and fixes `c`, as `μ` is equivariant. -/
theorem properSMul_orbitTypeLevelSubMulAction [ProperSMul G M] :
    ProperSMul ↥(Subgroup.normalizer (K : Set G) ⊓
      (Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.orbitTypeLevelSubMulAction K d c) :=
  Topology.IsEmbedding.subtypeVal.properSMul_of_isEmbedding Topology.IsEmbedding.subtypeVal
    (fun g z ↦ SubMulAction.val_smul g z) fun g y y' hg ↦ by
      obtain ⟨hyK, -, hyc⟩ := (h.mem_orbitTypeLevelSubMulAction).1 y.property
      obtain ⟨hy'K, -, hy'c⟩ := (h.mem_orbitTypeLevelSubMulAction).1 y'.property
      refine ⟨⟨g, Subgroup.mem_inf.2 ⟨?_, ?_⟩⟩, rfl⟩
      · exact (stabilizer_smul_eq_iff_mem_normalizer hyK).1 (hg ▸ hy'K)
      · exact h.mem_stabilizer_coadjointRepresentation_of_apply_eq hyc (hg ▸ hy'c)

/-! ### The stratum as a manifold -/

section Stratum

variable [ProperSMul G M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
  (dN : Lie.EmbeddedLieSubgroupData I
    (Subgroup.normalizer (K : Set G) ⊓ (Lie.coadjointRepresentation ℝ I G).stabilizer c) F)
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
  [ChartedSpace EP (h.orbitTypeLevelSubMulAction K d c)]
  [IsManifold 𝓘(ℝ, EP) ∞ (h.orbitTypeLevelSubMulAction K d c)]
  (hP : IsSmoothEmbedding 𝓘(ℝ, EP) I' ∞
    (Subtype.val : h.orbitTypeLevelSubMulAction K d c → M))

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ EP]
  [IsManifold 𝓘(ℝ, EP) ∞ (h.orbitTypeLevelSubMulAction K d c)] in
include hP in
/-- The hypotheses of `ProperSMul.effectiveOrbitRelQuotientChartedSpace` for the action of
`N_{G_c}(K)`, with the Lie group structure `dN`, on the orbit-type piece of the level, other than
the condition on stabilizers. -/
private theorem stratum_hypotheses :
    letI := dN.chartedSpace
    LieGroup 𝓘(ℝ, F) ∞
        ↥(Subgroup.normalizer (K : Set G) ⊓ (Lie.coadjointRepresentation ℝ I G).stabilizer c) ∧
      ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, EP) ∞
        ↥(Subgroup.normalizer (K : Set G) ⊓ (Lie.coadjointRepresentation ℝ I G).stabilizer c)
        (h.orbitTypeLevelSubMulAction K d c) ∧
      ProperSMul
        ↥(Subgroup.normalizer (K : Set G) ⊓ (Lie.coadjointRepresentation ℝ I G).stabilizer c)
        (h.orbitTypeLevelSubMulAction K d c) :=
  letI := dN.chartedSpace
  ⟨dN.lieGroup, hP.contMDiffSMul dN.contMDiff_subtypeVal fun g z ↦ SubMulAction.val_smul g z,
    h.properSMul_orbitTypeLevelSubMulAction⟩

include hP in
/-- **The atlas of an orbit-type stratum** `(μ⁻¹(c) ∩ M_K) / N_{G_c}(K)` of the singular reduced
space: the charts `ProperSMul.effectiveOrbitRelQuotientChartedSpace` of the orbit space of the
action of `N_{G_c}(K)`, with the Lie group structure `dN`, on the orbit-type piece of the level,
whose stabilizers are all the kernel `K ∩ N_{G_c}(K)`. -/
@[instance_reducible]
def orbitTypeStratumChartedSpace :
    letI := dN.chartedSpace
    haveI := dN.lieGroup
    ChartedSpace (ProperSMul.QuotientModelSpace (Subgroup.QuotientModelSpace 𝓘(ℝ, F)
        (toPermHom ↥(Subgroup.normalizer (K : Set G) ⊓
          (Lie.coadjointRepresentation ℝ I G).stabilizer c)
          (h.orbitTypeLevelSubMulAction K d c)).ker) EP)
      (orbitRel.Quotient ↥(Subgroup.normalizer (K : Set G) ⊓
        (Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.orbitTypeLevelSubMulAction K d c)) :=
  letI := dN.chartedSpace
  haveI := (h.stratum_hypotheses dN hP).1
  haveI := (h.stratum_hypotheses dN hP).2.1
  haveI := (h.stratum_hypotheses dN hP).2.2
  ProperSMul.effectiveOrbitRelQuotientChartedSpace 𝓘(ℝ, F) _ 𝓘(ℝ, EP) _
    h.stabilizer_orbitTypeLevelSubMulAction_le_ker

/-- **An orbit-type stratum of the singular reduced space is a smooth manifold**, for the atlas
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitTypeStratumChartedSpace`. -/
theorem isManifold_orbitTypeStratum :
    letI := dN.chartedSpace
    haveI := dN.lieGroup
    letI := h.orbitTypeStratumChartedSpace dN hP
    IsManifold 𝓘(ℝ, ProperSMul.QuotientModelSpace (Subgroup.QuotientModelSpace 𝓘(ℝ, F)
        (toPermHom ↥(Subgroup.normalizer (K : Set G) ⊓
          (Lie.coadjointRepresentation ℝ I G).stabilizer c)
          (h.orbitTypeLevelSubMulAction K d c)).ker) EP) ∞
      (orbitRel.Quotient ↥(Subgroup.normalizer (K : Set G) ⊓
        (Lie.coadjointRepresentation ℝ I G).stabilizer c)
        (h.orbitTypeLevelSubMulAction K d c)) := by
  let := dN.chartedSpace
  obtain ⟨_, _, _⟩ := h.stratum_hypotheses dN hP
  exact ProperSMul.isManifold_effectiveOrbitRelQuotient
    h.stabilizer_orbitTypeLevelSubMulAction_le_ker

/-- **The projection onto an orbit-type stratum is a smooth submersion**, from the orbit-type
piece of the level onto the stratum with the atlas
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitTypeStratumChartedSpace`. -/
theorem isSubmersion_quotientMk_orbitTypeStratum :
    letI := dN.chartedSpace
    haveI := dN.lieGroup
    letI := h.orbitTypeStratumChartedSpace dN hP
    IsSubmersion 𝓘(ℝ, EP) 𝓘(ℝ, ProperSMul.QuotientModelSpace (Subgroup.QuotientModelSpace 𝓘(ℝ, F)
        (toPermHom ↥(Subgroup.normalizer (K : Set G) ⊓
          (Lie.coadjointRepresentation ℝ I G).stabilizer c)
          (h.orbitTypeLevelSubMulAction K d c)).ker) EP) ∞
      (Quotient.mk (orbitRel ↥(Subgroup.normalizer (K : Set G) ⊓
        (Lie.coadjointRepresentation ℝ I G).stabilizer c)
        (h.orbitTypeLevelSubMulAction K d c))) := by
  let := dN.chartedSpace
  obtain ⟨_, _, _⟩ := h.stratum_hypotheses dN hP
  exact ProperSMul.isSubmersion_quotientMk_effectiveOrbitRelQuotient
    h.stabilizer_orbitTypeLevelSubMulAction_le_ker

omit [ProperSMul G M] [FiniteDimensional ℝ F] [FiniteDimensional ℝ EP]
  [IsManifold 𝓘(ℝ, EP) ∞ (h.orbitTypeLevelSubMulAction K d c)] in
include hP in
/-- The inclusion of the orbit-type piece carries the fundamental vector field of
`ξ ∈ Lie(N_{G_c}(K))` to that of its image in `𝔤`. -/
private theorem mfderiv_coe_fundamentalVectorField (z : h.orbitTypeLevelSubMulAction K d c) :
    letI := dN.chartedSpace
    ∀ ξ : GroupLieAlgebra 𝓘(ℝ, F)
      ↥(Subgroup.normalizer (K : Set G) ⊓ (Lie.coadjointRepresentation ℝ I G).stabilizer c),
    mfderiv 𝓘(ℝ, EP) I' (Subtype.val : h.orbitTypeLevelSubMulAction K d c → M) z
        (fundamentalVectorField 𝓘(ℝ, EP) ξ z) =
      fundamentalVectorField I'
        ((Subgroup.normalizer (K : Set G) ⊓
          (Lie.coadjointRepresentation ℝ I G).stabilizer c).subtype.groupLieAlgebraMap
          𝓘(ℝ, F) I ξ) (z : M) := by
  let := dN.chartedSpace
  have := hP.contMDiffSMul dN.contMDiff_subtypeVal fun g z ↦ SubMulAction.val_smul g z
  intro ξ
  rw [MonoidHom.fundamentalVectorField_groupLieAlgebraMap (I := I) (I' := I') (M := M) _
    (dN.contMDiff_subtypeVal.mdifferentiableAt (by simp)) (fun k x ↦ Subgroup.smul_def k x) ξ]
  exact mfderiv_fundamentalVectorField_of_map_smul (I := 𝓘(ℝ, F))
    (hP.contMDiff.mdifferentiableAt (by simp))
    ((ContMDiffSMul.contMDiff_smul_const (I := 𝓘(ℝ, F)) (I' := 𝓘(ℝ, EP)) (n := ∞)
      z).mdifferentiableAt (by simp)) (fun g ↦ SubMulAction.val_smul g z) ξ

/-- **The vertical directions of an orbit-type stratum.** At a point `z` of the orbit-type piece
of the level `μ⁻¹(c)`, with `K` compact, a tangent vector is in the kernel of the differential of
the projection onto the stratum exactly when the differential of the inclusion `i` of the piece
sends it into `𝔤_c · z ∩ (T_z M)^K`. -/
theorem ker_mfderiv_quotientMk_orbitTypeStratum (hKc : IsCompact (K : Set G))
    (z : h.orbitTypeLevelSubMulAction K d c) :
    letI := dN.chartedSpace
    haveI := dN.lieGroup
    letI := h.orbitTypeStratumChartedSpace dN hP
    (mfderiv 𝓘(ℝ, EP) 𝓘(ℝ, ProperSMul.QuotientModelSpace (Subgroup.QuotientModelSpace 𝓘(ℝ, F)
        (toPermHom ↥(Subgroup.normalizer (K : Set G) ⊓
          (Lie.coadjointRepresentation ℝ I G).stabilizer c)
          (h.orbitTypeLevelSubMulAction K d c)).ker) EP)
      (Quotient.mk (orbitRel ↥(Subgroup.normalizer (K : Set G) ⊓
        (Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.orbitTypeLevelSubMulAction K d c)))
      z).ker =
      ((lieAnnihilator ℝ (GroupLieAlgebra I G) c).toSubmodule.map
          ((InfinitesimalAction.fundamental I G I' M).eval (z : M)) ⊓
        fixedTangentSubspace I' K (z : M)).comap
        (mfderiv 𝓘(ℝ, EP) I' (Subtype.val : h.orbitTypeLevelSubMulAction K d c → M) z).toLinearMap
      := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  let := dN.chartedSpace
  obtain ⟨_, _, _⟩ := h.stratum_hypotheses dN hP
  obtain ⟨hzK, -, hzc⟩ := (h.mem_orbitTypeLevelSubMulAction).1 z.property
  have hdi := hP.isImmersion.mfderiv_injective (by simp) z
  have hKc' := h.stabilizer_le_stabilizer_coadjointRepresentation (z : M)
  rw [hzK, hzc] at hKc'
  -- The one-parameter subgroups of `N_{G_c}(K)` generate `𝔤_c · z ∩ (T_z M)^K`.
  have hiff {v : TangentSpace I' (z : M)} := mem_map_lieAnnihilator_inf_fixedTangentSubspace_iff
    (I := I) hKc (fun k ↦ mem_stabilizer_iff.1 (hzK.ge k.property)) hKc' (v := v)
  rw [ProperSMul.ker_mfderiv_quotientMk_effectiveOrbitRelQuotient]
  ext w
  rw [InfinitesimalAction.mem_orbitTangent_iff, Submodule.mem_comap, ContinuousLinearMap.coe_coe,
    hiff]
  simp only [InfinitesimalAction.fundamental_apply]
  constructor
  · rintro ⟨ξ, rfl⟩
    exact ⟨_, (dN.mem_range_groupLieAlgebraMap_subtype_iff).1 ⟨ξ, rfl⟩,
      (h.mfderiv_coe_fundamentalVectorField dN hP z ξ).symm⟩
  · rintro ⟨η, hη, hηw⟩
    obtain ⟨ξ, rfl⟩ := (dN.mem_range_groupLieAlgebraMap_subtype_iff).2 hη
    exact ⟨ξ, hdi ((h.mfderiv_coe_fundamentalVectorField dN hP z ξ).trans hηw)⟩

/-- **The reduced symplectic form on an orbit-type stratum.** Let a Lie group `G` act smoothly and
properly on a symplectic manifold `(M, σ)` by symplectomorphisms, with coadjoint-equivariant moment
map `μ`, and let `K` be a compact subgroup. Give the orbit-type piece `P` of the level `μ⁻¹(c)`
(the points with stabilizer `K` and `K`-fixed tangent spaces of dimension `d`) an atlas making it
an embedded submanifold of `M` with tangent spaces `ker dμ ∩ (T M)^K`, and give `N_{G_c}(K)` an
embedded Lie subgroup structure `dN`. Then the stratum `P / N_{G_c}(K)` of the singular reduced
space carries a unique symplectic form `ω_K` with `π^* ω_K = i^* σ`, for the projection
`π : P → P / N_{G_c}(K)` and the inclusion `i : P → M`. -/
theorem existsUnique_isSymplectic_mpullback_quotientMk_orbitTypeStratum (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hKc : IsCompact (K : Set G))
    (hrange : ∀ z : h.orbitTypeLevelSubMulAction K d c,
      LinearMap.range
          (mfderiv 𝓘(ℝ, EP) I' (Subtype.val : h.orbitTypeLevelSubMulAction K d c → M)
            z).toLinearMap =
        LinearMap.ker (h.differential (z : M)) ⊓ fixedTangentSubspace I' K (z : M)) :
    letI := dN.chartedSpace
    haveI := dN.lieGroup
    letI := h.orbitTypeStratumChartedSpace dN hP
    haveI := h.isManifold_orbitTypeStratum dN hP
    ∃! η : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace (Subgroup.QuotientModelSpace
        𝓘(ℝ, F) (toPermHom ↥(Subgroup.normalizer (K : Set G) ⊓
          (Lie.coadjointRepresentation ℝ I G).stabilizer c)
          (h.orbitTypeLevelSubMulAction K d c)).ker) EP)
        (orbitRel.Quotient ↥(Subgroup.normalizer (K : Set G) ⊓
          (Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.orbitTypeLevelSubMulAction K d c)),
      η.IsSymplectic ∧
        SmoothForm.mpullback _ (h.isSubmersion_quotientMk_orbitTypeStratum dN hP).contMDiff η =
          SmoothForm.mpullback Subtype.val hP.contMDiff σ := by
  let := dN.chartedSpace
  obtain ⟨_, _, _⟩ := h.stratum_hypotheses dN hP
  let := h.orbitTypeStratumChartedSpace dN hP
  have := h.isManifold_orbitTypeStratum dN hP
  refine h.toIsMomentMap.existsUnique_isSymplectic_mpullback_eq_mpullback_of_fixedTangentSubspace
    hσ hKc (fun k _ ↦ hG k) hP.contMDiff (fun z ↦ (h.mem_orbitTypeLevelSubMulAction.1 z.property).1)
    (fun z ↦ h.momentCocycle_eq_zero z) hrange (h.isSubmersion_quotientMk_orbitTypeStratum dN hP)
    Quotient.mk_surjective (fun z ↦ ?_)
    (fun k ↦ ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, F)) k)
    (fun k z ↦ Quotient.sound (orbitRel_apply.2 (mem_orbit z k)))
    (fun z z' hzz' ↦ mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact hzz'.symm))) fun k ↦ ?_
  · rw [h.ker_mfderiv_quotientMk_orbitTypeStratum dN hP hKc z,
      (h.mem_orbitTypeLevelSubMulAction.1 z.property).2.2]
  · -- The inclusion intertwines `k • ·` with the action of `k ∈ G`, which preserves `σ`.
    rw [SmoothForm.mpullback_mpullback_of_comp_eq _ hP.contMDiff hP.contMDiff
      (ContMDiffSMul.contMDiff_const_smul (I := I) (k : G))
      (funext fun z ↦ SubMulAction.val_smul k z), hG]

end Stratum

end SmoothTwoForm.IsEquivariantMomentMap

end TauCeti
