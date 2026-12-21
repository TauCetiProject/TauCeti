/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Embedded
public import TauCeti.Geometry.Lie.Subgroup.NormalQuotient
public import TauCeti.Geometry.Manifold.GroupAction.Quotient
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.OrbitType.Level
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.OrbitType.Normalizer
public import TauCeti.Topology.Algebra.GroupAction.Effective
import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Stabilizer
import TauCeti.Geometry.Lie.FundamentalVectorField.FixedTangentSubspace
import TauCeti.Geometry.Lie.Subgroup.Differential
import TauCeti.Geometry.Manifold.GroupAction.Quotient.Submersion
import TauCeti.Geometry.Manifold.GroupAction.Restrict
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.PullbackGroupoid
import TauCeti.Geometry.Manifold.Riemannian.Invariant
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.LevelAction
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.OrbitType.ReducedForm
import TauCeti.Topology.Algebra.ProperAction.Basic
import TauCeti.Topology.Algebra.ProperAction.Orbit

/-!
# The orbit-type strata of a moment level as symplectic manifolds

Let a Lie group `G` act smoothly and properly on a manifold `M` with an equivariant moment map
`μ : M → 𝔤*`, and let `K` be a subgroup of `G`. For a value `c ∈ 𝔤*` and `d : ℕ`, the orbit-type
piece

`P = {y ∈ M | G_y = K, dim (T_y M)^K = d, μ y = c}`

of the level `μ⁻¹(c)` is a space with an action of `N_{G_c}(K) = N_G(K) ∩ G_c`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitTypeLevelSubMulAction`), and every point of
`P` has stabilizer `K` in `N_{G_c}(K)`. In the singular reduction of Lerman–Sjamaar and
Bates–Lerman, the stratum of orbit type `(K)` of the reduced space is the orbit space of `P` for
the free action of `N_{G_c}(K) / K`. This file makes that orbit space a smooth manifold.

**The Weyl group of the stratum.** Every point of `P` has the same stabilizer `K`, so `K` acts
trivially on `P` and is the whole kernel of the action of `N_{G_c}(K)` when `P` is nonempty
(`ker_toPermHom_orbitTypeLevelSubMulAction`). The faithful quotient
`W = N_{G_c}(K) ⧸ ker`, which is `N_{G_c}(K) / K` for nonempty `P`, therefore acts freely on `P`
(`isCancelSMul_quotientKerToPermHom_orbitTypeLevelSubMulAction`). Its orbits are those of
`N_{G_c}(K)`, and the kernel is closed (`isClosed_ker_toPermHom_orbitTypeLevelSubMulAction`), so
with the closed-subgroup Lie group structure of `N_{G_c}(K)` the quotient `W` is a Lie group
(`Subgroup.lieGroup_quotientOfIsClosed`). The action of `N_{G_c}(K)` is proper
(`properSMul_orbitTypeLevelSubMulAction`), since an element of `G` carrying one point of `P` to
another normalizes `K` and fixes `c`; hence so is that of `W`
(`TauCeti.instProperSMulQuotientKerToPermHom`).

**The piece as a manifold.** Suppose that the models of `G` and `M` are boundaryless, that `G`
acts properly on `M`, that `K` acts by isometries of a smooth Riemannian metric and preserves a
nondegenerate form `σ`, and that `d` is the dimension of some subspace of the model space of `M`.
Then the piece `P` is an embedded submanifold of `M` whose tangent space at `z` is
`ker dμ_z ∩ (T_z M)^K` (`exists_isSmoothEmbedding_coe_orbitTypeLevelSubMulAction`), by the
constant-rank level theorem on the symplectic submanifold of points with stabilizer `K`. On a
σ-compact `M` no metric needs to be given
(`exists_isSmoothEmbedding_coe_orbitTypeLevelSubMulAction_of_sigmaCompactSpace`): a nonempty piece
makes `K` a stabilizer of the proper action, hence compact, so averaging any metric over `K` gives
one, and `d` is the dimension of the `K`-fixed tangent vectors at a point of the piece.

**The stratum.** Give `P` any manifold structure for which its inclusion into `M` is a smooth
embedding, such as the one above. Then `N_{G_c}(K)`, and hence `W`, acts smoothly on `P`
(`contMDiffSMul_orbitTypeLevelSubMulAction`,
`contMDiffSMul_quotientKerToPermHom_orbitTypeLevelSubMulAction`), and the quotient manifold theorem
(`ProperSMul.instIsManifoldOrbitRelQuotient`) makes the stratum `P / W` a smooth manifold
(`isManifold_orbitTypeStratum`) whose orbit projection is a submersion
(`isSubmersion_quotientMk_orbitTypeStratum`).

**The reduced symplectic form.** The vertical vectors of the orbit projection at `z` are those
sent by the inclusion into `𝔤_c · z ∩ (T_z M)^K` (`ker_mfderiv_quotientMk_orbitTypeStratum`).
The orbit directions of `W` are those of
`N_{G_c}(K)` (`TauCeti.orbitTangent_fundamental_quotientKerToPermHom`); the Lie algebra of
`N_{G_c}(K)` consists of the `ξ` whose one-parameter subgroups lie in it
(`TauCeti.Lie.EmbeddedLieSubgroupData.mem_range_groupLieAlgebraMap_subtype_iff`), and these
generate exactly `𝔤_c · z ∩ (T_z M)^K`
(`TauCeti.mem_map_lieAnnihilator_inf_fixedTangentSubspace_iff`).
If moreover `σ` is symplectic and preserved by `G`, and the tangent spaces of `P` are
`ker dμ ∩ (T M)^K`, then, with no compactness assumption on `K`, the form `σ` restricted to `P`
descends to a unique symplectic form `ω_K` on
the stratum with `π^* ω_K = i^* σ`
(`existsUnique_isSymplectic_mpullback_quotientMk_orbitTypeStratum`), by the descent theorem for
stratum data (`existsUnique_isSymplectic_mpullback_eq_mpullback_of_fixedTangentSubspace`, in the
namespace `TauCeti.SmoothTwoForm.IsMomentMap`).

## Main definitions

All declarations are in the namespace `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`.

* `orbitTypeStratumChartedSpace`: the slice charts of the stratum `P / W`.

## Main results

* `ker_toPermHom_orbitTypeLevelSubMulAction`: for nonempty `P`, the kernel of the action of
  `N_{G_c}(K)` is `K`.
* `isCancelSMul_quotientKerToPermHom_orbitTypeLevelSubMulAction`: `W` acts freely on `P`.
* `properSMul_orbitTypeLevelSubMulAction`: `N_{G_c}(K)` acts properly on `P`.
* `exists_isSmoothEmbedding_coe_orbitTypeLevelSubMulAction`: `P` is an embedded submanifold of
  `M` with tangent spaces `ker dμ ∩ (T M)^K`.
* `exists_isSmoothEmbedding_coe_orbitTypeLevelSubMulAction_of_sigmaCompactSpace`: the same on a
  σ-compact `M`, with no metric and no subspace of dimension `d` given.
* `isManifold_orbitTypeStratum`, `isSubmersion_quotientMk_orbitTypeStratum`: the stratum `P / W`
  is a smooth manifold and the orbit projection is a submersion.
* `ker_mfderiv_quotientMk_orbitTypeStratum`: the vertical directions of the orbit projection.
* `existsUnique_isSymplectic_mpullback_quotientMk_orbitTypeStratum`: the reduced symplectic form
  on the stratum.

## References

* E. Lerman and R. Sjamaar, *Stratified symplectic spaces and reduction*, Ann. of Math. (2) 134
  (1991), 375–422, Section 2 (the strata `(μ⁻¹(0) ∩ M_K) / (N(K) / K)`).
* L. Bates and E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J.
  Math. 181 (1997), 201–229, Proposition 11, Corollary 12 and Theorem 15.
* J.-P. Ortega and T. S. Ratiu, *Momentum Maps and Hamiltonian Reduction*, Progress in Mathematics
  222, Birkhäuser, 2004, Theorem 8.1.1.
-/

public section

noncomputable section

open Bundle MulAction Module
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm.IsEquivariantMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M] {σ : SmoothTwoForm I' M} {μ : M → Dual ℝ (GroupLieAlgebra I G)}
  {K : Subgroup G} {d : ℕ} {c : Dual ℝ (GroupLieAlgebra I G)}

variable (h : σ.IsEquivariantMomentMap μ)

/-! ### The Weyl group of an orbit-type piece -/

/-- **The kernel of the action on an orbit-type piece is `K`.** On a nonempty orbit-type piece of
the level `μ⁻¹(c)`, the elements of `N_{G_c}(K)` fixing every point are those of `K`, so the
faithful quotient of the action is `N_{G_c}(K) / K`. -/
theorem ker_toPermHom_orbitTypeLevelSubMulAction
    [Nonempty (h.orbitTypeLevelSubMulAction K d c)] :
    (toPermHom ↥(Subgroup.normalizer (K : Set G) ⊓
        (Lie.coadjointRepresentation ℝ I G).stabilizer c)
      (h.orbitTypeLevelSubMulAction K d c)).ker =
      K.subgroupOf (Subgroup.normalizer (K : Set G) ⊓
        (Lie.coadjointRepresentation ℝ I G).stabilizer c) :=
  ker_toPermHom_eq_of_forall_stabilizer_eq h.stabilizer_orbitTypeLevelSubMulAction

/-- **The Weyl group acts freely on an orbit-type piece.** The faithful quotient of the action of
`N_{G_c}(K)` on the orbit-type piece of the level `μ⁻¹(c)`, which is `N_{G_c}(K) / K` when the
piece is nonempty (`ker_toPermHom_orbitTypeLevelSubMulAction`), acts freely on it. -/
theorem isCancelSMul_quotientKerToPermHom_orbitTypeLevelSubMulAction :
    IsCancelSMul (↥(Subgroup.normalizer (K : Set G) ⊓
        (Lie.coadjointRepresentation ℝ I G).stabilizer c) ⧸
      (toPermHom ↥(Subgroup.normalizer (K : Set G) ⊓
        (Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.orbitTypeLevelSubMulAction K d c)).ker)
      (h.orbitTypeLevelSubMulAction K d c) :=
  isCancelSMul_quotientKerToPermHom_of_forall_stabilizer_eq h.stabilizer_orbitTypeLevelSubMulAction

/-! ### Properness -/

section Proper

variable [ProperSMul G M]

/-- **`N_{G_c}(K)` acts properly on an orbit-type piece.** If `G` acts properly on `M`, then
`N_{G_c}(K)` acts properly on the orbit-type piece of the level `μ⁻¹(c)`: an element of `G`
carrying a point of the piece to another conjugates the stabilizer `K` to itself and preserves the
value `c`, so it lies in `N_{G_c}(K)`. -/
theorem properSMul_orbitTypeLevelSubMulAction :
    ProperSMul ↥(Subgroup.normalizer (K : Set G) ⊓
        (Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.orbitTypeLevelSubMulAction K d c) :=
  Topology.IsEmbedding.subtypeVal.properSMul_of_isEmbedding Topology.IsEmbedding.subtypeVal
    (fun g z ↦ SubMulAction.val_smul g z) fun g y y' hg ↦ by
      obtain ⟨hyK, -, hyc⟩ := h.mem_orbitTypeLevelSubMulAction.1 y.property
      obtain ⟨hy'K, -, hy'c⟩ := h.mem_orbitTypeLevelSubMulAction.1 y'.property
      rw [← hg] at hy'K hy'c
      exact ⟨⟨g, Subgroup.mem_inf.2 ⟨(stabilizer_smul_eq_iff_mem_normalizer hyK).1 hy'K,
        h.mem_stabilizer_coadjointRepresentation_of_apply_eq hyc hy'c⟩⟩, rfl⟩

/-- **The kernel of the action on an orbit-type piece is closed**, as the intersection of the
stabilizers of its points, for a proper action of `G` on `M`. -/
theorem isClosed_ker_toPermHom_orbitTypeLevelSubMulAction :
    IsClosed (((toPermHom ↥(Subgroup.normalizer (K : Set G) ⊓
        (Lie.coadjointRepresentation ℝ I G).stabilizer c)
      (h.orbitTypeLevelSubMulAction K d c)).ker : Subgroup _) :
        Set ↥(Subgroup.normalizer (K : Set G) ⊓
          (Lie.coadjointRepresentation ℝ I G).stabilizer c)) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  have := h.properSMul_orbitTypeLevelSubMulAction (K := K) (d := d) (c := c)
  exact isClosed_ker_toPermHom _ _ fun z ↦ continuous_id.smul continuous_const

end Proper

/-! ### The orbit-type piece as an embedded submanifold -/

/-- The points of the orbit-type piece of the level `μ⁻¹(c)` are those of the level subtype of the
points with stabilizer `K` and `K`-fixed tangent spaces of dimension `d`. -/
private def orbitTypeLevelHomeomorph :
    h.orbitTypeLevelSubMulAction K d c ≃ₜ
      {y : ↥({y : M | stabilizer G y = K} ∩ fixedPointsOfFinrank I' K M d) // μ y = c} where
  toFun z := ⟨⟨z, (h.mem_orbitTypeLevelSubMulAction.1 z.property).1,
    (h.mem_orbitTypeLevelSubMulAction.1 z.property).2.1⟩,
    (h.mem_orbitTypeLevelSubMulAction.1 z.property).2.2⟩
  invFun y := ⟨y.val.val, h.mem_orbitTypeLevelSubMulAction.2
    ⟨y.val.property.1, y.val.property.2, y.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem coe_coe_orbitTypeLevelHomeomorph (z : h.orbitTypeLevelSubMulAction K d c) :
    ((h.orbitTypeLevelHomeomorph z : ↥({y : M | stabilizer G y = K} ∩
      fixedPointsOfFinrank I' K M d)) : M) = z :=
  (rfl)

/-- **Orbit-type pieces of a moment level are embedded submanifolds.** Let `G` act properly on
`M`, both with boundaryless models, with a nondegenerate two-form `σ` and an equivariant moment
map `μ`, and let `K` act by isometries of a smooth Riemannian metric and preserve `σ`. Let `d` be
the dimension of some subspace `L` of the model space `E'` of `M`. Then for every value `c`,
regular or not, the orbit-type piece of the level `μ⁻¹(c)` carries a manifold structure for which
its inclusion into `M` is a smooth embedding whose tangent space at `z` is `ker dμ_z ∩ (T_z M)^K`.
-/
theorem exists_isSmoothEmbedding_coe_orbitTypeLevelSubMulAction [I.Boundaryless]
    [I'.Boundaryless] [RiemannianBundle (fun x : M ↦ TangentSpace I' x)]
    [IsContMDiffRiemannianBundle I' ∞ E' (fun x : M ↦ TangentSpace I' x)] [ProperSMul G M]
    (hσ : σ.IsNondegenerate)
    (hK : ∀ k ∈ K, ∀ (x : M) (u w : TangentSpace I' x),
      inner ℝ (mfderiv I' I' (k • ·) x u) (mfderiv I' I' (k • ·) x w) = inner ℝ u w)
    (hσK : ∀ k ∈ K, SmoothForm.mpullback (fun y : M ↦ k • y)
      (ContMDiffSMul.contMDiff_const_smul (I := I) k) σ = σ)
    {L : Submodule ℝ E'} (hL : finrank ℝ L = d) :
    ∃ (n : ℕ) (_ : ChartedSpace (Fin n → ℝ) (h.orbitTypeLevelSubMulAction K d c)),
      IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ (h.orbitTypeLevelSubMulAction K d c) ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin n → ℝ) I' ∞
        (Subtype.val : h.orbitTypeLevelSubMulAction K d c → M) ∧
      ∀ z : h.orbitTypeLevelSubMulAction K d c,
        LinearMap.range (mfderiv 𝓘(ℝ, Fin n → ℝ) I'
            (Subtype.val : h.orbitTypeLevelSubMulAction K d c → M) z).toLinearMap =
          LinearMap.ker (h.differential z) ⊓ fixedTangentSubspace I' K (z : M) := by
  obtain ⟨C, hCM, hemb, n, C', hC'M, hemb', hrange⟩ :=
    h.exists_isSmoothEmbedding_setOf_stabilizer_eq_apply_eq hσ hK hσK hL c
  let := C
  let := C'
  let e := h.orbitTypeLevelHomeomorph (K := K) (d := d) (c := c)
  let := e.pullbackChartedSpace (H := Fin n → ℝ)
  have := e.pullback_isManifold 𝓘(ℝ, Fin n → ℝ) ∞
  -- The inclusion of the piece is the composite of the two inclusions with the diffeomorphism `e`.
  have hcomp : (Subtype.val ∘ Subtype.val) ∘ e.pullbackDiffeomorph 𝓘(ℝ, Fin n → ℝ) ∞ =
      (Subtype.val : h.orbitTypeLevelSubMulAction K d c → M) := by
    funext z
    rw [Function.comp_apply, Homeomorph.coe_pullbackDiffeomorph]
    exact h.coe_coe_orbitTypeLevelHomeomorph z
  refine ⟨n, inferInstance, this, ?_, fun z ↦ ?_⟩
  · rw [← hcomp]
    exact isSmoothEmbedding_comp_diffeomorph _
      (hemb.isSmoothEmbedding.comp hemb' (by simp))
  · rw [← hcomp, ((e.pullbackDiffeomorph 𝓘(ℝ, Fin n → ℝ) ∞).isLocalDiffeomorph _).range_mfderiv_comp
      (by simp)]
    exact hrange _

/-- **Orbit-type pieces of a moment level are embedded submanifolds, without a given metric.** Let
`G` act properly on a σ-compact `M`, both with boundaryless models, with a nondegenerate two-form
`σ` and an equivariant moment map `μ`, and let `K` be a subgroup of `G` preserving `σ`. Then for
every value `c`, regular or not, and every `d`, the orbit-type piece of the level `μ⁻¹(c)` carries
a manifold structure for which its inclusion into `M` is a smooth embedding whose tangent space at
`z` is `ker dμ_z ∩ (T_z M)^K`. -/
theorem exists_isSmoothEmbedding_coe_orbitTypeLevelSubMulAction_of_sigmaCompactSpace
    [I.Boundaryless] [I'.Boundaryless] [ProperSMul G M] [SigmaCompactSpace M]
    (hσ : σ.IsNondegenerate)
    (hσK : ∀ k ∈ K, SmoothForm.mpullback (fun y : M ↦ k • y)
      (ContMDiffSMul.contMDiff_const_smul (I := I) k) σ = σ) :
    ∃ (n : ℕ) (_ : ChartedSpace (Fin n → ℝ) (h.orbitTypeLevelSubMulAction K d c)),
      IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ (h.orbitTypeLevelSubMulAction K d c) ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin n → ℝ) I' ∞
        (Subtype.val : h.orbitTypeLevelSubMulAction K d c → M) ∧
      ∀ z : h.orbitTypeLevelSubMulAction K d c,
        LinearMap.range (mfderiv 𝓘(ℝ, Fin n → ℝ) I'
            (Subtype.val : h.orbitTypeLevelSubMulAction K d c → M) z).toLinearMap =
          LinearMap.ker (h.differential z) ⊓ fixedTangentSubspace I' K (z : M) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  rcases isEmpty_or_nonempty (h.orbitTypeLevelSubMulAction K d c) with _ | _
  · -- An empty piece is a manifold of dimension `0`.
    let _ : ChartedSpace (Fin 0 → ℝ) (h.orbitTypeLevelSubMulAction K d c) := ChartedSpace.empty _ _
    exact ⟨0, inferInstance, inferInstance,
      ⟨Manifold.IsImmersionOfComplement.isImmersion (F := PUnit.{1}) fun z ↦ isEmptyElim z,
        .subtypeVal⟩, fun z ↦ isEmptyElim z⟩
  obtain ⟨z⟩ := ‹Nonempty (h.orbitTypeLevelSubMulAction K d c)›
  -- `K` is the stabilizer of a point of the piece, hence compact, and `d` is the dimension of the
  -- `K`-fixed tangent vectors there.
  obtain ⟨hzK, hzd, -⟩ := h.mem_orbitTypeLevelSubMulAction.1 z.property
  have hKc : IsCompact (K : Set G) := hzK ▸ ProperSMul.isCompact_stabilizer _
  -- `K` is a compact Lie group acting smoothly on `M`, so it preserves some smooth metric.
  let D := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hKc.isClosed
  let _ := D.chartedSpace
  have := D.lieGroup
  have := D.contMDiffSMul (I'' := I') (M := M)
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  refine of_forall_riemannianBundle_inner_mfderiv (I := I') (M := M)
    𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule) K fun hK ↦ ?_
  exact h.exists_isSmoothEmbedding_coe_orbitTypeLevelSubMulAction hσ (fun k hk ↦ hK ⟨k, hk⟩) hσK
    (mem_fixedPointsOfFinrank.1 hzd).2

/-! ### The stratum -/

section Stratum

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (D : Lie.EmbeddedLieSubgroupData I
    (Subgroup.normalizer (K : Set G) ⊓ (Lie.coadjointRepresentation ℝ I G).stabilizer c) F)
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
  [ChartedSpace EP (h.orbitTypeLevelSubMulAction K d c)]

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ EP] in
/-- **`N_{G_c}(K)` acts smoothly on an orbit-type piece.** Give `N_{G_c}(K)` a Lie group
structure `D` for which its inclusion into `G` is smooth, such as its closed-subgroup structure,
and give the orbit-type piece of the level `μ⁻¹(c)` a manifold structure for which its inclusion
into `M` is a smooth embedding. Then the action of `N_{G_c}(K)` on the piece is smooth. -/
theorem contMDiffSMul_orbitTypeLevelSubMulAction
    (hP : Manifold.IsSmoothEmbedding 𝓘(ℝ, EP) I' ∞
      (Subtype.val : h.orbitTypeLevelSubMulAction K d c → M)) :
    letI := D.chartedSpace
    ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, EP) ∞ ↥(Subgroup.normalizer (K : Set G) ⊓
        (Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.orbitTypeLevelSubMulAction K d c) :=
  letI := D.chartedSpace
  hP.contMDiffSMul D.contMDiff_subtypeVal fun g z ↦ SubMulAction.val_smul g z

variable [ProperSMul G M]

omit [FiniteDimensional ℝ EP] in
/-- **The Weyl group acts smoothly on an orbit-type piece.** With the Lie group structure `D` on
`N_{G_c}(K)` and a manifold structure on the orbit-type piece for which its inclusion into `M` is
a smooth embedding, the faithful quotient `N_{G_c}(K) ⧸ ker`, a Lie group for the charts
`Subgroup.quotientChartedSpaceOfIsClosed`, acts smoothly on the piece. -/
theorem contMDiffSMul_quotientKerToPermHom_orbitTypeLevelSubMulAction
    (hP : Manifold.IsSmoothEmbedding 𝓘(ℝ, EP) I' ∞
      (Subtype.val : h.orbitTypeLevelSubMulAction K d c → M)) :
    letI := D.chartedSpace
    haveI := D.lieGroup
    letI := Subgroup.quotientChartedSpaceOfIsClosed 𝓘(ℝ, F)
      (h.isClosed_ker_toPermHom_orbitTypeLevelSubMulAction (K := K) (d := d) (c := c))
    ContMDiffSMul 𝓘(ℝ, Subgroup.QuotientModelSpace 𝓘(ℝ, F)
        (toPermHom ↥(Subgroup.normalizer (K : Set G) ⊓
          (Lie.coadjointRepresentation ℝ I G).stabilizer c)
          (h.orbitTypeLevelSubMulAction K d c)).ker) 𝓘(ℝ, EP) ∞
      (↥(Subgroup.normalizer (K : Set G) ⊓ (Lie.coadjointRepresentation ℝ I G).stabilizer c) ⧸
        (toPermHom ↥(Subgroup.normalizer (K : Set G) ⊓
          (Lie.coadjointRepresentation ℝ I G).stabilizer c)
          (h.orbitTypeLevelSubMulAction K d c)).ker)
      (h.orbitTypeLevelSubMulAction K d c) :=
  letI := D.chartedSpace
  haveI := D.lieGroup
  haveI := h.contMDiffSMul_orbitTypeLevelSubMulAction D hP
  contMDiffSMul_quotientKerToPermHom h.isClosed_ker_toPermHom_orbitTypeLevelSubMulAction

variable [IsManifold 𝓘(ℝ, EP) ∞ (h.orbitTypeLevelSubMulAction K d c)]
  (hP : Manifold.IsSmoothEmbedding 𝓘(ℝ, EP) I' ∞
    (Subtype.val : h.orbitTypeLevelSubMulAction K d c → M))

omit [FiniteDimensional ℝ EP] [IsManifold 𝓘(ℝ, EP) ∞ (h.orbitTypeLevelSubMulAction K d c)] in
include hP in
/-- The hypotheses of the quotient manifold theorem for the action of the Weyl group
`N_{G_c}(K) ⧸ ker` on the orbit-type piece. -/
private theorem stratum_hypotheses :
    letI := D.chartedSpace
    haveI := D.lieGroup
    letI := Subgroup.quotientChartedSpaceOfIsClosed 𝓘(ℝ, F)
      (h.isClosed_ker_toPermHom_orbitTypeLevelSubMulAction (K := K) (d := d) (c := c))
    LieGroup 𝓘(ℝ, Subgroup.QuotientModelSpace 𝓘(ℝ, F)
        (toPermHom ↥(Subgroup.normalizer (K : Set G) ⊓
          (Lie.coadjointRepresentation ℝ I G).stabilizer c)
          (h.orbitTypeLevelSubMulAction K d c)).ker) ∞
      (↥(Subgroup.normalizer (K : Set G) ⊓ (Lie.coadjointRepresentation ℝ I G).stabilizer c) ⧸
        (toPermHom ↥(Subgroup.normalizer (K : Set G) ⊓
          (Lie.coadjointRepresentation ℝ I G).stabilizer c)
          (h.orbitTypeLevelSubMulAction K d c)).ker) ∧
    ContMDiffSMul 𝓘(ℝ, Subgroup.QuotientModelSpace 𝓘(ℝ, F)
        (toPermHom ↥(Subgroup.normalizer (K : Set G) ⊓
          (Lie.coadjointRepresentation ℝ I G).stabilizer c)
          (h.orbitTypeLevelSubMulAction K d c)).ker) 𝓘(ℝ, EP) ∞
      (↥(Subgroup.normalizer (K : Set G) ⊓ (Lie.coadjointRepresentation ℝ I G).stabilizer c) ⧸
        (toPermHom ↥(Subgroup.normalizer (K : Set G) ⊓
          (Lie.coadjointRepresentation ℝ I G).stabilizer c)
          (h.orbitTypeLevelSubMulAction K d c)).ker)
      (h.orbitTypeLevelSubMulAction K d c) ∧
    ProperSMul
      (↥(Subgroup.normalizer (K : Set G) ⊓ (Lie.coadjointRepresentation ℝ I G).stabilizer c) ⧸
        (toPermHom ↥(Subgroup.normalizer (K : Set G) ⊓
          (Lie.coadjointRepresentation ℝ I G).stabilizer c)
          (h.orbitTypeLevelSubMulAction K d c)).ker)
      (h.orbitTypeLevelSubMulAction K d c) := by
  let := D.chartedSpace
  have := D.lieGroup
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have := h.properSMul_orbitTypeLevelSubMulAction (K := K) (d := d) (c := c)
  exact ⟨Subgroup.lieGroup_quotientOfIsClosed h.isClosed_ker_toPermHom_orbitTypeLevelSubMulAction,
    h.contMDiffSMul_quotientKerToPermHom_orbitTypeLevelSubMulAction D hP, inferInstance⟩

variable (K d c) in
/-- **The atlas of an orbit-type stratum.** The slice charts of the quotient manifold theorem
`ProperSMul.orbitRelQuotientChartedSpace` on the orbit space of the orbit-type piece of the level
`μ⁻¹(c)` for the free and proper action of the Weyl group `N_{G_c}(K) ⧸ ker`, with the Lie group
structure `D` on `N_{G_c}(K)` and a manifold structure on the piece for which its inclusion into
`M` is a smooth embedding. -/
@[instance_reducible]
def orbitTypeStratumChartedSpace :
    letI := D.chartedSpace
    haveI := D.lieGroup
    ChartedSpace (ProperSMul.QuotientModelSpace (Subgroup.QuotientModelSpace 𝓘(ℝ, F)
        (toPermHom ↥(Subgroup.normalizer (K : Set G) ⊓
          (Lie.coadjointRepresentation ℝ I G).stabilizer c)
          (h.orbitTypeLevelSubMulAction K d c)).ker) EP)
      (orbitRel.Quotient
        (↥(Subgroup.normalizer (K : Set G) ⊓ (Lie.coadjointRepresentation ℝ I G).stabilizer c) ⧸
          (toPermHom ↥(Subgroup.normalizer (K : Set G) ⊓
            (Lie.coadjointRepresentation ℝ I G).stabilizer c)
            (h.orbitTypeLevelSubMulAction K d c)).ker)
        (h.orbitTypeLevelSubMulAction K d c)) :=
  letI := D.chartedSpace
  haveI := D.lieGroup
  letI := Subgroup.quotientChartedSpaceOfIsClosed 𝓘(ℝ, F)
    (h.isClosed_ker_toPermHom_orbitTypeLevelSubMulAction (K := K) (d := d) (c := c))
  haveI := (h.stratum_hypotheses D hP).1
  haveI := (h.stratum_hypotheses D hP).2.1
  haveI := (h.stratum_hypotheses D hP).2.2
  haveI := h.isCancelSMul_quotientKerToPermHom_orbitTypeLevelSubMulAction
    (K := K) (d := d) (c := c)
  ProperSMul.orbitRelQuotientChartedSpace 𝓘(ℝ, Subgroup.QuotientModelSpace 𝓘(ℝ, F)
      (toPermHom ↥(Subgroup.normalizer (K : Set G) ⊓
        (Lie.coadjointRepresentation ℝ I G).stabilizer c)
        (h.orbitTypeLevelSubMulAction K d c)).ker)
    (↥(Subgroup.normalizer (K : Set G) ⊓ (Lie.coadjointRepresentation ℝ I G).stabilizer c) ⧸
      (toPermHom ↥(Subgroup.normalizer (K : Set G) ⊓
        (Lie.coadjointRepresentation ℝ I G).stabilizer c)
        (h.orbitTypeLevelSubMulAction K d c)).ker)
    𝓘(ℝ, EP) (h.orbitTypeLevelSubMulAction K d c)

/-- **Orbit-type strata are smooth manifolds.** The stratum of orbit type `(K)` of the level
`μ⁻¹(c)`, the orbit space of the orbit-type piece for the free and proper action of the Weyl group
`N_{G_c}(K) ⧸ ker`, is a smooth manifold for the atlas
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitTypeStratumChartedSpace`. -/
theorem isManifold_orbitTypeStratum :
    letI := D.chartedSpace
    haveI := D.lieGroup
    letI := h.orbitTypeStratumChartedSpace K d c D hP
    IsManifold 𝓘(ℝ, ProperSMul.QuotientModelSpace (Subgroup.QuotientModelSpace 𝓘(ℝ, F)
        (toPermHom ↥(Subgroup.normalizer (K : Set G) ⊓
          (Lie.coadjointRepresentation ℝ I G).stabilizer c)
          (h.orbitTypeLevelSubMulAction K d c)).ker) EP) ∞
      (orbitRel.Quotient
        (↥(Subgroup.normalizer (K : Set G) ⊓ (Lie.coadjointRepresentation ℝ I G).stabilizer c) ⧸
          (toPermHom ↥(Subgroup.normalizer (K : Set G) ⊓
            (Lie.coadjointRepresentation ℝ I G).stabilizer c)
            (h.orbitTypeLevelSubMulAction K d c)).ker)
        (h.orbitTypeLevelSubMulAction K d c)) := by
  let := D.chartedSpace
  have := D.lieGroup
  let := Subgroup.quotientChartedSpaceOfIsClosed 𝓘(ℝ, F)
    (h.isClosed_ker_toPermHom_orbitTypeLevelSubMulAction (K := K) (d := d) (c := c))
  obtain ⟨_, _, _⟩ := h.stratum_hypotheses D hP
  have := h.isCancelSMul_quotientKerToPermHom_orbitTypeLevelSubMulAction
    (K := K) (d := d) (c := c)
  exact ProperSMul.instIsManifoldOrbitRelQuotient

/-- **The projection onto an orbit-type stratum is a submersion.** The map sending a point of the
orbit-type piece of the level `μ⁻¹(c)` to its orbit under the Weyl group `N_{G_c}(K) ⧸ ker` is a
smooth submersion onto the stratum, for the atlas
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitTypeStratumChartedSpace`. -/
theorem isSubmersion_quotientMk_orbitTypeStratum :
    letI := D.chartedSpace
    haveI := D.lieGroup
    letI := h.orbitTypeStratumChartedSpace K d c D hP
    Manifold.IsSubmersion 𝓘(ℝ, EP)
      𝓘(ℝ, ProperSMul.QuotientModelSpace (Subgroup.QuotientModelSpace 𝓘(ℝ, F)
        (toPermHom ↥(Subgroup.normalizer (K : Set G) ⊓
          (Lie.coadjointRepresentation ℝ I G).stabilizer c)
          (h.orbitTypeLevelSubMulAction K d c)).ker) EP) ∞
      (Quotient.mk (orbitRel
        (↥(Subgroup.normalizer (K : Set G) ⊓ (Lie.coadjointRepresentation ℝ I G).stabilizer c) ⧸
          (toPermHom ↥(Subgroup.normalizer (K : Set G) ⊓
            (Lie.coadjointRepresentation ℝ I G).stabilizer c)
            (h.orbitTypeLevelSubMulAction K d c)).ker)
        (h.orbitTypeLevelSubMulAction K d c))) := by
  let := D.chartedSpace
  have := D.lieGroup
  let := Subgroup.quotientChartedSpaceOfIsClosed 𝓘(ℝ, F)
    (h.isClosed_ker_toPermHom_orbitTypeLevelSubMulAction (K := K) (d := d) (c := c))
  obtain ⟨_, _, _⟩ := h.stratum_hypotheses D hP
  have := h.isCancelSMul_quotientKerToPermHom_orbitTypeLevelSubMulAction
    (K := K) (d := d) (c := c)
  exact ProperSMul.isSubmersion_quotientMk

/-- **The vertical directions of an orbit-type stratum.** At a point `z` of the orbit-type piece
of the level `μ⁻¹(c)`, a tangent vector is in the kernel of the differential of
the projection onto the stratum exactly when the differential of the inclusion `i` of the piece
sends it into `𝔤_c · z ∩ (T_z M)^K`. -/
theorem ker_mfderiv_quotientMk_orbitTypeStratum (z : h.orbitTypeLevelSubMulAction K d c) :
    letI := D.chartedSpace
    haveI := D.lieGroup
    letI := h.orbitTypeStratumChartedSpace K d c D hP
    (mfderiv 𝓘(ℝ, EP)
      𝓘(ℝ, ProperSMul.QuotientModelSpace (Subgroup.QuotientModelSpace 𝓘(ℝ, F)
        (toPermHom ↥(Subgroup.normalizer (K : Set G) ⊓
          (Lie.coadjointRepresentation ℝ I G).stabilizer c)
          (h.orbitTypeLevelSubMulAction K d c)).ker) EP)
      (Quotient.mk (orbitRel
        (↥(Subgroup.normalizer (K : Set G) ⊓ (Lie.coadjointRepresentation ℝ I G).stabilizer c) ⧸
          (toPermHom ↥(Subgroup.normalizer (K : Set G) ⊓
            (Lie.coadjointRepresentation ℝ I G).stabilizer c)
            (h.orbitTypeLevelSubMulAction K d c)).ker)
        (h.orbitTypeLevelSubMulAction K d c))) z).ker =
      ((lieAnnihilator ℝ (GroupLieAlgebra I G) c).toSubmodule.map
          ((InfinitesimalAction.fundamental I G I' M).eval (z : M)) ⊓
        fixedTangentSubspace I' K (z : M)).comap
        (mfderiv 𝓘(ℝ, EP) I' (Subtype.val : h.orbitTypeLevelSubMulAction K d c → M) z).toLinearMap
      := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  let := D.chartedSpace
  have := D.lieGroup
  have := h.contMDiffSMul_orbitTypeLevelSubMulAction D hP
  let := Subgroup.quotientChartedSpaceOfIsClosed 𝓘(ℝ, F)
    (h.isClosed_ker_toPermHom_orbitTypeLevelSubMulAction (K := K) (d := d) (c := c))
  obtain ⟨_, _, _⟩ := h.stratum_hypotheses D hP
  have := h.isCancelSMul_quotientKerToPermHom_orbitTypeLevelSubMulAction
    (K := K) (d := d) (c := c)
  let := h.orbitTypeStratumChartedSpace K d c D hP
  obtain ⟨hzK, -, hzc⟩ := h.mem_orbitTypeLevelSubMulAction.1 z.property
  -- `K` is the stabilizer of `z`, hence compact.
  have hKc : IsCompact (K : Set G) := hzK ▸ ProperSMul.isCompact_stabilizer _
  have hdi := hP.isImmersion.mfderiv_injective (by simp) z
  have hKc' := h.stabilizer_le_stabilizer_coadjointRepresentation (z : M)
  rw [hzK, hzc] at hKc'
  -- The inclusion of `P` is `N_{G_c}(K)`-equivariant, so it carries the fundamental vector field
  -- of `ξ ∈ Lie(N_{G_c}(K))` to that of its image in `𝔤`.
  have hcomm := fun ξ ↦ mfderiv_fundamentalVectorField_of_map_smul_monoidHom (I := 𝓘(ℝ, F))
    (IR := I) (Subgroup.normalizer (K : Set G) ⊓
      (Lie.coadjointRepresentation ℝ I G).stabilizer c).subtype
    (hP.contMDiff.mdifferentiableAt (by simp))
    ((ContMDiffSMul.contMDiff_smul_const (I := 𝓘(ℝ, F)) (I' := 𝓘(ℝ, EP)) (n := ∞)
      z).mdifferentiableAt (by simp))
    ((ContMDiffSMul.contMDiff_smul_const (I := I) (I' := I') (n := ∞)
      (z : M)).mdifferentiableAt (by simp))
    (D.contMDiff_subtypeVal.mdifferentiableAt (by simp)) (fun g ↦ SubMulAction.val_smul g z) ξ
  -- The one-parameter subgroups of `N_{G_c}(K)` generate `𝔤_c · z ∩ (T_z M)^K`.
  have hiff {v : TangentSpace I' (z : M)} := mem_map_lieAnnihilator_inf_fixedTangentSubspace_iff
    (I := I) hKc (fun k ↦ mem_stabilizer_iff.1 (hzK.ge k.property)) hKc' (v := v)
  -- The vertical vectors are the orbit directions of the Weyl group, which are those of
  -- `N_{G_c}(K)`.
  rw [ProperSMul.ker_mfderiv_eq_orbitTangent_of_isSubmersion
      𝓘(ℝ, Subgroup.QuotientModelSpace 𝓘(ℝ, F)
        (toPermHom ↥(Subgroup.normalizer (K : Set G) ⊓
          (Lie.coadjointRepresentation ℝ I G).stabilizer c)
          (h.orbitTypeLevelSubMulAction K d c)).ker)
      (h.isSubmersion_quotientMk_orbitTypeStratum D hP)
      (fun _ _ ↦ by rw [Quotient.eq, Setoid.comm', orbitRel_apply, mem_orbit_iff]),
    orbitTangent_fundamental_quotientKerToPermHom (I := 𝓘(ℝ, F))]
  ext w
  rw [InfinitesimalAction.mem_orbitTangent_iff, Submodule.mem_comap, ContinuousLinearMap.coe_coe,
    hiff]
  simp only [InfinitesimalAction.fundamental_apply]
  constructor
  · rintro ⟨ξ, rfl⟩
    exact ⟨_, (D.mem_range_groupLieAlgebraMap_subtype_iff).1 ⟨ξ, rfl⟩,
      (hcomm ξ).symm⟩
  · rintro ⟨η, hη, hηw⟩
    obtain ⟨ξ, rfl⟩ := (D.mem_range_groupLieAlgebraMap_subtype_iff).2 hη
    exact ⟨ξ, hdi ((hcomm ξ).trans hηw)⟩

/-- **The reduced symplectic form on an orbit-type stratum.** Let a Lie group `G` act smoothly and
properly on a symplectic manifold `(M, σ)` by symplectomorphisms, with coadjoint-equivariant moment
map `μ`, and let `K` be a subgroup of `G`. Give the orbit-type piece `P` of the level `μ⁻¹(c)`
a manifold structure for which its inclusion `i` into `M` is a smooth embedding with tangent spaces
`ker dμ ∩ (T M)^K`, and give `N_{G_c}(K)` an embedded Lie subgroup structure `D`. Then the stratum
`P / W` of the singular reduced space carries a unique symplectic form `ω_K` with
`π^* ω_K = i^* σ`, for the orbit projection `π : P → P / W`. -/
theorem existsUnique_isSymplectic_mpullback_quotientMk_orbitTypeStratum (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hrange : ∀ z : h.orbitTypeLevelSubMulAction K d c,
      LinearMap.range
          (mfderiv 𝓘(ℝ, EP) I' (Subtype.val : h.orbitTypeLevelSubMulAction K d c → M)
            z).toLinearMap =
        LinearMap.ker (h.differential (z : M)) ⊓ fixedTangentSubspace I' K (z : M)) :
    letI := D.chartedSpace
    haveI := D.lieGroup
    letI := h.orbitTypeStratumChartedSpace K d c D hP
    haveI := h.isManifold_orbitTypeStratum D hP
    ∃! η : SmoothTwoForm
        𝓘(ℝ, ProperSMul.QuotientModelSpace (Subgroup.QuotientModelSpace 𝓘(ℝ, F)
          (toPermHom ↥(Subgroup.normalizer (K : Set G) ⊓
            (Lie.coadjointRepresentation ℝ I G).stabilizer c)
            (h.orbitTypeLevelSubMulAction K d c)).ker) EP)
        (orbitRel.Quotient
          (↥(Subgroup.normalizer (K : Set G) ⊓ (Lie.coadjointRepresentation ℝ I G).stabilizer c) ⧸
            (toPermHom ↥(Subgroup.normalizer (K : Set G) ⊓
              (Lie.coadjointRepresentation ℝ I G).stabilizer c)
              (h.orbitTypeLevelSubMulAction K d c)).ker)
          (h.orbitTypeLevelSubMulAction K d c)),
      η.IsSymplectic ∧
        SmoothForm.mpullback _ (h.isSubmersion_quotientMk_orbitTypeStratum D hP).contMDiff η =
          SmoothForm.mpullback Subtype.val hP.contMDiff σ := by
  let := D.chartedSpace
  have := D.lieGroup
  have := h.contMDiffSMul_orbitTypeLevelSubMulAction D hP
  let := h.orbitTypeStratumChartedSpace K d c D hP
  have := h.isManifold_orbitTypeStratum D hP
  rcases isEmpty_or_nonempty (h.orbitTypeLevelSubMulAction K d c) with _ | _
  · -- Over an empty piece the stratum is empty, and its only two-form is `0`.
    refine ⟨0, ⟨⟨SmoothForm.isClosed_zero,
      SmoothTwoForm.isNondegenerate_iff_separatingLeft.2 fun x ↦ isEmptyElim x⟩, ?_⟩,
      fun η _ ↦ ?_⟩ <;> ext x <;> exact isEmptyElim x
  obtain ⟨z₀⟩ := ‹Nonempty (h.orbitTypeLevelSubMulAction K d c)›
  -- `K` is the stabilizer of a point of the piece, hence compact.
  have hKc : IsCompact (K : Set G) :=
    (h.mem_orbitTypeLevelSubMulAction.1 z₀.property).1 ▸ ProperSMul.isCompact_stabilizer _
  -- The group `N_{G_c}(K)` acts on the piece with the same orbits as the Weyl group.
  refine h.toIsMomentMap.existsUnique_isSymplectic_mpullback_eq_mpullback_of_fixedTangentSubspace
    (L := ↥(Subgroup.normalizer (K : Set G) ⊓ (Lie.coadjointRepresentation ℝ I G).stabilizer c))
    hσ hKc (fun k _ ↦ hG k) hP.contMDiff (fun z ↦ (h.mem_orbitTypeLevelSubMulAction.1 z.property).1)
    (fun z ↦ h.momentCocycle_eq_zero z) hrange (h.isSubmersion_quotientMk_orbitTypeStratum D hP)
    Quotient.mk_surjective (fun z ↦ ?_)
    (fun k ↦ ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, F)) k)
    (fun k z ↦ Quotient.sound (orbitRel_apply.2 ⟨k, quotientKerToPermHom_mk_smul _ _ k z⟩))
    (fun z z' hzz' ↦ ?_) fun k ↦ ?_
  · rw [h.ker_mfderiv_quotientMk_orbitTypeStratum D hP z,
      (h.mem_orbitTypeLevelSubMulAction.1 z.property).2.2]
  · obtain ⟨q, rfl⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact hzz'.symm))
    induction q using QuotientGroup.induction_on with | H k =>
    exact ⟨k, (quotientKerToPermHom_mk_smul _ _ k z).symm⟩
  · -- The inclusion intertwines `k • ·` with the action of `k ∈ G`, which preserves `σ`.
    rw [SmoothForm.mpullback_mpullback_of_comp_eq _ hP.contMDiff hP.contMDiff
      (ContMDiffSMul.contMDiff_const_smul (I := I) (k : G))
      (funext fun z ↦ SubMulAction.val_smul k z), hG]

end Stratum

end SmoothTwoForm.IsEquivariantMomentMap

end TauCeti
