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
import TauCeti.Geometry.Manifold.GroupAction.Restrict
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.PullbackGroupoid
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.LevelAction
import TauCeti.Topology.Algebra.ProperAction.Basic

/-!
# The orbit-type strata of a moment level as smooth manifolds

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
constant-rank level theorem on the symplectic submanifold of points with stabilizer `K`.

**The stratum.** Give `P` any manifold structure for which its inclusion into `M` is a smooth
embedding, such as the one above. Then `N_{G_c}(K)`, and hence `W`, acts smoothly on `P`
(`contMDiffSMul_orbitTypeLevelSubMulAction`,
`contMDiffSMul_quotientKerToPermHom_orbitTypeLevelSubMulAction`), and the quotient manifold theorem
(`ProperSMul.instIsManifoldOrbitRelQuotient`) makes the stratum `P / W` a smooth manifold
(`isManifold_orbitTypeStratum`) whose orbit projection is a submersion
(`isSubmersion_quotientMk_orbitTypeStratum`).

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
* `isManifold_orbitTypeStratum`, `isSubmersion_quotientMk_orbitTypeStratum`: the stratum `P / W`
  is a smooth manifold and the orbit projection is a submersion.

## References

* E. Lerman and R. Sjamaar, *Stratified symplectic spaces and reduction*, Ann. of Math. (2) 134
  (1991), 375–422, Section 2 (the strata `(μ⁻¹(0) ∩ M_K) / (N(K) / K)`).
* L. Bates and E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J.
  Math. 181 (1997), 201–229, Proposition 11 and Corollary 12.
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

end Stratum

end SmoothTwoForm.IsEquivariantMomentMap

end TauCeti
